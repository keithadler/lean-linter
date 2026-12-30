# lean-linter

**Find what the type checker cannot: lemmas whose names say the opposite of their statements,
docstrings that describe the wrong property or point at declarations that no longer exist,
deprecations that lead to other deprecations, things stated or defined twice, private code nothing
uses, and theorems that do not say what they appear to say.**

Lean checks that every proof is correct. It does not check that `foo_left` is about the left,
that a lemma called `_iff` is an `↔`, or that the name in a docstring still exists. Those mistakes
compile, pass CI, and send the next person looking for a lemma to the wrong one. `lean-linter`
reads a compiled library and reports them.

Nor does it check that `0 = 1` means what it looks like. A local instance can make `1` stand for `0`,
and then `theorem t : 0 = 1` has a correct proof with no axioms. For a result you want to rely on,
`lean-linter --audit` shows [what you have to read](#auditing-one-theorem) to know what was proved,
however long the proof is.

It works on any Lean 4 project, depends only on Lean, and runs on all of Mathlib (330,000
declarations) in about six minutes.

## What it finds

Run on Mathlib and on Lean's own library in October 2026, it found, among others:

- `HoCat.homEquivLeft_symm_apply` stated a fact about `homEquivRight`: a copy of the lemma above
  it that kept its statement, so the simp lemma for `homEquivLeft` did not exist.
- `AntitoneOn.monotone` concludes `Antitone`, and `PresheafOfModules.mono_iff_surjective` states
  that `f` is mono iff it is *injective* on every object.
- `DFinsupp.coe_strictMono` and `Finsupp.coe_strictMono` are copies of `coe_mono`. They conclude
  plain `Monotone`, so the strict lemma their names promise does not exist.
- `reflexivePair_map_left` and `reflexivePair_map_right` have their names swapped.
- Three instances in the `CommMonCat` namespace state that the forgetful functor of `MonCat`
  creates limits. They were copied from `MonCat`, so the `CommMonCat` instances are missing.
- In Lean core, `Std.Roc.lower_le_of_mem` (and its `Roo`, `Roi` twins) concludes `r.lower < a`,
  and `List.findIdx?_eq_fst_find?_zipIdx` uses `.2`, the second component.

It also finds code that was copied instead of shared. In Lean core, `Lean.Elab.Do.mkUserNameFor`
and `Lean.Elab.Term.mkUserNameFor` are the same function, defined in two files. A definition copied
this way usually brings its lemmas along, and those look unrelated to a search for repeated
statements, because each names its own copy:

```lean
-- in one file                                        -- in another
def A.weight (t : Nat) (p : Nat × Nat) : Nat :=       def B.weight (t : Nat) (p : Nat × Nat) : Nat :=
  p.1 + t * p.2                                         p.1 + t * p.2
theorem A.weight_zero (p) : A.weight 0 p = p.1        theorem B.weight_zero (p) : B.weight 0 p = p.1
```

`duplicate-def` reports both pairs. If the second file had also added a parameter and passed it along,
`near-duplicate-def` would report that definition and name the parameter.

## Quick start

In a Lake project, add the dependency to `lakefile.toml`:

```toml
[[require]]
name = "lean-linter"
git = "https://github.com/keithadler/lean-linter"
rev = "v0.9.0"
```

Then build your library and lint it:

```bash
lake build
lake exe lean-linter MyLibrary
```

To lint a project you don't want to change, Mathlib say, build lean-linter with the same Lean
version as the project, then run it from the project's directory so it finds the project's
`.olean` files:

```bash
git clone https://github.com/keithadler/lean-linter && cd lean-linter
cp ../mathlib4/lean-toolchain . && lake build
cd ../mathlib4 && lake env ../lean-linter/.lake/build/bin/lean-linter Mathlib
```

## Auditing one theorem

A checked proof guarantees that the statement holds, not that the statement says what it appears to
say. For a result you want to rely on, ask what there is to read:

```bash
lake exe lean-linter --audit MyLibrary.main_theorem MyLibrary
```

The report has

- the statement, as displayed and again without notation;
- whether Lean's `leanchecker` accepts the proofs it rests on;
- what the checks about meaning find;
- the axioms the proof uses;
- every definition the statement rests on, directly or through others, outside Lean and Mathlib, with
  its source.

However long the proof is, this is all that decides what it proved. Here is part of the report on a
`0 = 1` that David Budden published in December 2026 to make this point. Its proof is correct and uses
no axioms:

```text
  As displayed:
    separation.identity : 0 = 1

PROOFS: rechecked by leanchecker, 1 module

FINDINGS: 3

  fake-literal: `separation.identity` (ZeroOne:17)
    the literal `1` is not 1: its instance is `origin`, which gives 0
...
AXIOMS: none
...
TO READ: 3 declarations, 4 lines
```

The list comes from the compiled statement, so what a custom printer or notation hides is on it.
Lemmas are left out, since no proof can change what a statement means.

A name does not make a library trusted. `Mathlib` and `Batteries` have to come from an unmodified git
checkout of their own repository, and `Init`, `Std` and `Lean` from the Lean in use; otherwise the
report says so and lists what they define. `--trust Library` leaves out a library on your word alone.

The audit also has Lean's `leanchecker` run every proof the theorem rests on, outside the trusted
libraries, through the kernel again. A false theorem added with the kernel check switched off shows no
axioms and passes `lake build`, but not this. Modules are rechecked one at a time, which takes long
where proofs are large computations; `--no-recheck` skips it.

The audit cannot say whether a definition is the right one: that is what the list is for. Nor does it
notice a checkout whose compiled files were replaced by hand. It loads the project, which can run the
project's code, so audit only what you would also build. The exit status is 1 if a check found
something, a proof was rejected, the proof uses an axiom beyond Lean's own three, or a library is not
what its name says.

## Output

One finding per line: check, declaration, `Module:line`, and what is wrong.

```text
mislabel     Fixtures.fooLeft_eq       LeanLinterTest.Fixtures:13   the name says `Fixtures.fooLeft` but the statement uses `Fixtures.fooRight` and never `fooLeft`
name-shape   Fixtures.le_self_succ_lt  LeanLinterTest.Fixtures:32   the name ends in `_lt` (strict), but the conclusion is a `≤`
doc-refs     Fixtures.docref_demo      LeanLinterTest.Fixtures:44   the docstring mentions `Fixtures.no_such_lemma_here`, which does not exist
deprecation  Fixtures.dep_old          LeanLinterTest.Fixtures:51   deprecated in favor of `Fixtures.dep_mid`, which is itself deprecated
```

The real output separates fields with tabs. A summary with one count per check goes to
standard error, so `lean-linter MyLib > findings.tsv` keeps the two apart. With `--json`, each
finding is one JSON object per line instead:

```json
{"check":"deprecation","declaration":"Fixtures.dep_old","line":51,"message":"deprecated in favor of `Fixtures.dep_mid`, which is itself deprecated","module":"LeanLinterTest.Fixtures"}
```

## Checks

| Check | Reports | Example |
|---|---|---|
| `mislabel` | The name names a constant, but the statement uses only its opposite (`Left`/`Right`, `fst`/`snd`, `inl`/`inr`, `Monotone`/`Antitone`, `map`/`comap`, ...). | `fooLeft_eq : fooRight n = n + 1` |
| `namespace` | In the namespace of a type, but stated about a sibling of that type (`UInt8`/`UInt16`, `WithTop`/`WithBot`, `CommMonCat`/`MonCat`). | `Box16.x_self (b : Box8) : ...` |
| `name-shape` | The last word of the name promises a conclusion the statement does not have: `_iff` with no `↔`, `_lt` concluding `≤`, `_le` concluding `<`, `_injective` concluding `Surjective`. | `F_injective : Function.Surjective F` |
| `doc-mislabel` | The docstring names one property of a family ("injective", "monotone", "open"), the conclusion another. | "`F` is injective." on a surjectivity lemma |
| `doc-refs` | A name in backticks in a docstring matches no declaration, module, tactic, attribute or option. | `` `Nat.not_a_lemma` `` after a rename |
| `deprecation` | Deprecated in favor of a declaration that does not exist or is itself deprecated. Lean already warns about this when the alias is declared, so what this finds are the places someone silenced that warning on purpose (`set_option linter.deprecated.deprecatedTarget false`), usually in the middle of a rename. | `old → mid → new`, with `mid` deprecated |
| `duplicate` | Two theorems with the same statement (up to the names of variables and universes), each proved without the other. | the same lemma proved in two files |
| `duplicate-sym` | The same, with one stated backwards: `a = b` against `b = a`. | `x + 0 = x` and `x = x + 0` |
| `duplicate-instance` | Two instances of the same type. | two `Pointed Nat` instances |
| `duplicate-def` | Two definitions with the same type and body, neither using the other, or two theorems that differ only in which copy they are about. | `weight` defined in two files, and `weight_mono` proved in both |
| `near-duplicate-def` | A definition that is another one with a parameter added and passed along to the functions it calls. | `Rooted.walk a r n` with the body of `Plain.walk a n` |
| `dead-private` | A private theorem or definition that nothing refers to. | a helper left behind by a refactor |
| `vacuous` | A statement that says nothing: conclusion `True`, a hypothesis `False`, or two hypotheses `p` and `¬p`. Both sides of an `=` being the same term is reported too, since it is usually an abbreviation-unfolding lemma and sometimes a lemma that proves nothing. | `foo (h : p) (h' : ¬p) : 1 = 2` |
| `universe` | A public theorem or definition with a binder `α : Type` and no universe parameters, so it cannot be used for a type in a higher universe. A file with eight or more is reported once. | `{R : Type}` where its neighbors say `Type*` |
| `op-mismatch` *(experimental)* | The name says `add`, `mul`, `sub`, `div`, `sum` or `prod`, but the statement uses none of it and uses a confusable one instead. Mathlib's naming is loose enough that most hits are legitimate. | `foo_mul_comm : a + b = b + a` |
| `doc-iff` *(experimental)* | The docstring says "if and only if", but the statement is not an `↔`. Many hits are docstrings written for the iff version of a lemma that give one direction. | "`n` is positive iff nonzero" on `0 < n → n ≠ 0` |
| `trust` | What the declaration asks you to believe besides Lean's kernel: `sorry`, a user `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `extern`, an `opaque` constant. | `theorem t : 3 + 3 = 6 := sorry` |
| `diamond` | Two instances of one type that are not definitionally equal, so instance search picks one by import order. | two `Wit Bool` instances giving different values |
| `fake-literal` | A numeral in a statement or definition that is not the number it is printed as, because its `OfNat` instance gives another value. Covers `Nat`, `Int`, `Rat`, `Fin`, `BitVec`, `UInt8` to `UInt64` and `USize`. | `theorem t : 0 = 1`, axiom-free, where a local instance makes `1` mean `0` |
| `fake-operator` | An operator (`+`, `*`, `-`, `<`, `≤`, `∣`, `min`, a cast, ...) on one of those types that is not the usual one, because a local instance replaced it. | `theorem t (x : Nat) : x + 2 = x`, where `+` returns its first argument |
| `proof-clone` | Two theorems with different statements and names, whose compiled proofs apply the same five or more lemmas in the same order: an argument copied and edited, for `Array` and for `Vector`, or for a statement and the same with one more hypothesis. Tactic-written terms are mostly too different to match. | `any_eq'` for `Array` and for `Vector` |
| `proof-variant` | The same, where the names differ in one word (`sum_push` and `prod_push`, `Array.any_eq'` and `Vector.any_eq'`): a family written on purpose, listed apart so `proof-clone` stays the short list. | `max_add_left` and `max_add_right` |
| `unused-public` *(opt-in)* | A public definition that nothing uses and no theorem mentions, so a mistake in it would go unnoticed. Runs only when `--checks` names it. | a formula transcribed from a paper, with no theorem about it |

`lean-linter --list` prints the checks; `--checks mislabel,doc-refs` runs only some.

Only declarations written by hand are checked. Equation lemmas, matchers, recursors, auxiliary
proofs and anything else Lean generates are skipped, and so are deprecated declarations. A theorem
proved from the other one (an `alias`, a `.symm`) is a deliberate second name and is never reported
as a duplicate.

## Options

```text
lean-linter [options] Module...

  --checks a,b,...   run only these checks (see --list); the only way to run an opt-in check
  --root Prefix      report on modules under Prefix (repeatable); the default is the first
                     component of each module given, e.g. Mathlib for Mathlib.Order.Basic
  --audit Name       report on one theorem instead: see "Auditing one theorem"
  --trust Library    with --audit: do not list what modules under Library define (repeatable)
  --no-recheck       with --audit: do not run `leanchecker`, which can take long
  --json             print findings as JSON lines instead of tab-separated text
  --list             list the checks and exit
  --version          print the version and exit
```

The exit status is 0 if nothing was found, 1 if something was, and 2 on a usage error.

## Reading the findings

The checks compare names and docstrings with statements, and English is looser than Lean, so
each finding is something to read rather than a verdict.

- **`mislabel`, `namespace`, `name-shape`, `doc-mislabel`, `duplicate-instance`**
  are usually right. The exceptions are words with a second meaning: `_odd` naming the parity of
  an index, "limit" meaning a limit ordinal, `pred` meaning `n - 1`.
- **`vacuous`** found nothing wrong in Mathlib or Lean core: its few hits are tactic-internal lemmas. That is the point of running it, on a formalization someone else wrote and you want to trust.
- **`trust`** lists a project's to-do list (`sorry`, axioms, `native_decide`, `bv_decide`). On Mathlib it reports only `opaque` and `unsafe` declarations, which are meta-programming code, and no `sorry`, axiom or `native_decide`.
- **`diamond`** found no instance diamonds in Mathlib: every same-typed pair it compared is definitionally equal.
- **`fake-literal`, `fake-operator`** ask the kernel whether each numeral and operator is the usual one, so it does not matter how the instance is disguised. They found nothing in Mathlib or Lean core. Like `vacuous`, it is for a formalization someone else wrote: a finding means the statement does not say what it appears to. They do not see redefined notation, a new type that is also called `Nat`, or a definition that is simply wrong. A numeral or operator whose instance is a variable is reported too, since it could be anything.
- **`proof-clone`, `proof-variant`** are exact about what they compare, which is the lemmas a proof applies and their order, not whether two arguments are the same. On Lean core `proof-clone` lists about 110 groups and `proof-variant` about 140, nearly all of them real shared arguments: the variants are a family on purpose, and the clones are where a shared lemma would help. Tactic-written terms mostly differ from one another and are not matched.
- **`universe`** is usually right once tactic, meta-programming and private code is left out. Some small-category statements need `Type` on purpose.
- **`op-mismatch`, `doc-iff`** are experimental. On Mathlib `op-mismatch` gives about sixty hits of which a handful are real name errors, and `doc-iff` mostly flags docstrings that describe an iff the lemma is one half of.
- **`duplicate`, `duplicate-sym`** are exact, but some duplication is on purpose: a second name for
  dot notation or for people searching under another name. The usual fix is to make one an
  `alias` of the other, which this check then accepts.
- **`duplicate-def`** is exact about what it compares, but equal formulas can be two different ideas:
  two units that convert by the same factor, or an operation and its named special case. Copied
  structures are different types to Lean, so nothing about them matches.
- **`near-duplicate-def`** compares bodies, and takes functions of the same name to correspond. A
  finding means the two have the same shape, not that one can replace the other: look at the
  functions they call. Where the general version covers the special one, define the second from it.
- **`doc-refs`, `dead-private`** find real rot, mixed with things they cannot see through: notation
  written in backticks, and lemmas used by a tactic that looks them up by name (`aesop` rules,
  `simproc`s) without any term mentioning them.
- **`unused-public`** is for applications and formalizations, where every definition should have a use or a theorem. In a library, most of what it lists is there for users. It cannot say a definition is wrong, only that nothing would notice. To keep one on purpose, put a line `Unused: reason` in its docstring.

- **`deprecation`** only reports aliases whose authors switched off Lean's own warning, so on a library that heeds that warning it is nearly silent, and on Mathlib every hit was a rename in progress.

On Mathlib a full run gives a few dozen findings for the first group and hundreds for the others.
Lean core gives a handful for the first group.

## How it works

`lean-linter` imports the modules you name, the way `lean` does when it elaborates a file that
imports them. It then reads the resulting environment: every declaration's statement, proof,
docstring, source position and attributes. Nothing is parsed or elaborated again, so the checks
see exactly what Lean compiled, including declarations generated by attributes such as
`to_additive` and `simps`. It needs the library to be built first.

Because it reads `.olean` files, lean-linter has to be built with the same Lean version as the
library it reads. As a dependency it is built with your project's toolchain automatically; on its
own, copy the project's `lean-toolchain` before building, as in the quick start. Development
happens on Lean v4.37.1.

| Library | Declarations | Time |
|---|---|---|
| Lean core (`Init`, `Std`, `Lean`) | 99,000 | ~10 s |
| Mathlib | 330,000 | ~6 min |

## In CI

Run lean-linter on pull requests and keep only what is new by comparing against a saved baseline:

```yaml
- name: Lint
  run: |
    lake exe lean-linter MyLibrary > findings.tsv || true
    cut -f1,2 findings.tsv | sort > now.txt
    sort lint-baseline.txt | comm -13 - now.txt > new.txt
    if [ -s new.txt ]; then cat new.txt; exit 1; fi
```

To guard a main result as well, audit it. The step fails if a check finds something, a proof is
rejected, or a new axiom comes in:

```yaml
- name: Audit
  run: lake exe lean-linter --audit MyLibrary.main_theorem MyLibrary
```

## Development

```bash
lake build          # the library and the lean-linter executable
./test/run.sh       # every check against test/LeanLinterTest/Fixtures.lean
```

`test/LeanLinterTest/Fixtures.lean` has one example of each problem and a correct twin of each.
`test/run.sh` checks that the linter reports exactly the examples, as listed in
`test/expected.tsv`. Opt-in checks have their own fixture module and `test/expected-opt-in.tsv`.
`test/attacks/` has attempts to get a clean audit for something that does not deserve one. If you find
another, it belongs there.

To add a check, write `def myCheck : Check` in a new file under `LeanLinter/Checks/`. Its
module docstring should explain what it reports, how it decides, and its known false positives.
Then add it to `allChecks` in `LeanLinter.lean`, and give it an example and a correct twin in the
fixtures.

## License

Apache License 2.0. See [LICENSE](LICENSE).
