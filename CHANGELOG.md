# Changelog

## 0.9.0

Two new checks, on by default, so a run may report more than 0.8.1 did, and a report on a single theorem.

- `--audit Theorem`: what a theorem asks you to read. Its statement with and without notation, every definition it rests on outside Lean and Mathlib, its axioms, and what the checks find in those. The proofs it rests on are run through the kernel again by `leanchecker`, and Mathlib is recognized by where it was installed from, not by its name. `--trust Library` leaves out another library, `--no-recheck` the second look at the proofs.
- `fake-literal`: a numeral that is not the number it is printed as. A local `OfNat Nat 1` instance with value `0` gives a theorem that prints as `0 = 1`, uses no axioms and passes every external checker, because it says `0 = 0`. The check asks the kernel for the value of each numeral, so an instance whose type hides what it is (David Budden's example, now a fixture) is found too.
- `fake-operator`: the same for operators, such as a local `+` on `Nat` that returns its first argument, which proves `x + 2 = x`. The usual operator is looked up in an environment with only Lean's `Init`, so the linted library cannot change it.
- Neither reports anything in Mathlib or Lean core.

The test passes on 4.36.0 and 4.37.1.

## 0.8.1

Fixes a hang. No change to what the checks report.

- `mislabel`, and in principle `duplicate-def`, could run practically forever on a library whose statements or definitions reuse large subterms. Lean stores a repeated subterm once, but these checks walked it again at every place it occurs, which takes exponential time when such terms are nested. Found on `Analysis/JiangSu` and `Analysis/Pureness` in openai/math, where `mislabel` had not finished after nine minutes; it now takes two seconds.
- The test includes terms that would take 2¹⁰⁰ steps to walk that way.

The test passes on 4.34.1, 4.35.0, 4.36.0 and 4.37.1.

## 0.8.0

One new check, on by default, so a run may report more than 0.7.0 did.

- `near-duplicate-def`: a definition that is another one with a parameter added and passed along to the functions it calls, as when a file is copied to handle a more general case. `duplicate-def` needs the two to be the same.

The test passes on 4.35.0, 4.36.0 and 4.37.1.

## 0.7.0

One new check, on by default, so a run may report more than 0.6.0 did.

- `duplicate-def`: two definitions with the same type and body, and theorems that differ only in which copy they are about. `duplicate` compares statements as written, so a definition copied into a second file hid itself and every lemma copied with it.
- `trust` names the tactic that was used. It reported `bv_decide` proofs as "uses `native_decide`", which their source never mentions. On older Lean, where both tactics leave the same axiom, the message names both.
- Developed on Lean 4.37.1.

The test passes on 4.35.0, 4.36.0 and 4.37.1.

## 0.6.0

One new check, opt-in.

- `unused-public`: a public definition that nothing uses and no theorem mentions. `dead-private` covers private code only, so a public helper with a wrong formula and no theorem about it went unreported. A docstring line `Unused: reason` keeps a definition on purpose.
- Checks can now be opt-in: `--list` marks them, and they run only when `--checks` names them. What a default run reports has not changed.

The test passes on 4.29.1, 4.36.0 and 4.37.1.

## 0.5.4

Builds on Lean 4.37. In 4.37 the imported constants of an environment are stored in a trie, and `env.constants.map₁.toList`, which the `doc-refs` check used to collect every known name, no longer exists. The check now reads each imported module's `constNames`, which every Lean the linter builds with has. The test passes with 28 findings on 4.29.1, 4.36.0 and 4.37.0-rc1. No change to what the checks report.

## 0.5.3

Lean 4.36.0. The linter now builds on Lean 4.36.0, and its test, 28 findings on the fixtures, passes there. No change to the checks.

## 0.5.2

Builds on older Lean. Lean Studio builds this linter with the Lean version of the project being checked, and `ConstantInfo.isTheorem` does not exist before 4.35, so on Lean 4.29.1 nine checks failed to compile and the linter did not run at all. The checks now use their own `ConstantInfo.isThm`, which matches the theorem constructor. The test passes with 28 findings on 4.29.1 and 4.36.0-rc1. No change to what the checks report.

## 0.5.1

Lean 4.35.0. The linter now builds on Lean 4.35.0 (it was developed on 4.35.0-rc4), and its test, 28 findings on the fixtures, passes there. No change to the checks.

## 0.5.0

`proof-clone` is split in two. On Lean core the 0.4.0 check listed 247 groups, 137 of which were a family of lemmas written on purpose (`sum_push` and `prod_push`, `Array.any_eq'` and `Vector.any_eq'`: names that differ in one word).

- `proof-clone` now lists only the groups whose names differ in more than one word: about 110 on Lean core.
- `proof-variant` lists the one-word families, listed apart.
- Each group is reported at its first theorem in file order, so the output is stable.

## 0.4.0

One new check.

- `proof-clone`: two theorems with different statements whose proofs apply the same lemmas in the same order (five or more, plumbing such as `Eq.symm` and `congrArg` left out). It reads the compiled proof terms, so it is not fooled by renamed variables or reformatted tactic scripts. On Lean core it lists 247 groups.

## 0.3.0

Two new checks, and fewer false positives. The fixes come from running the linter on FloatLib, a
numerics library, where every finding in `mislabel` and `name-shape` and most in `doc-refs` was wrong.

Fewer false positives:

- `mislabel`: `¬Even n` says `n` is odd, and `¬Odd n` says it is even, so a lemma named `..._odd` with
  the hypothesis `¬Even n` is no longer reported.
- `name-shape`: `n + 1 ≤ m` (and `Nat.succ n ≤ m`) is how `n < m` is written on `Nat`, so a `_lt` lemma
  concluding it is no longer reported. `_pos` after `mono`, `monotone`, `anti`, `antitone`,
  `strictMono` or `strictAnti` means "on the positives", not "strictly", and is no longer reported.
- `doc-refs`: a docstring that names the declaration's own parameter, a keyword the project adds to
  the grammar, a built-in attribute (`implemented_by`), or a stretch from the middle of a module name
  (`Packed.Product` for `Foo.Packed.Product.Proof`) is no longer reported.

Each of these has a regression fixture in `test/`, and `wrong_odd` stays reported as a control.

Two new checks.

- `trust`: `sorry`, user axioms, `native_decide`, `unsafe`, `implemented_by`, `extern` and `opaque`, so a reader can see what a formalization asks them to believe besides the kernel. On Mathlib it lists only `opaque` and `unsafe` meta-programming code.
- `diamond`: same-typed instances that are not definitionally equal (at instance transparency, then default). None in Mathlib.

## 0.2.0

Four new checks, bringing the total to fourteen.

- `vacuous`: statements that say nothing, such as a conclusion `True`, a hypothesis `False`, or two contradictory hypotheses. Found nothing wrong in Mathlib or Lean core.
- `universe`: public declarations with a binder `α : Type` and no universe parameters, so they cannot be used at a higher universe. A file with eight or more is reported once.
- `op-mismatch` (experimental): a name that says `add`, `mul`, `sub`, `div`, `sum` or `prod` while the statement uses a confusable operation instead.
- `doc-iff` (experimental): a docstring that says "if and only if" on a statement that is not an `↔`.

Also: the README now says which checks are reliable and which are experimental.

## 0.1.0

First release: `mislabel`, `namespace`, `name-shape`, `doc-mislabel`, `doc-refs`, `deprecation`, `duplicate`, `duplicate-sym`, `duplicate-instance` and `dead-private`, with `--checks`, `--root`, `--json`, `--list` and `--version`.
