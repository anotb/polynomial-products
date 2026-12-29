# Checking Erdős and Turk’s Problem 1

[The statement](../Challenge.lean) concerns a fixed nonconstant irreducible
polynomial with integer coefficients. Once x is large enough, the product
of its values determines the subset of integers chosen from [x, x + D]
whenever D (log log x)² ≤ c (log x)². The positive constant c may depend
on the polynomial. The original question appears on
[page 170 of the 1984 paper](https://users.renyi.hu/~p_erdos/1984-17.pdf#page=24).

[The comparison theorem](../Solution.lean) applies
[`ErdosTurk.problem_one`](../proofs/EtProof.lean#L102) directly.
The eight modules under [proofs](../proofs) use only Mathlib and each
other. The single `by sorry` in the detached question marks the statement
given to Comparator. The proof never imports the question.

For a positive distance d, write R(d) for the absolute value of the
shift resultant. After cancelling shared indices,
[`pivot_divides`](../proofs/EtPivot.lean#L57) shows that the common
absolute product M divides the product of R(d) over 1 ≤ d ≤ D.
If log R(d) ≤ L, [summing the logarithms](../proofs/EtProof.lean#L42-L50)
gives log M ≤ D L. The [factor count](../proofs/EtScale.lean#L47)
then gives (log x)² ≤ 4 D L².

## Replay

From the repository root on Linux with Elan, Git, Python 3.10 or later,
Bash, GNU coreutils and Bubblewrap with user namespaces enabled, run

```bash
lake exe cache get
bash verification/replay.sh
```

The [script](replay.sh) builds both modules, audits the axioms and
exports the question and solution separately. Its [local configuration](comparator.json)
adds con-ron and NanoDa to Lean’s kernel for the same theorem selected
by the [registry configuration](../comparator.json). It prints the
directory containing the fresh exports.

The [rejection tests](negative.txt) present an unproved solution, remove
the irreducibility hypothesis and allow degree zero. The last change
would admit the constant polynomial 2, for which distinct singletons
give identical products.

Run `python3 -B verification/check.py` to check the [input hashes](inputs.sha256),
statement correspondence and recorded [axioms](audit.txt), [export hashes](exports.sha256)
and [kernel results](comparator.txt) without rebuilding.
