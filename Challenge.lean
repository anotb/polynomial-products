module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs

@[expose] public section
open Finset Filter Real

namespace ErdosTurk.Expanded
open Polynomial

/-- Erdős and Turk, Problem 1 (1984). For each fixed nonconstant irreducible
integer polynomial, the product of its values determines the selected subset
in every sufficiently late interval of the given width. -/
theorem problem_one :
    ∀ F : ℤ[X], Irreducible F → 0 < F.natDegree →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, ∀ D : ℕ,
        (D : ℝ) * (log (log (x : ℝ)))^2 ≤ c * (log (x : ℝ))^2 →
        ∀ A B : Finset ℕ, A ⊆ Icc x (x + D) → B ⊆ Icc x (x + D) →
          (∏ i ∈ A, F.eval (i : ℤ)) = (∏ i ∈ B, F.eval (i : ℤ)) → A = B := by sorry

end ErdosTurk.Expanded
