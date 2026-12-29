module

public import EtBase

/-! # Logarithmic growth of absolute polynomial values -/

@[expose] public section
noncomputable section
namespace ErdosTurk
open Finset Real Polynomial Filter

/-- Bound the value by the sum of the absolute coefficients times the
largest power of the argument. -/
private theorem abs_eval_bound (G : ℤ[X]) {D d : ℕ} (hd : 1 ≤ d) (hD : d ≤ D) :
    seq G d ≤ ((∑ i ∈ range (G.natDegree + 1), (G.coeff i).natAbs) + 1) * D^G.natDegree := by
  rw [seq, eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ range (G.natDegree + 1), (G.coeff i * (d:ℤ)^i).natAbs :=
      Int.natAbs_sum_le _ _
    _ ≤ ∑ i ∈ range (G.natDegree + 1), (G.coeff i).natAbs * D^G.natDegree := by
      refine sum_le_sum fun i hi => ?_
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hD i).trans
        (Nat.pow_le_pow_right (hd.trans hD) (Nat.le_of_lt_succ (mem_range.mp hi))))
    _ ≤ _ := by
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem poly_upper (G : ℤ[X]) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D d : ℕ, 1 ≤ d → d ≤ D →
      log (seq G d) ≤ C * (1 + log D) := by
  let A := (∑ i ∈ range (G.natDegree + 1), (G.coeff i).natAbs) + 1
  have hA : 0 < (A:ℝ) := by unfold A; positivity
  have hlog := Real.log_natCast_nonneg A
  have hdeg := Nat.cast_nonneg (α := ℝ) G.natDegree
  refine ⟨log A + G.natDegree + 1, by linarith, ?_⟩
  intro D d hd hD
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hd.trans hD
  have hn := Real.log_natCast_nonneg D
  by_cases hz : seq G d = 0
  · rw [hz, Nat.cast_zero, Real.log_zero]
    positivity
  have hp : 0 < (seq G d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hu : log (seq G d) ≤ log ((A:ℝ) * (D:ℝ)^G.natDegree) :=
    Real.log_le_log hp (by exact_mod_cast abs_eval_bound G hd hD)
  rw [log_mul hA.ne' (pow_pos hD' _).ne', log_pow] at hu
  linarith [mul_nonneg hlog hn]

/-- Outside the finitely many roots of F(X) - F(0), the nonzero
difference F(n) - F(0) is a multiple of n. -/
private theorem eventually_linear (F : ℤ[X]) (hf : 1 ≤ F.natDegree) :
    ∀ᶠ n : ℕ in atTop, n ≤ 2 * seq F n := by
  have hne : F - C (F.eval 0) ≠ 0 := by
    intro he
    have h := congrArg natDegree he
    rw [natDegree_sub_C, natDegree_zero] at h
    omega
  obtain ⟨B, hB⟩ := (finite_setOfPred_isRoot hne).bddAbove
  filter_upwards [eventually_ge_atTop (B.toNat + 1),
    eventually_ge_atTop (2 * (F.eval 0).natAbs)] with n hn h₀
  have hdiff : F.eval (n:ℤ) - F.eval 0 ≠ 0 := by
    intro he
    have hr : IsRoot (F - C (F.eval 0)) (n:ℤ) := by
      rw [IsRoot.def, eval_sub, eval_C, he]
    have hle : (n:ℤ) ≤ B := hB hr
    omega
  have hd : (n:ℤ) ∣ F.eval (n:ℤ) - F.eval 0 := by
    simpa only [sub_zero] using sub_dvd_eval_sub (n:ℤ) 0 F
  have hl := (Int.natAbs_le_of_dvd_ne_zero hd hdiff).trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_natCast] at hl
  unfold seq
  omega

theorem poly_lower (F : ℤ[X]) (hf : 1 ≤ F.natDegree) :
    ∀ᶠ n : ℕ in atTop, 0 < seq F n ∧ log n ≤ 2 * log (seq F n) := by
  filter_upwards [eventually_linear F hf, eventually_ge_atTop 4] with n hn h4
  have hs : 2 ≤ seq F n := by omega
  have hsq : n ≤ seq F n ^ 2 := hn.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hs)
  refine ⟨by omega, ?_⟩
  have h : log n ≤ log ((seq F n : ℝ)^2) :=
    Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hsq)
  simpa only [log_pow, Nat.cast_ofNat] using h

end ErdosTurk
