module

public import EtBase

/-! # The minimum width forced by two equal products -/

@[expose] public section
noncomputable section
namespace ErdosTurk
open Finset Real Filter

theorem small_width (C : ℝ) (hC : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, 1 < x ∧
      ∀ D : ℕ, (D:ℝ) * (log (log (x:ℝ)))^2 ≤ c * (log (x:ℝ))^2 →
      4 * (D:ℝ) * (C * (1 + log (D:ℝ)))^2 < (log (x:ℝ))^2 := by
  have hC' : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hden : 0 < 100*C^2 := by positivity
  refine ⟨(100 * C^2)⁻¹,by positivity,?_⟩
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop 1)] with x hx hx'
  change 1 ≤ log (log (x:ℝ)) at hx'
  have hlog : 0 < log (x:ℝ) := log_pos (by exact_mod_cast hx)
  refine ⟨hx,?_⟩
  intro D hD
  have hd : (D:ℝ) ≤ (log (x:ℝ))^2 := by
    calc
      _ ≤ (D:ℝ) * (log (log (x:ℝ)))^2 :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hx')
      _ ≤ _ := hD
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _)
        (inv_le_one_of_one_le₀ (by nlinarith))
  have hlogD : log D ≤ 2 * log (log (x:ℝ)) := by
    rcases D.eq_zero_or_pos with h|h
    · simp only [h,Nat.cast_zero,log_zero]
      linarith
    · simpa using log_le_log (by positivity : (0:ℝ) < D) hd
  rw [← div_eq_inv_mul, le_div_iff₀ hden] at hD
  have h₁ := pow_le_pow_left₀ (add_nonneg zero_le_one (log_natCast_nonneg D))
    (show 1 + log D ≤ 3 * log (log (x:ℝ)) by linarith) 2
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4 * (D:ℝ) * C^2 by positivity)
  linarith only [hD,h₂,sq_pos_of_pos hlog,
    show 0 ≤ (D:ℝ)*(log (log (x:ℝ)))^2*(100*C^2) by positivity]

/-- Write H = log x and P = log M, with s factors on one side of the equality. -/
theorem compare_width {D : ℕ} {H L P s : ℝ} (hh : 0 ≤ H) (hl : 0 ≤ L)
    (hlower : H ≤ 2*s*L) (hbulk : s*H ≤ 2*P) (hupper : P ≤ (D : ℝ) * L) :
    H^2 ≤ 4 * (D : ℝ) * L^2 := by
  linarith only [mul_le_mul_of_nonneg_right hlower hh,
    mul_le_mul_of_nonneg_right hbulk hl,mul_le_mul_of_nonneg_right hupper hl]

end ErdosTurk
