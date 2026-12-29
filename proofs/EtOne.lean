module

public import EtBase

/-! # Bounding one factor by the terms on the other side -/

@[expose] public section
noncomputable section
namespace ErdosTurk
open Finset Real

private theorem gcd_prod_cover (a : ℕ) (f : ℕ → ℕ) (B : Finset ℕ) :
    Nat.gcd a (∏ j ∈ B, f j) ∣ ∏ j ∈ B, Nat.gcd a (f j) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert j B hj ih =>
    rw [prod_insert hj, prod_insert hj]
    exact (gcd_mul_dvd_mul_gcd a (f j) (∏ b ∈ B, f b)).trans (mul_dvd_mul (dvd_refl _) ih)

theorem one_le_side {f R : ℕ → ℕ} (hc : ShiftControl f R)
    (hr : ∀ d : ℕ, 0 < d → 0 < R d) {x D i : ℕ} {B : Finset ℕ}
    (hi : i ∈ Icc x (x+D)) (hb : B ⊆ Icc x (x+D)) (hne : i ∉ B)
    (hfi : 0 < f i) (hp : ∀ j ∈ B, 0 < f j) (hd : f i ∣ ∏ j ∈ B, f j)
    {L : ℝ} (hl : ∀ d ∈ Icc 1 D, log (R d) ≤ L) :
    log (f i) ≤ B.card * L := by
  have hdiv : f i ∣ ∏ j ∈ B, Nat.gcd (f i) (f j) :=
    (Nat.dvd_gcd (dvd_refl _) hd).trans (gcd_prod_cover (f i) f B)
  have hpos (j) (hj : j ∈ B) : 0 < Nat.gcd (f i) (f j) :=
    Nat.gcd_pos_of_pos_right _ (hp j hj)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hfi)
    (Nat.cast_le.mpr (Nat.le_of_dvd (prod_pos hpos) hdiv))
  rw [Nat.cast_prod, Real.log_prod (fun j hj => (Nat.cast_pos.mpr (hpos j hj)).ne')] at hlog
  refine hlog.trans ?_
  have hi' := mem_Icc.mp hi
  calc
    _ ≤ ∑ _j ∈ B, L := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_Icc.mp (hb hj)
      have hn : i ≠ j := fun he => hne (he ▸ hj)
      rcases lt_or_gt_of_ne hn with he | he
      · have hu := Nat.le_of_dvd (hr _ (Nat.sub_pos_of_lt he)) (hc i j he)
        exact (Real.log_le_log (Nat.cast_pos.mpr (hpos j hj)) (Nat.cast_le.mpr hu)).trans
          (hl _ (mem_Icc.mpr (by omega)))
      · have hu := Nat.le_of_dvd (hr _ (Nat.sub_pos_of_lt he)) (hc j i he)
        rw [Nat.gcd_comm] at hu
        exact (Real.log_le_log (Nat.cast_pos.mpr (hpos j hj)) (Nat.cast_le.mpr hu)).trans
          (hl _ (mem_Icc.mpr (by omega)))
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end ErdosTurk
end
end
