module

public import EtBase
public import EtShift

/-! # A single polynomial controlling gcds at a prescribed shift -/

@[expose] public section
noncomputable section
namespace ErdosTurk
open Polynomial

/-- Compute the resultant in the outer variable, keeping the shift as an
indeterminate in the coefficient ring. -/
private def shiftResultant (F : ℤ[X]) : ℤ[X] :=
  let f := F.map (C : ℤ →+* ℤ[X])
  resultant f (f.comp (X + C X)) F.natDegree F.natDegree

private theorem shiftResultant_eval (F : ℤ[X]) (d : ℤ) :
    (shiftResultant F).eval d =
      resultant F (F.comp (X + C d)) F.natDegree F.natDegree := by
  have he : (F.map (C : ℤ →+* ℤ[X])).map (evalRingHom d) = F := by
    ext i
    simp
  change evalRingHom d (shiftResultant F) = _
  unfold shiftResultant
  dsimp only
  rw [← resultant_map_map, map_comp, he, Polynomial.map_add, map_X, map_C,
    coe_evalRingHom, eval_X]

/-- Evaluate the integral Bézout identity at the left endpoint of the pair. -/
private theorem shiftResultant_control (F : ℤ[X]) (hdeg : 0 < F.natDegree) :
    ShiftControl (seq F) (seq (shiftResultant F)) := by
  intro i j hij
  let d : ℤ := ((j - i : ℕ) : ℤ)
  have hd : (i : ℤ) + d = j := by omega
  have hle : (F.comp (X + C d)).natDegree ≤ F.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  obtain ⟨P, Q, _, _, hbez⟩ := exists_mul_add_mul_eq_C_resultant
    F (F.comp (X + C d)) le_rfl hle (Or.inl hdeg.ne')
  have he := congrArg (Polynomial.eval (i : ℤ)) hbez
  rw [eval_add, eval_mul, eval_mul, eval_comp, eval_add, eval_X, eval_C, hd, eval_C] at he
  unfold seq
  rw [shiftResultant_eval, ← Int.natCast_dvd, ← he]
  exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)) _)
    (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)) _)

private theorem shiftResultant_pos (F : ℤ[X]) (d : ℕ)
    (hc : IsCoprime (F.map (Int.castRingHom ℚ))
      ((F.map (Int.castRingHom ℚ)).comp (X + C (d : ℚ)))) :
    0 < seq (shiftResultant F) d := by
  apply Int.natAbs_pos.mpr
  rw [shiftResultant_eval]
  intro hz
  have hq := congrArg (Int.castRingHom ℚ) hz
  rw [← resultant_map_map, map_comp, Polynomial.map_add, map_X, map_C, map_natCast,
    map_zero] at hq
  have hd : (F.map (Int.castRingHom ℚ)).natDegree = F.natDegree :=
    natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) F
  have hres := resultant_ne_zero _ _ hc
  simp only [natDegree_comp, natDegree_X_add_C, mul_one, hd] at hres
  exact hres hq

/-- For a nonconstant irreducible polynomial, the gcd of two values divides
a fixed polynomial in the gap, nonzero at every positive integer gap. -/
theorem control_poly (F : ℤ[X]) (hir : Irreducible F) (hdeg : 0 < F.natDegree) :
    ∃ G : ℤ[X], ShiftControl (seq F) (seq G) ∧ ∀ d : ℕ, 0 < d → 0 < seq G d :=
  ⟨shiftResultant F, shiftResultant_control F hdeg,
    fun d hd => shiftResultant_pos F d (shift_coprime F hir hdeg d hd)⟩

end ErdosTurk
