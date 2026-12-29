module

public import EtBase

/-! # Coprimality of distinct integer translates -/

@[expose] public section
namespace ErdosTurk
open Polynomial

/-- A nonconstant irreducible integer polynomial is relatively prime over the
rationals to each of its positive integer translates. -/
theorem shift_coprime (F : ℤ[X]) (hir : Irreducible F) (hdeg : 0 < F.natDegree)
    (d : ℕ) (hd : 0 < d) :
    IsCoprime (F.map (Int.castRingHom ℚ)) ((F.map (Int.castRingHom ℚ)).comp (X + C (d : ℚ))) := by
  let f := F.map (Int.castRingHom ℚ)
  have hi : Irreducible f :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (hir.isPrimitive hdeg.ne')).mp hir
  apply hi.coprime_iff_not_dvd.mpr
  intro h
  have he : f = taylor (d : ℚ) f :=
    eq_of_dvd_of_natDegree_le_of_leadingCoeff h (by simp [f]) (by simp [f])
  have hstep (x : ℚ) : f.eval x = f.eval (x + d) := by
    calc
      f.eval x = (taylor (d : ℚ) f).eval x := congrArg (eval x) he
      _ = f.eval (x + d) := by simp [taylor_apply, eval_comp]
  have hc : f = C (f.eval 0) := by
    apply eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun n : ℕ => (n : ℚ) * d) := by
      intro i j hij
      exact_mod_cast mul_right_cancel₀ (show (d : ℚ) ≠ 0 by positivity) hij
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨n, rfl⟩
    change f.eval ((n : ℚ) * d) = (C (f.eval 0)).eval _
    rw [eval_C]
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ← hstep, ih]
  have hpos : 0 < f.natDegree := by
    rw [show f.natDegree = F.natDegree from natDegree_map_eq_of_injective
      (Int.cast_injective (α := ℚ)) F]
    exact hdeg
  rw [hc, natDegree_C] at hpos
  exact (lt_irrefl 0) hpos

end ErdosTurk
