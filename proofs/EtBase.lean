module

public import Mathlib

/-! # Distinct products of polynomial values in short intervals -/

@[expose] public section
noncomputable section
namespace ErdosTurk
open Finset Polynomial Real

/-- Every pair of terms at a given distance has a common bound for its gcd
in the sense of divisibility. The bound can depend on the distance. -/
def ShiftControl (f R : ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, i < j → Nat.gcd (f i) (f j) ∣ R (j-i)

def seq (F : ℤ[X]) (n : ℕ) := (F.eval (n : ℤ)).natAbs

end ErdosTurk
