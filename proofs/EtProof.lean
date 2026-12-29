module

public import EtScale
public import EtOne
public import EtPivot
public import EtGrowth
public import EtResultant

/-! # Erdős and Turk, Products of integers in short intervals, Problem 1

For disjoint subsets with equal product M, the product of the resultants
over the D positive distances is divisible by M. Thus log M ≤ D L, where
L bounds each log resultant, and comparison gives (log x)² ≤ 4 D L². -/

@[expose] public section
noncomputable section
namespace ErdosTurk
open Finset Real Polynomial Filter

private theorem no_disjoint {f R : ℕ → ℕ} (hc : ShiftControl f R)
    (hr : ∀ d : ℕ, 0 < d → 0 < R d) {x D : ℕ} {L : ℝ} (hl : 0 ≤ L)
    (hub : ∀ d ∈ Icc 1 D, log (R d) ≤ L)
    (hlo : ∀ i ∈ Icc x (x+D), 0 < f i ∧ log x ≤ 2 * log (f i))
    (hsmall : 4 * (D:ℝ) * L^2 < (log (x:ℝ))^2)
    {A B : Finset ℕ} (ha : A ⊆ Icc x (x+D)) (hb : B ⊆ Icc x (x+D))
    (hd : Disjoint A B) (hne : A.Nonempty) :
    (∏ i ∈ A, f i) ≠ ∏ i ∈ B, f i := by
  intro he
  obtain ⟨i,hi⟩ := hne
  have posB : ∀ j ∈ B, 0 < f j := fun j hj => (hlo _ (hb hj)).1
  have hi' := hlo _ (ha hi)
  have hh : f i ∣ ∏ j ∈ B, f j := he ▸ dvd_prod_of_mem f hi
  have h1 := one_le_side hc hr (ha hi) hb (disjoint_left.mp hd hi) hi'.1 posB hh hub
  have h2 := pivot_divides hc hr (union_subset ha hb)
    (fun n hn => (hlo n (union_subset ha hb hn)).1) hd he
  rw [he] at h2
  have h3 : (B.card:ℝ) * log x ≤ 2 * log (↑(∏ j ∈ B, f j) : ℝ) := by
    rw [Nat.cast_prod, log_prod (fun j hj => (Nat.cast_pos.mpr (posB j hj)).ne'), mul_sum,
      ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun j hj => (hlo j (hb hj)).2
  apply hsmall.not_ge
  refine compare_width (log_natCast_nonneg x) hl (by linarith only [hi'.2,h1]) h3 ?_
  have posR : ∀ d ∈ Icc 1 D, 0 < R d := fun d hd => hr d (mem_Icc.mp hd).1
  have ht := log_le_log (Nat.cast_pos.mpr (prod_pos posB))
    (Nat.cast_le.mpr (Nat.le_of_dvd (prod_pos posR) h2))
  rw [Nat.cast_prod (s := Icc 1 D),
    log_prod (fun d hd => (Nat.cast_pos.mpr (posR d hd)).ne')] at ht
  have hu := sum_le_sum hub
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hu
  exact ht.trans hu

theorem products_unique {f R : ℕ → ℕ} (hc : ShiftControl f R)
    (hr : ∀ d : ℕ, 0 < d → 0 < R d)
    (hup : ∃ C : ℝ, 1 ≤ C ∧ ∀ D d : ℕ, 1 ≤ d → d ≤ D →
      log (R d) ≤ C * (1 + log D))
    (hlo : ∀ᶠ n : ℕ in atTop, 0 < f n ∧ log n ≤ 2 * log (f n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, ∀ D : ℕ,
      (D:ℝ) * (log (log (x:ℝ)))^2 ≤ c * (log (x:ℝ))^2 →
      ∀ A B : Finset ℕ, A ⊆ Icc x (x+D) → B ⊆ Icc x (x+D) →
        (∏ i ∈ A, f i) = (∏ i ∈ B, f i) → A = B := by
  obtain ⟨C,hC,hup⟩ := hup
  obtain ⟨c,hc',hsmall⟩ := small_width C hC
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlo
  refine ⟨c,hc',?_⟩
  filter_upwards [hsmall, eventually_ge_atTop N] with x hx hx'
  intro D hD A B ha hb he
  have hL : 0 ≤ C * (1 + log D) :=
    mul_nonneg (zero_le_one.trans hC) (add_nonneg zero_le_one (log_natCast_nonneg D))
  have hu : ∀ d ∈ Icc 1 D, log (R d) ≤ C * (1 + log D) := by
    intro d hd
    exact hup D d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have hl : ∀ i ∈ Icc x (x+D), 0 < f i ∧ log x ≤ 2 * log (f i) := by
    intro i hi
    have hxi := (mem_Icc.mp hi).1
    obtain ⟨h₁,h₂⟩ := hN i (hx'.trans hxi)
    exact ⟨h₁, (log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans hx.1))
      (Nat.cast_le.mpr hxi)).trans h₂⟩
  have hp : 0 < ∏ i ∈ A ∩ B, f i :=
    prod_pos fun i hi => (hl i (ha (mem_inter.mp hi).1)).1
  have hs : (∏ i ∈ A \ B, f i) = ∏ i ∈ B \ A, f i := by
    apply Nat.eq_of_mul_eq_mul_right hp
    have ha' : A \ B = A \ (A ∩ B) := by ext; simp
    have hb' : B \ A = B \ (A ∩ B) := by ext; simp [and_comm]
    rw [ha',hb',prod_sdiff inter_subset_left,prod_sdiff inter_subset_right,he]
  have hd : Disjoint (A \ B) (B \ A) := disjoint_left.mpr
    fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  have ha' : A \ B ⊆ Icc x (x+D) := sdiff_subset.trans ha
  have hb' : B \ A ⊆ Icc x (x+D) := sdiff_subset.trans hb
  apply Subset.antisymm
  · exact fun i hi => by
      by_contra hn
      exact no_disjoint hc hr hL hu hl (hx.2 D hD) ha' hb' hd
        ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩ hs
  · exact fun i hi => by
      by_contra hn
      exact no_disjoint hc hr hL hu hl (hx.2 D hD) hb' ha' hd.symm
        ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩ hs.symm

/-- Erdős and Turk, Problem 1, Acta Arithmetica 44 (1984), p. 170.
The width c (log x / log log x)² is allowed for every fixed
nonconstant irreducible polynomial over the integers. -/
theorem problem_one (F : ℤ[X]) (hir : Irreducible F) (hdeg : 0 < F.natDegree) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, ∀ D : ℕ,
      (D:ℝ) * (log (log (x:ℝ)))^2 ≤ c * (log (x:ℝ))^2 →
      ∀ A B : Finset ℕ, A ⊆ Icc x (x+D) → B ⊆ Icc x (x+D) →
        (∏ i ∈ A, F.eval (i:ℤ)) = (∏ i ∈ B, F.eval (i:ℤ)) → A = B := by
  obtain ⟨G,hc,hr⟩ := control_poly F hir hdeg
  obtain ⟨c,hc',hu⟩ := products_unique hc hr (poly_upper G) (poly_lower F hdeg)
  refine ⟨c,hc',?_⟩
  filter_upwards [hu] with x hx
  intro D hD A B ha hb he
  apply hx D hD A B ha hb
  simpa [seq, ← Int.natAbsHom_apply, ← map_prod] using congrArg Int.natAbs he

end ErdosTurk
