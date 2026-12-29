module

public import EtBase

/-! # Counting the distances from the first hit at each prime power -/

@[expose] public section
noncomputable section
namespace ErdosTurk
open Finset

private theorem layers (S : Finset ℕ) (v : ℕ → ℕ) (h : ℕ) :
    ∑ l ∈ range h, #(S.filter fun i => l < v i) = ∑ i ∈ S, min h (v i) := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he : (range h).filter (fun l => l < v i) = range (min h (v i)) := by
    ext l
    simp [lt_min_iff]
  rw [sum_boole, he, card_range, Nat.cast_id]

/-- At level `l`, take the first hit in the whole set. Each later hit gives
a distinct positive shift, so we can pay for all hits except one. -/
private theorem layer_bound {f R : ℕ → ℕ} (hc : ShiftControl f R)
    (hr : ∀ d : ℕ, 0 < d → 0 < R d) {x D : ℕ} {T : Finset ℕ}
    (hs : T ⊆ Icc x (x+D)) (hp : ∀ i ∈ T, 0 < f i) (p l : ℕ) :
    #(T.filter fun i => l < (f i).factorization p) - 1 ≤
      #((Icc 1 D).filter fun d => l < (R d).factorization p) := by
  let U := T.filter fun i => l < (f i).factorization p
  by_cases hu : U.Nonempty
  · let a := U.min' hu
    have ha : a ∈ U := U.min'_mem hu
    obtain ⟨hat, hav⟩ := mem_filter.mp ha
    rw [← card_erase_of_mem ha]
    apply card_le_card_of_injOn (fun j => j-a)
    · intro j hj
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      have haj : a < j := lt_of_le_of_ne (U.min'_le _ hj) (Ne.symm hne)
      obtain ⟨hjt, hjv⟩ := mem_filter.mp hj
      have hd : j-a ∈ Icc 1 D := by
        have h₁ := (mem_Icc.mp (hs hat)).1
        have h₂ := (mem_Icc.mp (hs hjt)).2
        rw [mem_Icc]
        omega
      have hg := (Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left (hp a hat).ne')
        (hr _ (mem_Icc.mp hd).1).ne').mpr (hc a j haj) p
      rw [Nat.factorization_gcd (hp a hat).ne' (hp j hjt).ne', Finsupp.inf_apply] at hg
      exact mem_filter.mpr ⟨hd, (lt_min_iff.mpr ⟨hav, hjv⟩).trans_le hg⟩
    · intro i hi j hj he
      change i-a = j-a at he
      have hi' : a ≤ i := U.min'_le _ (mem_erase.mp hi).2
      have hj' : a ≤ j := U.min'_le _ (mem_erase.mp hj).2
      omega
  · change U.card - 1 ≤ _
    simp [not_nonempty_iff_eq_empty.mp hu]

theorem pivot_divides {f R : ℕ → ℕ} (hc : ShiftControl f R)
    (hr : ∀ d : ℕ, 0 < d → 0 < R d) {x D : ℕ} {A B : Finset ℕ}
    (hs : A ∪ B ⊆ Icc x (x+D)) (hp : ∀ i ∈ A ∪ B, 0 < f i)
    (hd : Disjoint A B) (he : (∏ i ∈ A, f i) = ∏ i ∈ B, f i) :
    (∏ i ∈ A, f i) ∣ ∏ d ∈ Icc 1 D, R d := by
  have ha : A ⊆ A ∪ B := subset_union_left
  have hb : B ⊆ A ∪ B := subset_union_right
  have hA : (∏ i ∈ A, f i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => (hp i (ha hi)).ne'
  have hR : ∀ d ∈ Icc 1 D, R d ≠ 0 := fun d hd' => (hr d (mem_Icc.mp hd').1).ne'
  apply (Nat.factorization_le_iff_dvd hA (prod_ne_zero_iff.mpr hR)).mp
  intro p
  let v := fun i => (f i).factorization p
  let w := fun d => (R d).factorization p
  -- Count the side opposite a maximizer. It omits a hit at every relevant level.
  have bound (i : ℕ) (hi : i ∈ A ∪ B) (hmax : ∀ j ∈ A ∪ B, v j ≤ v i)
      (S : Finset ℕ) (hS : S ⊆ A ∪ B) (hne : i ∉ S) :
      (∏ j ∈ S, f j).factorization p ≤ (∏ d ∈ Icc 1 D, R d).factorization p := by
    rw [Nat.factorization_prod_apply (fun j hj => (hp j (hS hj)).ne'),
      Nat.factorization_prod_apply hR]
    calc
      ∑ j ∈ S, v j = ∑ l ∈ range (v i), #(S.filter fun j => l < v j) := by
        rw [layers]
        exact sum_congr rfl fun j hj => (min_eq_right (hmax _ (hS hj))).symm
      _ ≤ ∑ l ∈ range (v i), #((Icc 1 D).filter fun d => l < w d) := by
        refine sum_le_sum fun l hl => ?_
        have hmem : i ∈ (A ∪ B).filter (fun j => l < v j) :=
          mem_filter.mpr ⟨hi, mem_range.mp hl⟩
        refine le_trans ?_ (layer_bound hc hr hs hp p l)
        rw [← card_erase_of_mem hmem]
        exact card_le_card fun j hj => by
          obtain ⟨hj, hv⟩ := mem_filter.mp hj
          exact mem_erase.mpr ⟨fun h => hne (h ▸ hj), mem_filter.mpr ⟨hS hj, hv⟩⟩
      _ ≤ ∑ d ∈ Icc 1 D, w d := by
        rw [layers]
        exact sum_le_sum fun _ _ => min_le_right _ _
  by_cases h : (A ∪ B).Nonempty
  · obtain ⟨i, hi, hmax⟩ := exists_max_image (A ∪ B) v h
    rcases mem_union.mp hi with hiA | hiB
    · rw [he]
      exact bound i hi hmax B hb (disjoint_left.mp hd hiA)
    · exact bound i hi hmax A ha (disjoint_left.mp hd.symm hiB)
  · have hA' := not_nonempty_iff_eq_empty.mp (show ¬ A.Nonempty from fun hn => h (hn.mono ha))
    simp [hA']

end ErdosTurk
