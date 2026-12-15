import Submission.Reduction

/-!
# Endpoint cases of the matching upper bound

For two edges the adjacent-level comparison is a complement injection. At the
first nontrivial ground-set size, averaging over permutations gives the bound
for the clique, independently of the matching number.
-/

namespace Erdos1020

open Finset

variable {n r k : ℕ}

/-- For two edges the complement of a lower member is a missing upper member. -/
theorem adjacent_two (hr : 2 ≤ r) : Adjacent r 2 := by
  intro n S hs F B _ hB _ hm
  have hl : B.card ≤ (S.powersetCard r \ F).card := by
    apply card_le_card_of_injOn (fun b ↦ S \ b)
    · intro b hb
      obtain ⟨hbs, hbc⟩ := mem_powersetCard.mp (hB hb)
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
      · rw [card_sdiff_of_subset hbs, hbc]; omega
      · intro he
        apply hm
        refine ⟨0, ![b, S \ b], hb, ?_, ?_⟩
        · intro i hi
          fin_cases i
          · exact (hi rfl).elim
          · exact he
        · intro i j hij
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact disjoint_sdiff_self_right (x := b) (y := S)
          · exact disjoint_sdiff_self_left (x := b) (y := S)
          · exact (hij rfl).elim
    · intro b hb d hd he
      have hbs := (mem_powersetCard.mp (hB hb)).1
      have hds := (mem_powersetCard.mp (hB hd)).1
      simpa only [Finset.sdiff_sdiff_eq_self hbs, Finset.sdiff_sdiff_eq_self hds] using
        congrArg (fun x ↦ S \ x) he
  have he : starSize S.card (2 - 1) (r - 1) = (S.card - (2 - 1)).choose r := by
    change S.card.choose (r - 1) - (S.card - 1).choose (r - 1) = (S.card - 1).choose r
    rw [Nat.choose_symm_of_eq_add (n := S.card) (a := r - 1) (b := r) (by omega)]
    have ha := Nat.choose_succ_left (S.card - 1) r (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ S.card by omega)] at ha
    rw [ha, Nat.add_sub_cancel_left]
  rw [he]
  exact Nat.mul_le_mul_right _ hl

/-- A fixed edge is carried to each edge in the whole level equally often. -/
lemma count_perms (F : Finset (Finset (Fin n))) (hF : ∀ e ∈ F, e.card = r)
    (e : Finset (Fin n)) (he : e.card = r) :
    n.choose r * (∑ σ : Equiv.Perm (Fin n), if e.map σ.toEmbedding ∈ F then 1 else 0) =
      Fintype.card (Equiv.Perm (Fin n)) * F.card := by
  let A := (univ : Finset (Fin n)).powersetCard r
  let χ (a : Finset (Fin n)) : ℕ := if a ∈ F then 1 else 0
  have hc : A.card = n.choose r := by simp [A]
  calc
    _ = ∑ _a ∈ A, ∑ σ : Equiv.Perm (Fin n), χ (e.map σ.toEmbedding) := by
      simp [χ, hc]
    _ = ∑ a ∈ A, ∑ σ : Equiv.Perm (Fin n), χ (a.map σ.toEmbedding) := by
      refine sum_congr rfl fun a ha ↦ ?_
      obtain ⟨τ, rfl⟩ := Equiv.Perm.exists_map_finset_eq e a
        (he.trans (mem_powersetCard.mp ha).2.symm)
      simp only [map_map]
      exact (Equiv.sum_comp (Equiv.mulRight τ) (fun σ ↦ χ (e.map σ.toEmbedding))).symm
    _ = ∑ σ : Equiv.Perm (Fin n), F.card := by
      rw [sum_comm]
      refine sum_congr rfl fun σ _ ↦ ?_
      simp only [χ, ← card_filter]
      apply card_bij (fun a _ ↦ a.map σ.toEmbedding)
      · exact fun _ ha ↦ (mem_filter.mp ha).2
      · exact fun _ _ _ _ h ↦ map_injective σ.toEmbedding h
      · intro a ha
        have h : (a.map σ.symm.toEmbedding).map σ.toEmbedding = a := by
          ext x
          simp
        refine ⟨a.map σ.symm.toEmbedding, mem_filter.mpr ⟨?_, by rwa [h]⟩, h⟩
        exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, hF a ha]⟩
    _ = _ := by simp

/-- The partition bound, in a form that does not require `n` to be a multiple of `r`. -/
theorem partition_bound (hn : r * k ≤ n)
    (F : Finset (Finset (Fin n))) (hF : ∀ e ∈ F, e.card = r)
    (hm : ¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ F) ∧
      Pairwise (fun i j ↦ Disjoint (g i) (g j))) :
    k * F.card ≤ n.choose r * (k - 1) := by
  let v : Fin r × Fin k ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hn)
  let a (i : Fin k) : Finset (Fin n) := univ.image (fun x ↦ v (x,i))
  have ha (i : Fin k) : (a i).card = r := by
    have hinj : Function.Injective (fun x ↦ v (x,i)) := fun _ _ h ↦ (Prod.mk.inj (v.injective h)).1
    simp [a, card_image_of_injective _ hinj]
  let χ (σ : Equiv.Perm (Fin n)) (i : Fin k) : ℕ :=
    if (a i).map σ.toEmbedding ∈ F then 1 else 0
  have hb (σ : Equiv.Perm (Fin n)) : ∑ i, χ σ i ≤ k - 1 := by
    let g (i : Fin k) := (a i).map σ.toEmbedding
    have hd : Pairwise (fun i j ↦ Disjoint (g i) (g j)) := by
      intro i j hij
      rw [disjoint_left]
      intro y hi hj
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
      obtain ⟨z, hz, h⟩ := mem_map.mp hj
      have he : z = x := σ.toEmbedding.injective h
      subst z
      obtain ⟨u, _, rfl⟩ := mem_image.mp hx
      obtain ⟨w, _, hw⟩ := mem_image.mp hz
      exact hij (Prod.mk.inj (v.injective hw)).2.symm
    have ht : (univ.filter (fun i ↦ g i ∈ F)) ⊂ univ := by
      refine ⟨filter_subset _ _, fun h ↦ hm ⟨g, ?_, hd⟩⟩
      exact fun i ↦ (mem_filter.mp (h (mem_univ i))).2
    have h := card_lt_card ht
    rw [card_univ, Fintype.card_fin] at h
    simp only [χ, ← card_filter]
    exact Nat.le_sub_one_of_lt h
  have hp : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = ∑ _i : Fin k, Fintype.card (Equiv.Perm (Fin n)) * F.card := by
      simp [mul_left_comm]
    _ = ∑ i : Fin k, n.choose r * ∑ σ, χ σ i := by
      exact sum_congr rfl fun i _ ↦ (count_perms F hF _ (ha i)).symm
    _ = n.choose r * ∑ σ, ∑ i, χ σ i := by rw [← mul_sum, sum_comm]
    _ ≤ n.choose r * ∑ _σ : Equiv.Perm (Fin n), (k - 1) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun σ _ ↦ hb σ)
    _ = _ := by simp [mul_left_comm]

theorem upper_of_exact (hr : 0 < r) (hk : 0 < k) (hn : r * k = n)
    (F : Finset (Finset (Fin n))) (hF : ∀ e ∈ F, e.card = r)
    (hm : ¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ F) ∧
      Pairwise (fun i j ↦ Disjoint (g i) (g j))) :
    F.card ≤ (r * k - 1).choose r := by
  subst n
  have h := partition_bound (k := k) le_rfl F hF hm
  have hp := Nat.mul_pos hr hk
  have he := Nat.choose_mul_succ_eq (r*k-1) r
  rw [Nat.sub_add_cancel hp, ← Nat.mul_sub_one] at he
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_comm _ ((r*k-1).choose r), he]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_left r h

end Erdos1020
