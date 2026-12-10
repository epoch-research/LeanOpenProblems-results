import FormalConjecturesUtil

/-! # Sparse tables with prescribed local behavior in each row -/
namespace Erdos138.DepRowCond
open Finset

variable {I Z A : Type*} [Fintype I] [Fintype Z] [DecidableEq I] [DecidableEq Z]

private theorem card_zero_mul_le {H : ℕ} (hH : 0 < H) (g : Finset (Z → Fin H)) (D : Finset Z) :
    H ^ D.card * (g.filter fun r ↦ ∀ z ∈ D, (r z).val = 0).card ≤ H ^ Fintype.card Z := by
  classical
  let choices (z : Z) : Finset (Fin H) := if z ∈ D then {⟨0,hH⟩} else univ
  have hs : (g.filter fun r ↦ ∀ z ∈ D, (r z).val = 0) ⊆ Fintype.piFinset choices := by
    intro r hr
    apply Fintype.mem_piFinset.2
    intro z
    by_cases hz : z ∈ D
    · simp [choices,hz,Fin.ext_iff, (mem_filter.1 hr).2 z hz]
    · simp [choices,hz]
  refine (Nat.mul_le_mul_left _ (card_le_card hs)).trans_eq ?_
  rw [Fintype.card_piFinset]
  have hpow : (H ^ D.card) = ∏ z : Z, if z ∈ D then H else 1 := by simp
  rw [hpow, ← prod_mul_distrib]
  calc _ = ∏ _z : Z, H := prod_congr rfl (fun z _ ↦ by by_cases hz : z ∈ D <;> simp [choices,hz])
       _ = _ := by simp

private theorem row_zero_bound {H : ℕ} (hH : 0 < H) (g : Finset (Z → Fin H)) (D : Finset Z)
    (hg : H ^ Fintype.card Z ≤ 2*g.card) :
    H ^ D.card * (g.filter fun r ↦ ∀ z ∈ D, (r z).val = 0).card ≤ 2 ^ D.card * g.card := by
  classical
  by_cases h : D = ∅
  · simp [h]
  · refine ((card_zero_mul_le hH g D).trans hg).trans (Nat.mul_le_mul_right _ ?_)
    have hh := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h)
    exact (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ D.card by omega))

variable {Y : I → Type*} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]

noncomputable def zeroCylinder {H : ℕ} (good : (i : I) → Finset (Y i → Fin H)) (D : Finset (Sigma Y)) :=
  (Fintype.piFinset good).filter fun f ↦ ∀ q ∈ D, (f q.1 q.2).val = 0

theorem cylinder_bound {H : ℕ} (hH : 0 < H) (good : (i : I) → Finset (Y i → Fin H))
    (hgood : ∀ i, H ^ Fintype.card (Y i) ≤ 2 * (good i).card) (D : Finset (Sigma Y)) :
    H ^ D.card * (zeroCylinder good D).card ≤ 2 ^ D.card * (Fintype.piFinset good).card := by
  classical
  let F (i : I) := (univ : Finset (Y i)).filter fun z ↦ (⟨i,z⟩ : Sigma Y) ∈ D
  let G (i : I) := (good i).filter fun r ↦ ∀ z ∈ F i, (r z).val = 0
  have hsum : ∑ i : I, (F i).card = D.card := by
    have heq : (univ : Finset I).sigma F = D := by
      ext ⟨i,z⟩; simp [F]
    simpa using (Finset.card_sigma (s := (univ : Finset I)) (t := F)).symm.trans (congrArg Finset.card heq)
  have hle : zeroCylinder good D ⊆ Fintype.piFinset G := by
    intro f hf
    rw [zeroCylinder, mem_filter, Fintype.mem_piFinset] at hf
    exact Fintype.mem_piFinset.2 fun i ↦ mem_filter.2 ⟨hf.1 i,fun z hz ↦ hf.2 ⟨i,z⟩ (mem_filter.1 hz).2⟩
  refine (Nat.mul_le_mul_left _ (card_le_card hle)).trans ?_
  rw [Fintype.card_piFinset, Fintype.card_piFinset, ← hsum, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod' fun i _ ↦ row_zero_bound hH (good i) (F i) (hgood i)

theorem exists_sparse_avoid {H : ℕ} (hH : 0 < H) (good : (i : I) → Finset (Y i → Fin H))
    (hgood : ∀ i, H ^ Fintype.card (Y i) ≤ 2 * (good i).card)
    (events : Finset A) (tests : A → Finset (Sigma Y)) (k v : ℕ)
    (hk : ∀ a ∈ events, (tests a).card ≤ k) (hbudget : events.card * 4^k < H^v) :
    ∃ table : (i : I) → Y i → Fin H, (∀ i, table i ∈ good i) ∧
      ∀ a ∈ events, ((tests a).filter fun p ↦ (table p.1 p.2).val = 0).card < v := by
  classical
  let G := Fintype.piFinset good
  let bad (a : A) := ((tests a).powersetCard v).biUnion (zeroCylinder good)
  have hgpos : 0 < G.card := Finset.card_pos.2 (Fintype.piFinset_nonempty.2 (fun i ↦ card_pos.1 (by
    have := hgood i; have := pow_pos hH (Fintype.card (Y i)); omega)))
  have bound a (ha : a ∈ events) : H^v * (bad a).card ≤ 4^k * G.card := by
    have hc (D) (hd : D ∈ (tests a).powersetCard v) : H^v * (zeroCylinder good D).card ≤ 2^k * G.card := by
      obtain ⟨hD,hDv⟩ := mem_powersetCard.1 hd
      have h := cylinder_bound hH good hgood D
      rw [hDv] at h
      exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hDv ▸ (card_le_card hD).trans (hk a ha))))
    have hpow : ((tests a).powersetCard v).card ≤ 2^k := calc
      _ ≤ (tests a).powerset.card := card_le_card (fun D hd ↦ mem_powerset.2 (mem_powersetCard.1 hd).1)
      _ ≤ _ := by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) (hk a ha)
    calc H^v * (bad a).card ≤ H^v * ∑ D ∈ (tests a).powersetCard v, (zeroCylinder good D).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
         _ = ∑ D ∈ (tests a).powersetCard v, H^v * (zeroCylinder good D).card := mul_sum ..
         _ ≤ ∑ _D ∈ (tests a).powersetCard v, 2^k * G.card := sum_le_sum hc
         _ = ((tests a).powersetCard v).card * (2^k * G.card) := by simp
         _ ≤ 2^k * (2^k * G.card) := Nat.mul_le_mul_right _ hpow
         _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  have htotal : H^v * (events.biUnion bad).card ≤ (events.card * 4^k) * G.card := calc
    _ ≤ H^v * ∑ a ∈ events, (bad a).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ a ∈ events, H^v * (bad a).card := mul_sum ..
    _ ≤ ∑ _a ∈ events, 4^k * G.card := sum_le_sum bound
    _ = _ := by simp [mul_assoc]
  have hlt : (events.biUnion bad).card < G.card :=
    Nat.lt_of_mul_lt_mul_left (htotal.trans_lt (Nat.mul_lt_mul_of_pos_right hbudget hgpos))
  obtain ⟨table,hg,hnb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨table, Fintype.mem_piFinset.1 hg, ?_⟩
  intro a ha
  by_contra! hh
  obtain ⟨D, hD, hV⟩ := le_card_iff_exists_subset_card.1 hh
  apply hnb (mem_biUnion.2 ⟨a,ha,mem_biUnion.2 ⟨D,mem_powersetCard.2 ⟨hD.trans (filter_subset ..),hV⟩,?_⟩⟩)
  exact mem_filter.2 ⟨hg,fun p hp ↦ (mem_filter.1 (hD hp)).2⟩
end Erdos138.DepRowCond
