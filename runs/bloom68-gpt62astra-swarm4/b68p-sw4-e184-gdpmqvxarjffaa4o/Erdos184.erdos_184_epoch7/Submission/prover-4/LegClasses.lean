import Submission.LegTypes

/-!
# Coloring and cutting finite families

Greedily color a family of three-vertex footprints. The second lemma refines
any key into bins of bounded size by numbering the members of each fiber;
only one extra bin per original key is charged.
-/

open Finset

namespace EG.Low

universe u v

open scoped Classical in
private theorem color_footprints {α : Type u} {β : Type v} (F : α → Finset β) (s : Finset α)
    {d : ℕ} (hdeg : ∀ i ∈ s, (s.filter fun j ↦ ¬ Disjoint (F i) (F j)).card ≤ d) :
    ∃ c : α → Fin (d+1), (s : Set α).Pairwise (fun i j ↦ c i = c j → Disjoint (F i) (F j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert a s ha ih =>
    have sub : s ⊆ insert a s := subset_insert ..
    obtain ⟨c, hc⟩ := ih fun i hi ↦
      (card_le_card (filter_subset_filter _ sub)).trans (hdeg _ (sub hi))
    let N := s.filter (fun j ↦ ¬ Disjoint (F a) (F j))
    have hN : N.card ≤ d := (card_le_card (filter_subset_filter _ sub)).trans (hdeg a (mem_insert_self ..))
    have hlt : (N.image c).card < (univ : Finset (Fin (d+1))).card := by
      simpa only [card_univ, Fintype.card_fin] using Nat.lt_succ_of_le (card_image_le.trans hN)
    obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hf {j : α} (hj : j ∈ s) (eq : t = c j) : Disjoint (F a) (F j) := by
      by_contra hn
      exact ht (mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, hn⟩, eq.symm⟩)
    refine ⟨fun i ↦ if i = a then t else c i, ?_⟩
    rw [coe_insert, Set.pairwise_insert]
    constructor
    · intro i hi j hj hij
      have hia : i ≠ a := ne_of_mem_of_not_mem hi ha
      have hja : j ≠ a := ne_of_mem_of_not_mem hj ha
      simpa only [if_neg hia, if_neg hja] using hc hi hj hij
    · intro j hj haj
      simp only [if_neg haj.symm]
      exact ⟨hf hj, fun he ↦ (hf hj he.symm).symm⟩

open scoped Classical in
/-- A load bound per vertex gives a greedy coloring of the legs into matchings. -/
theorem exists_legColor {V : Type u} (P : Finset (Leg V)) {d : ℕ}
    (h : ∀ x, (P.filter fun j ↦ x ∈ j.foot).card ≤ d) :
    ∃ c : Leg V → Fin (3*d+1), (P : Set (Leg V)).Pairwise
      (fun i j ↦ c i = c j → Disjoint i.foot j.foot) := by
  classical
  apply color_footprints Leg.foot P
  intro i _
  let f (x : V) := P.filter fun j ↦ x ∈ j.foot
  have hsub : (P.filter fun j ↦ ¬Disjoint i.foot j.foot) ⊆ i.foot.biUnion f := by
    intro j hj
    obtain ⟨hjP, hn⟩ := mem_filter.mp hj
    obtain ⟨x, hxi, hxj⟩ := not_disjoint_iff.mp hn
    exact mem_biUnion.mpr ⟨x, hxi, mem_filter.mpr ⟨hjP, hxj⟩⟩
  have hfoot : i.foot.card ≤ 3 := calc
    i.foot.card ≤ ({i.b,i.c} : Finset V).card + 1 := card_insert_le ..
    _ ≤ (({i.c} : Finset V).card + 1) + 1 := Nat.add_le_add_right (card_insert_le ..) _
    _ = _ := by simp
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ d fun x _ ↦ h x).trans
    (Nat.mul_le_mul_right _ hfoot))

open scoped Classical in
/-- Split each fiber of `c` into bins of size at most `cap`. There are at most
`|C| + m` nonempty bins when the total mass is at most `m * cap`. -/
theorem exists_bins {α : Type u} {C : Type v} [Fintype C] (s : Finset α) (c : α → C)
    {cap m : ℕ} (hc : 0 < cap) (hm : s.card ≤ m * cap) :
    ∃ k : α → C × ℕ, (∀ j, (k j).1 = c j) ∧
      (s.image k).card ≤ Fintype.card C + m ∧ ∀ q, (s.filter fun j ↦ k j = q).card ≤ cap := by
  classical
  let A (u : C) := s.filter (fun j ↦ c j = u)
  let rank (u : C) (j : α) : ℕ := if h : j ∈ A u then ((A u).equivFin ⟨j,h⟩).val else 0
  have hlt {u j} (hj : j ∈ A u) : rank u j < (A u).card := by
    simpa only [rank, dif_pos hj] using ((A u).equivFin ⟨j,hj⟩).isLt
  have hinj {u i j} (hi : i ∈ A u) (hj : j ∈ A u) (eq : rank u i = rank u j) : i = j := by
    simp only [rank, dif_pos hi, dif_pos hj] at eq
    exact congrArg Subtype.val ((A u).equivFin.injective (Fin.ext eq))
  let k (j : α) := (c j, rank (c j) j / cap)
  refine ⟨k, fun _ ↦ rfl, ?_, ?_⟩
  · let B (u : C) := (range ((A u).card / cap + 1)).image (fun z ↦ (u,z))
    have hsub : s.image k ⊆ univ.biUnion B := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
      have hrs := hlt (show j ∈ A (c j) from mem_filter.mpr ⟨hj, rfl⟩)
      exact mem_biUnion.mpr ⟨c j, mem_univ _, mem_image.mpr ⟨_, mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right hrs.le)), rfl⟩⟩
    have hsum : (∑ u, (A u).card / cap) ≤ m := by
      apply Nat.le_of_mul_le_mul_right _ hc
      calc
        (∑ u, (A u).card / cap) * cap = ∑ u, ((A u).card / cap * cap) := sum_mul ..
        _ ≤ ∑ u, (A u).card := sum_le_sum fun u _ ↦ Nat.div_mul_le_self _ _
        _ = s.card := (card_eq_sum_card_fiberwise (f := c) (s := s) (t := univ) fun _ _ ↦ mem_univ _).symm
        _ ≤ _ := hm
    calc
      (s.image k).card ≤ (univ.biUnion B).card := card_le_card hsub
      _ ≤ ∑ u, (B u).card := card_biUnion_le
      _ ≤ ∑ u, ((A u).card / cap + 1) := sum_le_sum fun u _ ↦ by
        simpa only [card_range] using (card_image_le (f := fun z ↦ (u,z)) (s := range ((A u).card / cap + 1)))
      _ = (∑ u, (A u).card / cap) + Fintype.card C := by simp [sum_add_distrib]
      _ ≤ _ := by omega
  · rintro ⟨u,t⟩
    have splitKey {j : α} (hj : k j = (u,t)) : c j = u ∧ rank u j / cap = t := by
      obtain ⟨hu, ht⟩ := Prod.mk.inj hj
      exact ⟨hu, hu ▸ ht⟩
    rw [← card_range cap]
    apply card_le_card_of_injOn (fun j ↦ rank u j % cap)
    · exact fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ hc)
    · intro i hi j hj eq
      obtain ⟨hiS, hiK⟩ := mem_filter.mp hi
      obtain ⟨hjS, hjK⟩ := mem_filter.mp hj
      obtain ⟨hiu, hit⟩ := splitKey hiK
      obtain ⟨hju, hjt⟩ := splitKey hjK
      change rank u i % cap = rank u j % cap at eq
      apply hinj (u := u) (mem_filter.mpr ⟨hiS, hiu⟩) (mem_filter.mpr ⟨hjS, hju⟩)
      calc
        rank u i = cap * (rank u i / cap) + rank u i % cap := (Nat.div_add_mod ..).symm
        _ = cap * (rank u j / cap) + rank u j % cap := by rw [hit, hjt, eq]
        _ = rank u j := Nat.div_add_mod ..

end EG.Low
