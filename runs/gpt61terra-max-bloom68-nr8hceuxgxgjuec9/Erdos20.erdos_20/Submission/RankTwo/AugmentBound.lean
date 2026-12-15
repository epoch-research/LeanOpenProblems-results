import Submission.RankTwo.MaxMatching

/-!
# An improved finite graph bound via a maximum matching

The proof uses the length-three augmenting-path obstruction.  Each matching
edge is incident to at most `max 2 (d-1)` edges leaving the matching's
vertex set.  A degree double count then bounds the total number of edges.
This is a self-contained, non-sharp graph bound, not Chvátal–Hanson.
-/

namespace Erdos20RankTwoAll

open Finset Set Erdos20FiniteLemma

/-- At each edge of a maximum matching, the number of external edges
    meeting it is at most `max 2 (d-1)`. -/
theorem maximum_packing_external_group_le {α : Type} [DecidableEq α]
    (F P : Finset (Finset α)) (d : ℕ)
    (hF : ∀ A ∈ F, A.card = 2)
    (hdegree : ∀ x : α, (F.filter (fun A => x ∈ A)).card ≤ d)
    (hPF : P ⊆ F) (hPdisj : DisjointPacking P)
    (hmax : ∀ Q ⊆ F, DisjointPacking Q → Q.card ≤ P.card)
    {E : Finset α} (hEP : E ∈ P) :
    (F.filter (fun A => (A \ P.biUnion id).Nonempty ∧ (A ∩ E).Nonempty)).card ≤
      max 2 (d - 1) := by
  classical
  let C := P.biUnion id
  change (F.filter (fun A => (A \ C).Nonempty ∧ (A ∩ E).Nonempty)).card ≤
    max 2 (d - 1)
  let X := F.filter (fun A => (A \ C).Nonempty)
  let star : α → Finset (Finset α) := fun x => X.filter (fun A => x ∈ A)
  obtain ⟨a, b, hab, hEeq⟩ := Finset.card_eq_two.mp (hF E (hPF hEP))
  have haE : a ∈ E := by rw [hEeq]; simp
  have hbE : b ∈ E := by rw [hEeq]; simp
  have hC {x : α} (hxE : x ∈ E) : x ∈ C := Finset.mem_biUnion.mpr ⟨E, hEP, hxE⟩
  have hEout : E ∉ X := by
    intro h
    have hout : (E \ C).Nonempty := (Finset.mem_filter.mp h).2
    obtain ⟨z, hz⟩ := hout
    exact (Finset.mem_sdiff.mp hz).2 (hC (Finset.mem_sdiff.mp hz).1)
  have hstar_bound {x : α} (hxE : x ∈ E) : (star x).card ≤ d - 1 := by
    have hEnot : E ∉ star x := fun h => hEout (Finset.mem_filter.mp h).1
    have hsub : insert E (star x) ⊆ F.filter (fun A => x ∈ A) := by
      intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact Finset.mem_filter.mpr ⟨hPF hEP, hxE⟩
      · have hAX : A ∈ X := (Finset.mem_filter.mp hA).1
        have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAX).1, hxA⟩
    have hc := (Finset.card_le_card hsub).trans (hdegree x)
    rw [Finset.card_insert_of_notMem hEnot] at hc
    omega
  have hstar_unique {x y : α} (hxE : x ∈ E) (hyE : y ∈ E) (hxy : x ≠ y)
      (hyne : (star y).Nonempty) : (star x).card ≤ 1 := by
    obtain ⟨B, hB⟩ := hyne
    have hBX : B ∈ X := (Finset.mem_filter.mp hB).1
    have hyB : y ∈ B := (Finset.mem_filter.mp hB).2
    have hBF : B ∈ F := (Finset.mem_filter.mp hBX).1
    have hBout : (B \ C).Nonempty := (Finset.mem_filter.mp hBX).2
    obtain ⟨v, hv, hBv⟩ := external_edge_eq_pair (hF B hBF) hyB (hC hyE) hBout
    have hBvF : ({y, v} : Finset α) ∈ F := by rw [← hBv]; exact hBF
    have hforced : ∀ A ∈ star x, A = {x, v} := by
      intro A hA
      have hAX : A ∈ X := (Finset.mem_filter.mp hA).1
      have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
      have hAF : A ∈ F := (Finset.mem_filter.mp hAX).1
      have hAout : (A \ C).Nonempty := (Finset.mem_filter.mp hAX).2
      obtain ⟨u, hu, hAu⟩ := external_edge_eq_pair (hF A hAF) hxA (hC hxE) hAout
      have hAuF : ({x, u} : Finset α) ∈ F := by rw [← hAu]; exact hAF
      have heq : u = v := maximum_packing_no_augment3 F P hPF hPdisj hmax
        hEP hxE hyE hxy hu hv hAuF hBvF
      simpa [heq] using hAu
    apply Finset.card_le_one.mpr
    intro A hA B' hB'
    exact (hforced A hA).trans (hforced B' hB').symm
  have hcover :
      F.filter (fun A => (A \ C).Nonempty ∧ (A ∩ E).Nonempty) ⊆ star a ∪ star b := by
    intro A hA
    obtain ⟨hAF, hAout, hAmeet⟩ := Finset.mem_filter.mp hA
    obtain ⟨z, hz⟩ := hAmeet
    have hzA : z ∈ A := (Finset.mem_inter.mp hz).1
    have hzE : z ∈ E := (Finset.mem_inter.mp hz).2
    rw [hEeq] at hzE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzE
    have hAX : A ∈ X := Finset.mem_filter.mpr ⟨hAF, hAout⟩
    rcases hzE with rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hAX, hzA⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hAX, hzA⟩))
  have hsum :
      (F.filter (fun A => (A \ C).Nonempty ∧ (A ∩ E).Nonempty)).card ≤
        (star a).card + (star b).card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hmaxTwo : 2 ≤ max 2 (d - 1) := le_max_left _ _
  have hmaxDeg : d - 1 ≤ max 2 (d - 1) := le_max_right _ _
  by_cases ha : (star a).Nonempty
  · by_cases hb : (star b).Nonempty
    · have h1 := hstar_unique haE hbE hab hb
      have h2 := hstar_unique hbE haE hab.symm ha
      omega
    · have hz : (star b).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hb)
      have h1 := hstar_bound haE
      omega
  · have hz : (star a).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ha)
    have h2 := hstar_bound hbE
    omega


open scoped BigOperators

/-- Double-count incidences between a vertex set and the finite edge family. -/
theorem degree_sum_eq_intersection_sum {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (C : Finset α) :
    (∑ x ∈ C, (F.filter (fun A => x ∈ A)).card) =
      ∑ A ∈ F, (A ∩ C).card := by
  classical
  calc
    (∑ x ∈ C, (F.filter (fun A => x ∈ A)).card) =
        ∑ x ∈ C, ∑ A ∈ F, if x ∈ A then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      exact Finset.card_filter (fun A => x ∈ A) F
    _ = ∑ A ∈ F, ∑ x ∈ C, if x ∈ A then 1 else 0 := Finset.sum_comm
    _ = ∑ A ∈ F, (A ∩ C).card := by
      apply Finset.sum_congr rfl
      intro A hA
      have hc := Finset.card_filter (fun x => x ∈ A) C
      rw [Finset.filter_mem_eq_inter, Finset.inter_comm] at hc
      exact hc.symm

/-- Graph bound for arbitrary maximum degree `d` and matching bound `ν`.
    Unlike the easier maximal-matching bound, this uses an augmentation
    obstruction and improves the leading coefficient from two to 3/2. -/
theorem graph_card_le_maximum_matching {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (d ν : ℕ)
    (hF : ∀ A ∈ F, A.card = 2)
    (hdegree : ∀ x : α, (F.filter (fun A => x ∈ A)).card ≤ d)
    (hmatching : ∀ P ⊆ F, DisjointPacking P → P.card ≤ ν) :
    2 * F.card ≤ ν * (2 * d + max 2 (d - 1)) := by
  classical
  obtain ⟨P, hPF, hPdisj, hmax⟩ := exists_maximum_packing F
  have hPcard : P.card ≤ ν := hmatching P hPF hPdisj
  have hcover := maximum_packing_cover F P hPF hPdisj hmax
  let C := P.biUnion id
  let X := F.filter (fun A => (A \ C).Nonempty)
  let groups : Finset α → Finset (Finset α) :=
    fun E => F.filter (fun A => (A \ C).Nonempty ∧ (A ∩ E).Nonempty)
  have hXcover : X ⊆ P.biUnion groups := by
    intro A hA
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    have hAout : (A \ C).Nonempty := (Finset.mem_filter.mp hA).2
    have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hF A hAF]; decide)
    obtain ⟨x, hxA, hxC⟩ := hcover A hAF hAne
    obtain ⟨E, hEP, hxE⟩ := Finset.mem_biUnion.mp hxC
    exact Finset.mem_biUnion.mpr ⟨E, hEP,
      Finset.mem_filter.mpr ⟨hAF, hAout, ⟨x, Finset.mem_inter.mpr ⟨hxA, hxE⟩⟩⟩⟩
  have hgroups : ∀ E ∈ P, (groups E).card ≤ max 2 (d - 1) := by
    intro E hE
    exact maximum_packing_external_group_le F P d hF hdegree hPF hPdisj hmax hE
  have hXcard : X.card ≤ P.card * max 2 (d - 1) := by
    calc
      X.card ≤ (P.biUnion groups).card := Finset.card_le_card hXcover
      _ ≤ P.card * max 2 (d - 1) := Finset.card_biUnion_le_card_mul P groups _ hgroups
  have hCcard : C.card ≤ P.card * 2 := by
    apply Finset.card_biUnion_le_card_mul P id 2
    intro A hAP
    exact (hF A (hPF hAP)).le
  have hdeg_le : (∑ x ∈ C, (F.filter (fun A => x ∈ A)).card) ≤ (P.card * 2) * d := by
    calc
      (∑ x ∈ C, (F.filter (fun A => x ∈ A)).card) ≤ ∑ _x ∈ C, d :=
        Finset.sum_le_sum (fun x _ => hdegree x)
      _ = C.card * d := by simp
      _ ≤ (P.card * 2) * d := Nat.mul_le_mul_right _ hCcard
  have houtside_sum : (∑ A ∈ F, (A \ C).card) = X.card := by
    change (∑ A ∈ F, (A \ C).card) = (F.filter (fun A => (A \ C).Nonempty)).card
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro A hAF
    have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hF A hAF]; decide)
    obtain ⟨x, hxA, hxC⟩ := hcover A hAF hAne
    have hpos : 0 < (A ∩ C).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxA, hxC⟩⟩
    have hdecomp := Finset.card_inter_add_card_sdiff A C
    have hrank := hF A hAF
    by_cases hout : (A \ C).Nonempty
    · have hp : 0 < (A \ C).card := Finset.card_pos.mpr hout
      simp only [hout, ↓reduceIte]
      omega
    · have hempty : A \ C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hout
      simp [hempty]
  have htotal : 2 * F.card =
      (∑ x ∈ C, (F.filter (fun A => x ∈ A)).card) + X.card := by
    calc
      2 * F.card = ∑ _A ∈ F, 2 := by simp; omega
      _ = ∑ A ∈ F, ((A ∩ C).card + (A \ C).card) := by
        apply Finset.sum_congr rfl
        intro A hA
        rw [Finset.card_inter_add_card_sdiff, hF A hA]
      _ = (∑ A ∈ F, (A ∩ C).card) + ∑ A ∈ F, (A \ C).card :=
        Finset.sum_add_distrib
      _ = (∑ x ∈ C, (F.filter (fun A => x ∈ A)).card) + X.card := by
        rw [degree_sum_eq_intersection_sum, houtside_sum]
  calc
    2 * F.card = (∑ x ∈ C, (F.filter (fun A => x ∈ A)).card) + X.card := htotal
    _ ≤ (P.card * 2) * d + P.card * max 2 (d - 1) := Nat.add_le_add hdeg_le hXcard
    _ = P.card * (2 * d + max 2 (d - 1)) := by ring
    _ ≤ ν * (2 * d + max 2 (d - 1)) := Nat.mul_le_mul_right _ hPcard

end Erdos20RankTwoAll
