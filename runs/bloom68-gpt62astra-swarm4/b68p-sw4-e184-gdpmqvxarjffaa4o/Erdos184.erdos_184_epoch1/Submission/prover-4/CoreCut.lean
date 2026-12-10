import Submission.CoreDefs

/-!
# Counting cuts and stability under local losses

`CutDense.induce_of_loss` lets us delete vertices and locally boundedly many
edges at each vertex (and also allows adding arbitrary edges).
-/

namespace EG184
open SimpleGraph
open scoped Classical

variable {V : Type*}

/-- Count ordered adjacencies one row at a time. -/
theorem cross_eq_sum (G : SimpleGraph V) (S T : Finset V) :
    cross G S T = ∑ v ∈ S, (T.filter (G.Adj v)).card := by
  classical
  simp only [cross, Finset.card_filter, Finset.sum_product]

/-- The ordered count across a pair of sets is symmetric. -/
theorem cross_comm (G : SimpleGraph V) (S T : Finset V) :
    cross G S T = cross G T S := by
  classical
  simp only [cross_eq_sum, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [G.adj_comm]

/-- Monotonicity in both vertex sets. -/
theorem cross_mono (G : SimpleGraph V) {S S' T T' : Finset V} (hS : S ⊆ S') (hT : T ⊆ T') :
    cross G S T ≤ cross G S' T' := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hS hT))

theorem cross_le_card_mul (G : SimpleGraph V) (S T : Finset V) :
    cross G S T ≤ S.card * T.card := by
  classical
  simpa only [cross, Finset.card_product] using Finset.card_le_card
    (Finset.filter_subset (fun z : V × V => G.Adj z.1 z.2) (S ×ˢ T))

/-- Count a disjoint union on the left additively. -/
theorem cross_union_left [DecidableEq V] (G : SimpleGraph V) {A B : Finset V}
    (h : Disjoint A B) (T : Finset V) :
    cross G (A ∪ B) T = cross G A T + cross G B T := by
  simp only [cross_eq_sum, Finset.sum_union h]

/-- Count a disjoint union on the right additively. -/
theorem cross_union_right [DecidableEq V] (G : SimpleGraph V) (S : Finset V) {A B : Finset V}
    (h : Disjoint A B) : cross G S (A ∪ B) = cross G S A + cross G S B := by
  rw [cross_comm G S (A ∪ B), cross_union_left G h, cross_comm G A S, cross_comm G B S]

/-- Counting in an induced graph is counting on the images in the ambient graph. -/
theorem cross_induce (G : SimpleGraph V) (K : Set V) (S T : Finset K) :
    cross (G.induce K) S T = cross G (S.map (Function.Embedding.subtype (· ∈ K)))
      (T.map (Function.Embedding.subtype (· ∈ K))) := by
  classical
  simp only [cross_eq_sum, Finset.sum_map, Finset.filter_map, Finset.card_map]
  rfl

variable [Fintype V] [DecidableEq V] {G H : SimpleGraph V} {t d : ℕ}

omit [Fintype V] in
/-- The row-counting formula with explicit neighbor finsets. -/
theorem cross_eq_sum_inter_neighborFinset (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (S T : Finset V) :
    cross G S T = ∑ v ∈ S, (T ∩ G.neighborFinset v).card := by
  classical
  rw [cross_eq_sum]
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  ext
  simp

/-- It suffices to check cuts from their smaller side. -/
theorem cutDense_of_small_cuts (h : ∀ S : Finset V, S.card ≤ Sᶜ.card →
    S.card * Sᶜ.card ≤ t * cross G S Sᶜ) : CutDense G t := by
  intro S
  rcases le_total S.card Sᶜ.card with hS | hS
  · exact h S hS
  · have hcc : Sᶜᶜ = S := compl_compl S
    have hc := h Sᶜ (by simpa only [hcc] using hS)
    rwa [hcc, Nat.mul_comm Sᶜ.card S.card, cross_comm _ Sᶜ S] at hc

variable [∀ v, Fintype (G.neighborSet v)] [∀ v, Fintype (H.neighborSet v)]

/-- Singleton cuts give a minimum-degree bound without rounding. -/
theorem CutDense.card_sub_one_le_mul_degree (hG : CutDense G t) (v : V) :
    Fintype.card V - 1 ≤ t * G.degree v := by
  classical
  have h := hG {v}
  rw [cross_eq_sum_inter_neighborFinset, Finset.sum_singleton, Finset.card_compl,
    Finset.card_singleton, Nat.one_mul] at h
  exact h.trans (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_right))

omit [Fintype V] in
/-- A row-by-row edge-loss estimate, also allowing deletion of a set of columns. -/
theorem cross_le_add_of_loss (S T U Z : Finset V) (hcover : T ⊆ U ∪ Z)
    (hloss : ∀ v ∈ S, (G.neighborFinset v \ H.neighborFinset v).card ≤ d) :
    cross G S T ≤ cross H S U + S.card * (d + Z.card) := by
  classical
  have row (v : V) (hv : v ∈ S) :
      (T.filter (G.Adj v)).card ≤ (U.filter (H.Adj v)).card + (d + Z.card) := by
    let lost := G.neighborFinset v \ H.neighborFinset v
    have sub : T.filter (G.Adj v) ⊆ U.filter (H.Adj v) ∪ (lost ∪ Z) := by
      intro u hu
      obtain ⟨huT, hagu⟩ := Finset.mem_filter.mp hu
      by_cases hahu : H.Adj v u
      · rcases Finset.mem_union.mp (hcover huT) with huU | huZ
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huU, hahu⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ huZ)
      · exact Finset.mem_union_right _ <| Finset.mem_union_left _ <| by simp [lost, hagu, hahu]
    calc
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left (Finset.card_union_le lost Z) _
      _ ≤ _ := Nat.add_le_add_left (Nat.add_le_add_right (hloss v hv) _) _
  rw [cross_eq_sum, cross_eq_sum]
  simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.mul_add, Nat.cast_id]
    using Finset.sum_le_sum row

/-- Work on the smaller side of a cut in the ambient graph. -/
theorem CutDense.cut_le_twice_of_loss (hG : CutDense G t) (A B blocked : Finset V)
    (hA : A.card ≤ Aᶜ.card) (hB : B ⊆ Aᶜ) (hcover : Aᶜ ⊆ B ∪ blocked)
    (hloss : ∀ v ∈ A, (G.neighborFinset v \ H.neighborFinset v).card ≤ d)
    (hsize : 4 * t * (d + blocked.card) ≤ Fintype.card V) :
    A.card * B.card ≤ 2 * t * cross H A B := by
  have hcut := (hG A).trans
    (Nat.mul_le_mul_left t (cross_le_add_of_loss A Aᶜ B blocked hcover hloss))
  have half : 2 * t * (d + blocked.card) ≤ Aᶜ.card := by
    have hn := A.card_add_card_compl
    nlinarith only [hA, hn, hsize]
  have pay := Nat.mul_le_mul_left A.card half
  have sub := Nat.mul_le_mul_left A.card (Finset.card_le_card hB)
  nlinarith only [hcut, pay, sub]

/-- Stability under simultaneous vertex and local edge deletions. Local losses only
need to be bounded at vertices that survive. Added edges are permitted. -/
theorem CutDense.induce_of_loss (hG : CutDense G t) (keep : Finset V)
    (hloss : ∀ v ∈ keep, (G.neighborFinset v \ H.neighborFinset v).card ≤ d)
    (hsize : 4 * t * (d + keepᶜ.card) ≤ Fintype.card V) :
    CutDense (H.induce (keep : Set V)) (2 * t) := by
  classical
  let K : Set V := keep
  let e := Function.Embedding.subtype (· ∈ K)
  apply cutDense_of_small_cuts
  intro (S : Finset K) hle
  let A := S.map e
  let B := Sᶜ.map e
  have hB : B ⊆ Aᶜ := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_compl.mpr fun h => Finset.mem_compl.mp hu ((Finset.mem_map' e).mp h)
  have hA : A.card ≤ Aᶜ.card :=
    (show A.card ≤ B.card by simpa only [A, B, Finset.card_map] using hle).trans
      (Finset.card_le_card hB)
  have hcover : Aᶜ ⊆ B ∪ keepᶜ := by
    intro v hv
    by_cases hb : v ∉ keep
    · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hb)
    · let u : K := ⟨v, not_not.mp hb⟩
      apply Finset.mem_union_left
      apply Finset.mem_map.mpr
      refine ⟨u, Finset.mem_compl.mpr ?_, rfl⟩
      exact fun hu => Finset.mem_compl.mp hv (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
  have hkeep : A ⊆ keep := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
    exact u.property
  have h := hG.cut_le_twice_of_loss A B keepᶜ hA hB hcover (fun v hv => hloss v (hkeep hv)) hsize
  rw [cross_induce]
  simpa only [A, B, e, Finset.card_map] using h

/-- Blocked-set formulation with the sharper budget and loss bounds only off `blocked`. -/
theorem CutDense.induce_compl_of_loss' (hG : CutDense G t) (blocked : Finset V)
    (hloss : ∀ v ∉ blocked, (G.neighborFinset v \ H.neighborFinset v).card ≤ d)
    (hsize : 4 * t * (d + blocked.card) ≤ Fintype.card V) :
    CutDense (H.induce ((blockedᶜ : Finset V) : Set V)) (2 * t) := by
  apply hG.induce_of_loss blockedᶜ (fun v hv => hloss v (Finset.mem_compl.mp hv))
  simpa only [compl_compl blocked] using hsize

/-- For edge loss alone one can keep the original vertex type. -/
theorem CutDense.of_loss (hG : CutDense G t)
    (hloss : ∀ v, (G.neighborFinset v \ H.neighborFinset v).card ≤ d)
    (hsize : 4 * t * d ≤ Fintype.card V) : CutDense H (2 * t) := by
  apply cutDense_of_small_cuts
  intro A hA
  exact hG.cut_le_twice_of_loss A Aᶜ ∅ hA (by rfl) (by simp)
    (fun v _ => hloss v) (by simpa using hsize)

/-- A convenient version with slack in the cleaning budget. -/
theorem CutDense.induce_compl_of_loss (hG : CutDense G t) (blocked : Finset V)
    (hloss : ∀ v, (G.neighborFinset v \ H.neighborFinset v).card ≤ d)
    (ht : 1 ≤ t) (hsize : 20 * t * (d + blocked.card + 1) ≤ Fintype.card V) :
    CutDense (H.induce ((blockedᶜ : Finset V) : Set V)) (2 * t) := by
  apply hG.induce_compl_of_loss' blocked (fun v _ => hloss v)
  have hpad : 4 * t * (d + blocked.card) < 20 * t * (d + blocked.card + 1) := by
    nlinarith only [ht, Nat.zero_le (t * (d + blocked.card))]
  exact hpad.le.trans hsize

end EG184
