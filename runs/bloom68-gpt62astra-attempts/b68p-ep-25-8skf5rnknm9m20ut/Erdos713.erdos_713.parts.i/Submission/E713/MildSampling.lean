import Submission.E713.Basic

/-! # Incidence counts and sampling at a smaller order

`incident_le_suborder` bounds the *actual loss of edges* on deleting a set, including
edges internal to it only once. It works for any forbidden graph, without an
assumption that its extremal number is monotone. -/

namespace E713.MildProof
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*}

/-- Deterministic version of sampling a `j`-set: take the `j` largest weights. -/
theorem sample_weights (s : Finset V) (w : V → ℕ) {j : ℕ} (hj : j ≤ s.card) :
    ∃ t ⊆ s, t.card = j ∧ j * ∑ v ∈ s, w v ≤ s.card * ∑ v ∈ t, w v := by
  have top (j : ℕ) : ∀ s : Finset V, j ≤ s.card → ∃ t ⊆ s, t.card = j ∧
      ∀ x ∈ s \ t, ∀ y ∈ t, w x ≤ w y := by
    induction j with
    | zero => exact fun s _ ↦ ⟨∅, empty_subset _, rfl, by simp⟩
    | succ j ih =>
      intro s hs
      obtain ⟨a, ha, hmax⟩ := exists_max_image s w (card_pos.mp (by omega))
      obtain ⟨t, ht, hc, htop⟩ := ih (s.erase a) (by rw [card_erase_of_mem ha]; omega)
      have hat : a ∉ t := fun h ↦ (notMem_erase _ _) (ht h)
      refine ⟨insert a t, insert_subset ha (ht.trans (erase_subset _ _)), by simp [hat,hc], ?_⟩
      intro x hx y hy
      obtain ⟨hxs, hxt⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp hy with rfl | hy
      · exact hmax x hxs
      · exact htop x (mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h ↦ hxt (mem_insert.mpr (.inl h)),hxs⟩,
            fun h ↦ hxt (mem_insert_of_mem h)⟩) y hy
  obtain ⟨t,ht,rfl,hm⟩ := top j s hj
  refine ⟨t,ht,rfl,?_⟩
  have pairBound := sum_le_sum (s := s \ t) fun x hx ↦ sum_le_sum (s := t) (hm x hx)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum] at pairBound
  rw [← sum_sdiff (f := w) ht, Nat.mul_add]
  have hc : (s \ t).card + t.card = s.card := by rw [card_sdiff_of_subset ht]; exact Nat.sub_add_cancel (card_le_card ht)
  calc
    _ ≤ (s \ t).card * ∑ y ∈ t, w y + t.card * ∑ y ∈ t, w y := by omega
    _ = _ := by rw [← add_mul, hc]

/-- Oriented incidences from `s` into `t`; overlap is allowed. -/
def box (G : SimpleGraph V) (s t : Finset V) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ t, if G.Adj x y then 1 else 0

lemma box_comm (G : SimpleGraph V) (s t : Finset V) : box G s t = box G t s := by
  unfold box; rw [sum_comm]; simp_rw [G.adj_comm]

lemma box_union_left (G : SimpleGraph V) {s t : Finset V} (h : Disjoint s t) (u : Finset V) :
    box G (s ∪ t) u = box G s u + box G t u := Finset.sum_union h

lemma box_union_right (G : SimpleGraph V) (s : Finset V) {t u : Finset V} (h : Disjoint t u) :
    box G s (t ∪ u) = box G s t + box G s u := by
  rw [box_comm, box_union_left G h, box_comm G t, box_comm G u]

lemma box_square_union (G : SimpleGraph V) {s t : Finset V} (h : Disjoint s t) :
    box G (s ∪ t) (s ∪ t) = box G s s + 2 * box G s t + box G t t := by
  rw [box_union_left G h, box_union_right G _ h, box_union_right G _ h, box_comm G t s]; omega

lemma box_univ [Fintype V] (G : SimpleGraph V) :
    box G univ univ = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]; apply sum_congr rfl
  intro x _; rw [← card_filter, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]

lemma box_square (G : SimpleGraph V) (s : Finset V) :
    box G s s = 2 * (G.induce (s : Set V)).edgeFinset.card := by
  have he := box_univ (G.induce (s : Set V))
  convert he using 1
  · unfold box
    simp only [induce_adj]
    calc
      _ = ∑ x : (↑s : Set V), ∑ y ∈ s, if G.Adj x.val y then 1 else 0 :=
        sum_subtype s (fun _ ↦ Iff.rfl) _
      _ = _ := sum_congr rfl fun x _ ↦ sum_subtype s (fun _ ↦ Iff.rfl) _
  · congr!

lemma box_square_le_extremal {G : SimpleGraph V} {F : SimpleGraph W} (hf : F.Free G) (s : Finset V) :
    box G s s ≤ 2 * extremalNumber s.card F := by
  rw [box_square]; apply Nat.mul_le_mul_left
  have h : F.Free (G.induce (s : Set V)) := fun he ↦ hf (he.trans (Embedding.induce _).isContained)
  simpa using card_edgeFinset_le_extremalNumber h

/-- The actual (unoriented) edges with at least one endpoint in `s`. -/
def incidentEdges [Fintype V] (G : SimpleGraph V) (s : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ¬ Disjoint e.toFinset s

lemma card_incidentEdges [Fintype V] (G : SimpleGraph V) (s : Finset V) :
    (incidentEdges G s).card = G.edgeFinset.card - (G.induce (↑sᶜ : Set V)).edgeFinset.card := by
  have keep := card_filter_edgeFinset_toFinset_subset (G := G) sᶜ
  simp_rw [subset_compl_iff_disjoint_right] at keep
  have part := card_filter_add_card_filter_not (s := G.edgeFinset) (fun e ↦ Disjoint e.toFinset s)
  unfold incidentEdges; omega

lemma twice_incident_loss [Fintype V] (G : SimpleGraph V) (s : Finset V) :
    2 * (G.edgeFinset.card - (G.induce (↑sᶜ : Set V)).edgeFinset.card) =
      box G s s + 2 * box G s sᶜ := by
  have hall := box_square_union G (s := s) (t := sᶜ) disjoint_compl_right
  rw [show s ∪ sᶜ = univ by ext; simp, box_univ, box_square G sᶜ] at hall
  omega

/-- Comparison with the degree sum, which double-counts the internal edges. -/
lemma incident_degree_sum [Fintype V] (G : SimpleGraph V) (s : Finset V) :
    (incidentEdges G s).card ≤ ∑ v ∈ s, G.degree v ∧
    ∑ v ∈ s, G.degree v ≤ 2*(incidentEdges G s).card := by
  have hsum := box_union_right G s (t := s) (u := sᶜ) disjoint_compl_right
  rw [show s ∪ sᶜ = univ by ext; simp] at hsum
  have heq : box G s univ = ∑ v ∈ s, G.degree v := by
    apply sum_congr rfl; intro x _
    rw [← card_filter, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  rw [heq] at hsum
  rw [card_incidentEdges]; have := twice_incident_loss G s; omega

/-- Sample `j = |s|` vertices of the complement. The number of edges incident to `s`
 times `j` is at most `n ex(2j,F)`. Also valid at `j = 0`. -/
theorem incident_le_suborder [Fintype V] {G : SimpleGraph V} {F : SimpleGraph W}
    (hf : F.Free G) (s : Finset V) (hs : 2*s.card ≤ Fintype.card V) :
    s.card * (G.edgeFinset.card - (G.induce (↑sᶜ : Set V)).edgeFinset.card) ≤
      Fintype.card V * extremalNumber (2*s.card) F := by
  obtain ⟨t,ht,hc,hw⟩ := sample_weights sᶜ (fun x ↦ ∑ y ∈ s, if G.Adj x y then 1 else 0)
    (j := s.card) (by rw [card_compl]; omega)
  change s.card * box G sᶜ s ≤ sᶜ.card * box G t s at hw
  rw [box_comm G sᶜ, box_comm G t] at hw
  have hd : Disjoint s t := disjoint_left.mpr fun x hx hx' ↦ (mem_compl.mp (ht hx')) hx
  have hu := box_square_le_extremal hf (s ∪ t)
  rw [box_square_union G hd, card_union_of_disjoint hd,hc,← two_mul] at hu
  have h1 : s.card * box G s s ≤ Fintype.card V * box G s s := Nat.mul_le_mul_right _ (card_le_univ s)
  have h2 : s.card * box G s s + 2*(s.card * box G s sᶜ) ≤
      Fintype.card V * (box G s s + 2*box G s t) := by
    have hh : s.card * box G s sᶜ ≤ Fintype.card V * box G s t := hw.trans (Nat.mul_le_mul_right _ (card_le_univ sᶜ))
    rw [Nat.mul_add]; nlinarith only [h1,hh]
  have h3 := Nat.mul_le_mul_left (Fintype.card V) (show box G s s + 2*box G s t ≤ 2 * extremalNumber (2*s.card) F by omega)
  have := h2.trans h3
  have heq : s.card * (2 * (G.edgeFinset.card - (G.induce (↑sᶜ : Set V)).edgeFinset.card)) =
      s.card * box G s s + 2 * (s.card * box G s sᶜ) := by rw [twice_incident_loss]; ring
  rw [← heq] at this
  nlinarith only [this]

/-- Suborder bound directly on the finset of edges to be removed. -/
theorem incidentEdges_le_suborder [Fintype V] {G : SimpleGraph V} {F : SimpleGraph W}
    (hf : F.Free G) (s : Finset V) (hs : 2*s.card ≤ Fintype.card V) :
    s.card * (incidentEdges G s).card ≤ Fintype.card V * extremalNumber (2*s.card) F := by
  rw [card_incidentEdges]; exact incident_le_suborder hf s hs

/-- A half-edge cut of any induced vertex set, using no randomness. -/
theorem exists_cut (G : SimpleGraph V) (u : Finset V) :
    ∃ s t : Finset V, Disjoint s t ∧ s ∪ t = u ∧ box G u u ≤ 4 * box G s t := by
  induction u using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp,by simp,by simp [box]⟩
  | @insert a u ha ih =>
    obtain ⟨s,t,hd,rfl,h⟩ := ih
    have has : a ∉ s := fun h ↦ ha (mem_union_left _ h)
    have hat : a ∉ t := fun h ↦ ha (mem_union_right _ h)
    have hins (v : Finset V) : insert a v = {a} ∪ v := by simp
    have he := box_square_union G (disjoint_singleton_left.mpr ha)
    rw [box_union_right G _ hd, show box G {a} {a} = 0 by simp [box], zero_add] at he
    rw [hins]
    by_cases hs : box G {a} s ≤ box G {a} t
    · refine ⟨{a} ∪ s,t,disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr hat,hd⟩,
          union_assoc ..,?_⟩
      rw [he, box_union_left G (disjoint_singleton_left.mpr has)]; omega
    · refine ⟨s,{a} ∪ t,disjoint_union_right.mpr ⟨(disjoint_singleton_left.mpr has).symm,hd⟩,
          by rw [← union_assoc, union_comm s, union_assoc],?_⟩
      rw [he, box_union_right G _ (disjoint_singleton_left.mpr hat), box_comm G s {a}]; omega

end
end E713.MildProof
