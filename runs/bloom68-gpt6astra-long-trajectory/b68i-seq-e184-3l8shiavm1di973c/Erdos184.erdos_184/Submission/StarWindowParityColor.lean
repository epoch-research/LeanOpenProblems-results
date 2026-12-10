import Submission.ParityForest
import Mathlib.Tactic

/-!
# Whole-atom parity repair of an endpoint-host multigraph

Atoms have two endpoint hosts, possibly equal and possibly parallel. Loops
contribute TWO incidences. The omitted objects are actual atom identifiers,
not half atoms or virtual edges. A parity forest is applied only after
canceling redundant loops and parallel pairs. The retained quotient is not
assumed connected.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowParityColor
variable {I H : Type*} [DecidableEq I] [Fintype H] [DecidableEq H]
variable (left right : I → H)

def atomEdge (i : I) : Sym2 H := s(left i, right i)
def incidence (i : I) (v : H) : ℕ := (if left i = v then 1 else 0) + (if right i = v then 1 else 0)
def degree (D : Finset I) (v : H) : ℕ := ∑ i ∈ D, incidence left right i v

def SameParity (D E : Finset I) : Prop := ∀ v, degree left right D v % 2 = degree left right E v % 2

lemma degree_erase {D : Finset I} {i : I} (hi : i ∈ D) (v : H) :
    degree left right (D.erase i) v + incidence left right i v = degree left right D v := by
  exact Finset.sum_erase_add _ _ hi

lemma degree_sdiff {D E : Finset I} (h : E ⊆ D) (v : H) :
    degree left right (D \ E) v + degree left right E v = degree left right D v := by
  exact Finset.sum_sdiff h

lemma incidence_eq_of_edge_eq {i j : I} (h : atomEdge left right i = atomEdge left right j) (v : H) :
    incidence left right i v = incidence left right j v := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [incidence, h1, h2]
  · simp only [incidence, h1, h2, Nat.add_comm]

lemma loop_even {i : I} (h : left i = right i) (v : H) : incidence left right i v % 2 = 0 := by
  simp only [incidence, h]
  split_ifs <;> norm_num

/-- Remove loops and pairs of parallel atoms without changing parity. This
is a finite minimization, not a multigraph simplicity assumption. -/
theorem exists_simple_parity_subset (D : Finset I) : ∃ E : Finset I,
    E ⊆ D ∧ SameParity left right E D ∧
    (∀ i ∈ E, left i ≠ right i) ∧ Set.InjOn (atomEdge left right) E := by
  let S := D.powerset.filter fun E => SameParity left right E D
  have hD : D ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl D), fun _ => rfl⟩
  obtain ⟨E, hE, hmin⟩ := S.exists_min_image Finset.card ⟨D, hD⟩
  have hsub : E ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
  have hp : SameParity left right E D := (Finset.mem_filter.mp hE).2
  have hl : ∀ i ∈ E, left i ≠ right i := by
    intro i hi hloop
    have hpar : SameParity left right (E.erase i) D := by
      intro v
      have hsum := degree_erase left right hi v
      have heven := loop_even left right hloop v
      have hmod := hp v
      omega
    have hm := hmin (E.erase i) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i E).trans hsub), hpar⟩)
    have hc := Finset.card_erase_lt_of_mem hi
    omega
  refine ⟨E, hsub, hp, hl, ?_⟩
  intro i hi j hj he
  by_contra hij
  have hj' : j ∈ E.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
  have hpar : SameParity left right ((E.erase i).erase j) D := by
    intro v
    have h1 := degree_erase left right hi v
    have h2 := degree_erase left right hj' v
    have hsame := incidence_eq_of_edge_eq left right he v
    have hmod := hp v
    omega
  have hm := hmin ((E.erase i).erase j) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hsub)), hpar⟩)
  have hc1 := Finset.card_erase_lt_of_mem hi
  have hc2 := Finset.card_erase_lt_of_mem hj'
  omega

/-- Forget multiplicities only for a proved loopless simple atom table. -/
def supportGraph (D : Finset I) : SimpleGraph H where
  Adj v w := v ≠ w ∧ ∃ i ∈ D, atomEdge left right i = s(v, w)
  symm := ⟨by
    intro v w h
    refine ⟨h.1.symm, ?_⟩
    obtain ⟨i, hi, he⟩ := h.2
    exact ⟨i, hi, he.trans Sym2.eq_swap⟩⟩
  loopless := ⟨by intro v h; exact h.1 rfl⟩

lemma support_edges {D : Finset I} (hl : ∀ i ∈ D, left i ≠ right i) :
    (supportGraph left right D).edgeFinset = D.image (atomEdge left right) := by
  ext e
  induction e using Sym2.ind with | _ v w =>
    rw [mem_edgeFinset]
    change (v ≠ w ∧ ∃ i ∈ D, atomEdge left right i = s(v, w)) ↔ _
    rw [Finset.mem_image]
    constructor
    · exact fun h => h.2
    · rintro ⟨i, hi, he⟩
      refine ⟨?_, i, hi, he⟩
      intro hvw
      subst w
      rcases Sym2.eq_iff.mp he with ⟨he1, he2⟩ | ⟨he1, he2⟩ <;> exact hl i hi (he1.trans he2.symm)

lemma degree_eq_graph {D : Finset I} (hl : ∀ i ∈ D, left i ≠ right i)
    (hinj : Set.InjOn (atomEdge left right) D) (v : H) :
    degree left right D v = (supportGraph left right D).degree v := by
  have hf : (supportGraph left right D).incidenceFinset v =
      (D.filter fun i => v ∈ atomEdge left right i).image (atomEdge left right) := by
    rw [SimpleGraph.incidenceFinset_eq_filter, support_edges left right hl, Finset.filter_image]
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, hf, Finset.card_image_iff.mpr]
  · rw [degree, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [atomEdge, Sym2.mem_iff, incidence]
    by_cases h1 : left i = v <;> by_cases h2 : right i = v
    · exact (hl i hi (h1.trans h2.symm)).elim
    · rw [if_pos h1, if_neg h2, if_pos (Or.inl h1.symm)]
    · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2.symm)]
    · rw [if_neg h1, if_neg h2, if_neg (not_or.mpr ⟨Ne.symm h1, Ne.symm h2⟩)]
  · exact hinj.mono (Finset.filter_subset _ _)

/-- Restricting the atom table to actual edges of a subgraph commutes with
supportGraph. No new atom or new edge is chosen. -/
lemma support_restrict {D : Finset I} (_hl : ∀ i ∈ D, left i ≠ right i)
    (F : SimpleGraph H) (hF : F ≤ supportGraph left right D) :
    supportGraph left right (D.filter fun i => atomEdge left right i ∈ F.edgeSet) = F := by
  ext v w
  constructor
  · rintro ⟨_, i, hi, he⟩
    exact F.mem_edgeSet.mp (he ▸ (Finset.mem_filter.mp hi).2)
  · intro hvw
    obtain ⟨_, i, hi, he⟩ := hF hvw
    exact ⟨hvw.ne, i, Finset.mem_filter.mpr ⟨hi, he.symm ▸ F.mem_edgeSet.mpr hvw⟩, he⟩

/-- At most r-1 WHOLE atoms are omitted. All retained host degrees are even,
including loop contributions, and the chosen omission support is a forest. -/
theorem exists_parity_omission (D : Finset I) : ∃ O : Finset I,
    O ⊆ D ∧ O.card ≤ Fintype.card H - 1 ∧
    (∀ v, Even (degree left right (D \ O) v)) ∧
    (∀ i ∈ O, left i ≠ right i) ∧ Set.InjOn (atomEdge left right) O ∧
    (supportGraph left right O).IsAcyclic := by
  obtain ⟨E, hED, hp, hl, hinj⟩ := exists_simple_parity_subset left right D
  obtain ⟨F, hF, hacyc, hcard, hpar, _⟩ := exists_parityForest_mod_two (supportGraph left right E)
  let O := E.filter fun i => atomEdge left right i ∈ F.edgeSet
  have hOE : O ⊆ E := Finset.filter_subset _ _
  have hlO : ∀ i ∈ O, left i ≠ right i := fun i hi => hl i (hOE hi)
  have hiO : Set.InjOn (atomEdge left right) O := hinj.mono hOE
  have hgraph : supportGraph left right O = F := support_restrict left right hl F hF
  have hcount : O.card = F.edgeFinset.card := by
    rw [← hgraph, support_edges left right hlO, Finset.card_image_iff.mpr hiO]
  have hpO : SameParity left right O D := by
    intro v
    rw [degree_eq_graph left right hlO hiO, hgraph, hpar v,
      ← degree_eq_graph left right hl hinj]
    exact hp v
  refine ⟨O, hOE.trans hED, hcount ▸ hcard, ?_, hlO, hiO, hgraph ▸ hacyc⟩
  intro v
  have hs := degree_sdiff left right (hOE.trans hED) v
  have hm := hpO v
  rw [Nat.even_iff]
  omega

/-- Selected-incidence debt of a parity join: tau is charged for whole atoms. -/
theorem exists_parity_omission_debt (D : Finset I) (tau : I → ℕ)
    (htau : ∀ i ∈ D, tau i ≤ 2) : ∃ O : Finset I,
    O ⊆ D ∧ O.card ≤ Fintype.card H - 1 ∧
    (∀ v, Even (degree left right (D \ O) v)) ∧
    (∑ i ∈ O, tau i) ≤ 2 * (Fintype.card H - 1) := by
  obtain ⟨O, hOD, hc, he, _⟩ := exists_parity_omission left right D
  refine ⟨O, hOD, hc, he, ?_⟩
  calc
    (∑ i ∈ O, tau i) ≤ ∑ _i ∈ O, 2 := Finset.sum_le_sum fun i hi => htau i (hOD hi)
    _ = 2 * O.card := by simp [Nat.mul_comm]
    _ ≤ 2 * (Fintype.card H - 1) := Nat.mul_le_mul_left 2 hc

/-- Loop-only private colors already have even endpoint-host degrees. -/
theorem private_even (D : Finset I) (h : ∀ i ∈ D, left i = right i) (v : H) :
    Even (degree left right D v) := by
  apply Finset.even_sum
  intro i hi
  rw [Nat.even_iff]
  exact loop_even left right (h i hi) v

end StarWindowParityColor
