import Submission.CoronaFrontierExtension

/-!
# Exact whole-pendant source ledger

The incident source edges are in bijection with the edges of the literal
corona of D.  The private edge at y is replaced by the one boundary edge by,
not added to it.  This proves `m_source(D) = |E(C[D])| + |A ∩ D|` for the
actual source and the actual TreeCut incident graph, not a surrogate count.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier
open SimpleGraph Finset StationaryTree TreeCut

variable {A B : Type*} [Fintype A] [Fintype B]
namespace Core
variable (C : Core A B)

/-- Literal subcorona edge count used by the density maximum. -/
def mass (D : Finset (A ⊕ B)) : ℕ :=
  (C.graph.induce (D : Set (A ⊕ B))).edgeFinset.card + Fintype.card (C.InsideA D)

/-- Only core positions of D move. All private source leaves are exterior. -/
def Moving {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (v : C.SourceVertex (N ∪ C.pendant p) (C.fullFold hN f p)) : Prop :=
  match v.val with
  | .inl _ => False
  | .inr u => u ∈ C.pendant p

/-- A core vertex of D in the actual extended source. -/
def movingCore {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (u : C.pendant p) : C.SourceVertex (N ∪ C.pendant p) (C.fullFold hN f p) :=
  C.sourceCore _ _ ⟨u.val, Finset.mem_union_right _ u.property⟩

lemma movingCore_injective {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N) :
    Function.Injective (C.movingCore hN f p) := by
  intro u v he
  exact Subtype.ext (Sum.inr_injective (congrArg Subtype.val he))

/-- This model has one leaf per A in D. Only y's leaf is mapped to an old core
position; it is used solely to enumerate actual incident edges. -/
def cutModel {N : Finset (A ⊕ B)} (p : C.Port N) :
    SimpleGraph (C.InsideA (C.pendant p) ⊕ C.pendant p) :=
  withLeaves (C.graph.induce (C.pendant p : Set (A ⊕ B)))
    (fun a => ⟨.inl a.val, a.property⟩)

def cutModelVertex {N : Finset (A ⊕ B)} (p : C.Port N) :
    C.InsideA (C.pendant p) ⊕ C.pendant p → C.TargetVertex
  | .inl a => if a.val = p.val then .inr (.inr (C.anchor p)) else .inl a.val
  | .inr u => .inr u.val

lemma cutModelVertex_mem {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) (v : C.InsideA (C.pendant p) ⊕ C.pendant p) :
    C.SourceSet (N ∪ C.pendant p) (C.fullFold hN f p) (C.cutModelVertex p v) := by
  rcases v with a | u
  · by_cases ha : a.val = p.val
    · simp only [cutModelVertex, if_pos ha]
      exact Or.inl (Finset.mem_union_left _ (C.anchor_mem p))
    · simp only [cutModelVertex, if_neg ha]
      exact ⟨Finset.mem_union_right _ a.property, (C.fullFold_private hN f p a.property).mpr ha⟩
  · exact Or.inl (Finset.mem_union_right _ u.property)

lemma cutModelVertex_injective {N : Finset (A ⊕ B)} (p : C.Port N) :
    Function.Injective (C.cutModelVertex p) := by
  rintro (a | u) (a' | v) he
  · by_cases ha : a.val = p.val <;> by_cases ha' : a'.val = p.val
    · exact congrArg Sum.inl (Subtype.ext (ha.trans ha'.symm))
    · simp [cutModelVertex, ha, ha'] at he
    · simp [cutModelVertex, ha, ha'] at he
    · exact congrArg Sum.inl (Subtype.ext (by simpa [cutModelVertex, ha, ha'] using he))
  · by_cases ha : a.val = p.val
    · have hv : Sum.inr (C.anchor p) = v.val := by simpa [cutModelVertex, ha] using he
      have hb : Sum.inr (C.anchor p) ∉ C.pendant p := cutSide_not_anchor C.tree.isAcyclic (C.anchor_adj p).symm
      exact (hb (by simpa only [hv] using v.property)).elim
    · simp [cutModelVertex, ha] at he
  · by_cases ha : a'.val = p.val
    · have hu : u.val = Sum.inr (C.anchor p) := by simpa [cutModelVertex, ha] using he
      have hb : Sum.inr (C.anchor p) ∉ C.pendant p := cutSide_not_anchor C.tree.isAcyclic (C.anchor_adj p).symm
      exact (hb (by simpa only [hu] using u.property)).elim
    · simp [cutModelVertex, ha] at he
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective he))

/-- Genuine copy into the incident graph of the full source. -/
def cutModelCopy {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N) :
    Copy (C.cutModel p) (incidentGraph (C.source _ (C.fullFold hN f p)) (C.Moving hN f p)) where
  toHom := {
    toFun := fun v => ⟨C.cutModelVertex p v, C.cutModelVertex_mem hN f p v⟩
    map_rel' := by
      rintro (a | u) (a' | v) h
      · exact h.elim
      · change v = ⟨.inl a.val, a.property⟩ at h
        subst v
        refine ⟨?_, Or.inr a.property⟩
        by_cases ha : a.val = p.val
        · change C.target.Adj (C.cutModelVertex p (.inl a)) (.inr (.inl a.val))
          simp only [cutModelVertex, if_pos ha]
          simpa only [target, withLeaves_core_adj, ha] using (C.anchor_adj p).symm
        · change C.target.Adj (C.cutModelVertex p (.inl a)) (.inr (.inl a.val))
          simp only [cutModelVertex, if_neg ha]
          rfl
      · change u = ⟨.inl a'.val, a'.property⟩ at h
        subst u
        refine ⟨?_, Or.inl a'.property⟩
        by_cases ha : a'.val = p.val
        · change C.target.Adj (.inr (.inl a'.val)) (C.cutModelVertex p (.inl a'))
          simp only [cutModelVertex, if_pos ha]
          simpa only [target, withLeaves_core_adj, ha] using C.anchor_adj p
        · change C.target.Adj (.inr (.inl a'.val)) (C.cutModelVertex p (.inl a'))
          simp only [cutModelVertex, if_neg ha]
          rfl
      · exact ⟨h, Or.inl u.property⟩ }
  injective' := by
    intro u v he
    exact C.cutModelVertex_injective p (congrArg
      (fun v : C.SourceVertex _ (C.fullFold hN f p) => v.val) he)

/-- Every actual incident edge is covered by the model, including the sole
boundary edge. This is the source ledger's surjectivity obligation. -/
lemma cutModel_covers {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (x z : C.SourceVertex _ (C.fullFold hN f p))
    (hxz : (C.source _ (C.fullFold hN f p)).Adj x z) (hx : C.Moving hN f p x) :
    ∃ u v, C.cutModelCopy hN f p u = x ∧ C.cutModelCopy hN f p v = z ∧ (C.cutModel p).Adj u v := by
  rcases x with ⟨a | u, hxS⟩
  · exact hx.elim
  · change u ∈ C.pendant p at hx
    rcases z with ⟨a | v, hzS⟩
    · change u = Sum.inl a at hxz
      subst u
      have ha : a ≠ p.val := (C.fullFold_private hN f p hx).mp hzS.2
      refine ⟨.inr ⟨.inl a, hx⟩, .inl ⟨a, hx⟩, rfl, ?_, rfl⟩
      apply Subtype.ext
      change C.cutModelVertex p (.inl ⟨a,hx⟩) = Sum.inl a
      simp only [cutModelVertex, if_neg ha]
    · by_cases hv : v ∈ C.pendant p
      · exact ⟨.inr ⟨u,hx⟩, .inr ⟨v,hv⟩, rfl, rfl, hxz⟩
      · have hbd := C.pendant_boundary p hx hv hxz
        rcases hbd with ⟨rfl, rfl⟩
        refine ⟨.inr ⟨.inl p.val,hx⟩, .inl ⟨p.val,hx⟩, rfl, ?_, rfl⟩
        apply Subtype.ext
        change C.cutModelVertex p (.inl ⟨p.val,hx⟩) = Sum.inr (Sum.inr (C.anchor p))
        simp [cutModelVertex]

lemma cutModel_edges_surjective {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N) :
    Function.Surjective (C.cutModelCopy hN f p).mapEdgeSet := by
  rintro ⟨⟨x,z⟩, h⟩
  rcases h with ⟨hxz, hx | hz⟩
  · obtain ⟨u,v,hu,hv,huv⟩ := C.cutModel_covers hN f p x z hxz hx
    refine ⟨⟨s(u,v), huv⟩, ?_⟩
    apply Subtype.ext
    change s(C.cutModelCopy hN f p u, C.cutModelCopy hN f p v) = s(x,z)
    rw [hu,hv]
  · obtain ⟨u,v,hu,hv,huv⟩ := C.cutModel_covers hN f p z x hxz.symm hz
    refine ⟨⟨s(u,v), huv⟩, ?_⟩
    apply Subtype.ext
    change s(C.cutModelCopy hN f p u, C.cutModelCopy hN f p v) = s(x,z)
    rw [hu,hv,Sym2.eq_swap]

/-- Exact incident count for the ACTUAL source and the ACTUAL moving set. -/
theorem exact_cut_mass {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N) :
    (incidentGraph (C.source _ (C.fullFold hN f p)) (C.Moving hN f p)).edgeFinset.card =
      C.mass (C.pendant p) := by
  let e := Equiv.ofBijective (C.cutModelCopy hN f p).mapEdgeSet
    ⟨(C.cutModelCopy hN f p).mapEdgeSet.injective, C.cutModel_edges_surjective hN f p⟩
  have hcard := Fintype.card_congr e
  rw [← edgeFinset_card, ← edgeFinset_card] at hcard
  rw [← hcard]
  have hc : (C.graph.induce (C.pendant p : Set (A ⊕ B))).IsTree :=
    ⟨C.pendant_connected p, C.tree.isAcyclic.induce _⟩
  have hm : (C.cutModel p).IsTree := withLeaves_isTree hc _
  have he := hm.card_edgeFinset
  have hd := hc.card_edgeFinset
  simp only [Fintype.card_sum] at he
  unfold mass
  have hdc : Fintype.card (C.pendant p : Set (A ⊕ B)) = Fintype.card (C.pendant p) :=
    Fintype.card_congr (Equiv.refl _)
  omega

/-- The moving-coordinate count is exactly |D|, not the number of new source
vertices (which also includes fixed private roots). -/
theorem exact_cut_size {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N) :
    Fintype.card (TreeCut.Moving (C.Moving hN f p)) = (C.pendant p).card := by
  let e : C.pendant p → TreeCut.Moving (C.Moving hN f p) := fun u => ⟨C.movingCore hN f p u, u.property⟩
  have hi : Function.Injective e := fun u v he => C.movingCore_injective hN f p (congrArg Subtype.val he)
  have hs : Function.Surjective e := by
    rintro ⟨⟨a | u, hv⟩, hm⟩
    · exact hm.elim
    · exact ⟨⟨u,hm⟩, rfl⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective e ⟨hi,hs⟩)).symm

/-- The old anchor is an exterior source position, so the TreeCut normalization
has a legitimate exterior root even for D={y}. -/
theorem cut_exterior_nonempty {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N) :
    ∃ v, ¬C.Moving hN f p v := by
  refine ⟨C.sourceCore _ _ ⟨.inr (C.anchor p), Finset.mem_union_left _ (C.anchor_mem p)⟩, ?_⟩
  exact cutSide_not_anchor C.tree.isAcyclic (C.anchor_adj p).symm

/-- Every full-pendant cut contains at least one incident source edge. -/
theorem cut_mass_positive {N : Finset (A ⊕ B)} (p : C.Port N) : 0 < C.mass (C.pendant p) := by
  have hp : Nonempty (C.InsideA (C.pendant p)) := ⟨⟨p.val, C.pendant_self p⟩⟩
  have hc := Fintype.card_pos_iff.mpr hp
  unfold mass
  omega

end Core
end Erdos571.CoronaFrontier
