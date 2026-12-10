import Submission.DensePartition
import Submission.PortalLink
import Submission.PortalData

/-! # Realizing the one-portal compression of a dense-core instance in the original graph -/

namespace Erdos184.DensePortal

open SimpleGraph Finset PortalPair DensePartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical (untagging) equivalence for an exterior/core partition. -/
def untag (S : Finset V) : ↥(Sᶜ) ⊕ S ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if h : v ∈ S then .inr ⟨v,h⟩ else .inl ⟨v,mem_compl.mpr h⟩
  left_inv := by rintro (x|c); exacts [dif_neg (mem_compl.mp x.2), dif_pos c.2]
  right_inv := by intro v; dsimp; split <;> rfl

@[simp] theorem untag_inl (S : Finset V) (x : ↥(Sᶜ)) : untag S (.inl x) = x := rfl
@[simp] theorem untag_inr (S : Finset V) (x : S) : untag S (.inr x) = x := rfl

variable (G : SimpleGraph V) [DecidableRel G.Adj] {C E H : Finset V}
variable (B : Single (links G C E H))

noncomputable abbrev compressed := B.compressed (ordinarySub G C E H)

/-- Every ordinary link maps to its original edge. The original endpoint of a projected
hub incidence is precisely the (low-load) core vertex of its real spoke. -/
noncomputable def realization : Portal.Realization (compressed G B) G where
  hub := hub (retained C H)
  proj v := Pairing.projection (fun _ : ↥(C \ H : Finset V) => ()) ((untag (C\H)).symm v)
  tip d := untag (C\H) (B.attach (ordinarySub G C E H) d)
  proj_tip d := by simpa only [Equiv.symm_apply_apply] using B.projection_attach (ordinarySub G C E H) d
  adj d := by
    have hh := B.attach_adj (ordinarySub G C E H) d
    generalize B.attach (ordinarySub G C E H) d = a at hh ⊢
    generalize B.attach (ordinarySub G C E H) d.symm = b at hh ⊢
    rcases a with x|u <;> rcases b with y|v
    · exact ((ordinary_adj G C E H (x:V) (y:V)).mp hh).1
    · exact ((mem_links G).mp (B.spoke_subset hh)).2
    · exact ((mem_links G).mp (B.spoke_subset hh)).2.symm
    · exact hh.elim
  rigid d e he hn := congrArg (untag (C\H)) (B.attach_nonhub (ordinarySub G C E H) hn he)

@[simp] theorem proj_eq_hub {v : V} :
    (realization G B).proj v = (realization G B).hub ↔ v ∈ C\H := by
  by_cases hv : v ∈ C\H <;> simp [realization, untag, Pairing.projection, hv, hub, -Finset.mem_sdiff]

/-- The ends asked for by the lifted cycles are exactly the canonical `C\H` tips. -/
lemma tip_core (d : B.Star (ordinarySub G C E H)) :
    (realization G B).tip d.1 = ((B.tip (ordinarySub G C E H) d : ↥(C\H : Finset V)) : V) := by
  change untag _ _ = _
  rw [B.attach_at_star]
  rfl

/-- The actual edges covered when the port visits have been lifted, apart from any internal
routing edges: the ordinary layer and the unmatched original spokes. -/
lemma linkSet_eq (hCE : C ⊆ E) : (realization G B).linkSet = (ordinary G C E H).edgeSet ∪
    ((fun e : (retained C H) × ↥(C \ H : Finset V) => s((e.1:V), (e.2:V))) '' (↑B.spoke : Set _)) := by
  change Set.range (fun d : (compressed G B).Dart => s(untag (C\H) (B.attach (ordinarySub G C E H) d),
      untag (C\H) (B.attach (ordinarySub G C E H) d.symm))) = _
  rw [B.realized_link_set (ordinarySub G C E H) (untag (C\H))]
  congr 1
  let f : retained C H ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  exact (SimpleGraph.edgeSet_map f (ordinarySub G C E H)).symm.trans
    (congrArg SimpleGraph.edgeSet (ordinary_map G hCE))

/-- Canonical undirected ambient edge of a retained/core incidence. -/
abbrev incidenceEdge (e : (retained C H) × ↥(C \ H : Finset V)) : Sym2 V := s((e.1:V),(e.2:V))

omit [DecidableRel G.Adj] in
lemma incidenceEdge_injective : Function.Injective (incidenceEdge (C := C) (H := H)) := by
  rintro ⟨x,c⟩ ⟨y,d⟩ hh
  rcases Sym2.eq_iff.mp hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  · have hn : (x:V) ∉ C\H := Finset.mem_compl.mp x.2
    exact (hn (h₁ ▸ d.2)).elim

open scoped Classical in
/-- Set of original incidence edges consumed by all the two-edge sticks. -/
def stickEdges : Set (Sym2 V) := (incidenceEdge (C:=C) (H:=H)) '' (↑(B.sticks.biUnion Stick.edges) : Set ((retained C H) × ↥(C \ H : Finset V)))

lemma link_stick_union (hCE : C ⊆ E) : (realization G B).linkSet ∪ stickEdges G B =
    (ordinary G C E H).edgeSet ∪ (incidence G C E H).edgeSet := by
  classical
  rw [linkSet_eq G B hCE, Set.union_assoc, ← links_image_eq_incidence G hCE]
  congr 1
  rw [stickEdges, ← Set.image_union, ← Finset.coe_union]
  congr 1
  ext e
  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion]
  exact B.mem_cross_iff.symm

lemma link_stick_disjoint (hCE : C ⊆ E) (hHC : H ⊆ C) :
    Disjoint (realization G B).linkSet (stickEdges G B) := by
  classical
  rw [linkSet_eq G B hCE, Set.disjoint_union_left]
  constructor
  · have subset : stickEdges G B ⊆ (incidence G C E H).edgeSet := by
      rw [← links_image_eq_incidence G hCE]
      apply Set.image_mono
      intro e he
      obtain ⟨u,hu,h⟩ := Finset.mem_biUnion.mp he
      exact B.stick_edges_subset hu h
    exact ((pairwiseDisjoint_edgeSets G hCE hHC) (i := Layer.ordinary) (j := Layer.incidence) (by decide)).mono_right subset
  · apply Set.disjoint_image_of_injective incidenceEdge_injective
    apply Set.disjoint_left.mpr
    intro e he hs
    obtain ⟨u,hu,h⟩ := Finset.mem_biUnion.mp hs
    exact B.spoke_not_stick he hu h

open scoped Classical in
/-- Ambient load bound for the portal demands produced from an arbitrary reduced decomposition. -/
lemma demand_load {I : Type*} [Fintype I] (ends : I ↪ (compressed G B).Dart)
    (atHub : ∀ i, (ends i).fst = (realization G B).hub) (b : ↥(C\H : Finset V)) :
    (univ.filter (fun i => (realization G B).tip (ends i) = (b:V))).card ≤
      ((links G C E H).filter (fun e => e.2 = b)).card := by
  classical
  let fn : I → B.Star (ordinarySub G C E H) := fun i => ⟨ends i, atHub i⟩
  have hfn : Function.Injective fn := fun _ _ hh => ends.injective (congrArg Subtype.val hh)
  have htip (i : I) : (realization G B).tip (ends i) = (↑(B.tip _ (fn i)) : V) := tip_core G B (fn i)
  calc _ = (univ.filter (fun i => B.tip _ (fn i) = b)).card := by
              apply congrArg Finset.card; exact Finset.filter_congr (by simp [htip])
       _ ≤ _ := by
          convert! B.dart_ends_load _ fn hfn b using 1 <;> congr 1 <;> ext i <;> simp

lemma demand_count {I : Type*} [Fintype I] (ends : I ↪ (compressed G B).Dart)
    (atHub : ∀ i, (ends i).fst = (realization G B).hub) : Fintype.card I ≤ B.spoke.card := by
  let fn : I → B.Star (ordinarySub G C E H) := fun i => ⟨ends i, atHub i⟩
  exact B.dart_ends_card _ fn (fun _ _ h => ends.injective (congrArg Subtype.val h))

open scoped Classical in
/-- Uniform global terminal load, with no need to case-split on the location of the ambient
vertex in a routing consumer. Source and target can both be counted by taking `I := Q × Bool`. -/
lemma ambient_load {I : Type*} [Fintype I] (ends : I ↪ (compressed G B).Dart)
    (atHub : ∀ i, (ends i).fst = (realization G B).hub) (h : ℕ)
    (hcap : ∀ b, ((links G C E H).filter (fun e => e.2 = b)).card ≤ h) (v : V) :
    (univ.filter (fun i => (realization G B).tip (ends i) = v)).card ≤ h := by
  classical
  by_cases hv : v ∈ C \ H
  · exact (demand_load G B ends atHub (⟨v,hv⟩ : ↥(C \ H : Finset V))).trans (hcap _)
  · have hempty : (univ.filter (fun i => (realization G B).tip (ends i) = v)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have ht : (realization G B).proj v = (realization G B).hub := by
        rw [← (Finset.mem_filter.mp hi).2, (realization G B).proj_tip, atHub]
      exact hv ((proj_eq_hub G B).mp ht)
    rw [hempty]; simp

lemma total_le_order {I : Type*} [Fintype I] (ends : I ↪ (compressed G B).Dart)
    (atHub : ∀ i, (ends i).fst = (realization G B).hub) : Fintype.card I ≤ Fintype.card V := by
  apply (demand_count G B ends atHub).trans
  apply (Single.spoke_card_le B).trans
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

open scoped Classical in
private lemma card_ends_eq {K W : Type*} [Fintype K] [DecidableEq W] (f : K × Bool → W) (v : W) :
    (univ.filter (fun i => f (i,false) = v)).card + (univ.filter (fun i => f (i,true) = v)).card =
      (univ.filter (fun i => f i = v)).card := by
  classical
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  exact Nat.add_comm ..

open scoped Classical in
/-- Exact form for a list of portal demands as delivered by `Realization.invokePortal`:
maximum load counting both end selectors, and an order bound for the number of demands. -/
lemma portal_caps {m : ℕ}
    (inc : Fin m × Bool ↪ {d : (compressed G B).Dart // d.fst = (realization G B).hub})
    (h : ℕ) (hcap : ∀ b, ((links G C E H).filter (fun e => e.2 = b)).card ≤ h) :
    m ≤ Fintype.card V ∧
    ∀ v : V, (univ.filter (fun i => (realization G B).tip (inc (i,false)).1 = v)).card +
             (univ.filter (fun i => (realization G B).tip (inc (i,true)).1 = v)).card ≤ h := by
  classical
  let ends := inc.trans (Function.Embedding.subtype _)
  have hHub (i : Fin m × Bool) : (ends i).fst = (realization G B).hub := (inc i).2
  constructor
  · have hn := total_le_order G B ends hHub
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hn
    omega
  intro v
  have hl := ambient_load G B ends hHub h hcap v
  exact (card_ends_eq (fun i => (realization G B).tip (inc i).1) v).trans_le hl

/-- The order of the smaller graph, in the exact shape used by the dense numeric budget. -/
lemma shrink (hHC : H ⊆ C) (hs : 2*(H.card+1) ≤ C.card) :
    2*Fintype.card (↥(retained C H) ⊕ Unit) + C.card ≤ 2*Fintype.card V := by
  simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_coe] using retained_add_portal_card_le hHC hs

end Erdos184.DensePortal
