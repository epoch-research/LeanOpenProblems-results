import Submission.CoronaFrontierCut
import Submission.CommonNeighborProbability

/-!
# Every proper selected state: P2, Case U, or Case K

All partial fixed sets are quantified, with no symmetry or interval assumption.
The no-P2 local facts are proved using the actual retained private leaves (and
the folded anchor at y).  Both branches provide literal source copies and prove
that every output is fixed.  Ordinary sources are used only in Case K.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier
open SimpleGraph Finset StationaryTree

variable {U : Type*} [Fintype U]

/-- A connected component of the unknown core D\\W, recorded by elementary
finite graph data. Its existence is proved next, not assumed as a certificate. -/
structure UnknownComponent (G : SimpleGraph U) (D W K : Finset U) : Prop where
  connected : (G.induce (K : Set U)).Connected
  subset : K ⊆ D
  disjoint : Disjoint K W
  closed : ∀ u ∈ K, ∀ v ∈ D, v ∉ W → G.Adj u v → v ∈ K

lemma UnknownComponent.unknown {G : SimpleGraph U} {D W K : Finset U}
    (h : UnknownComponent G D W K) {u : U} (hu : u ∈ K) : u ∈ D ∧ u ∉ W :=
  ⟨h.subset hu, fun hw => Finset.disjoint_left.mp h.disjoint hu hw⟩

/-- An unknown component can be chosen through ANY specified unknown vertex. -/
theorem exists_unknownComponent_through (G : SimpleGraph U) (D W : Finset U)
    (y : U) (hyD : y ∈ D) (hyW : y ∉ W) :
    ∃ K : Finset U, y ∈ K ∧ UnknownComponent G D W K := by
  let H := G.induce (↑(D \ W) : Set U)
  let c := H.connectedComponentMk ⟨y, Finset.mem_sdiff.mpr ⟨hyD,hyW⟩⟩
  let e : c.toSimpleGraph ↪g G :=
    (SimpleGraph.Embedding.induce (↑(D \ W) : Set U)).comp (SimpleGraph.Embedding.induce c.supp)
  let K := Finset.univ.image e
  have hmem (u : U) : u ∈ K ↔ ∃ v : c, e v = u := by simp [K]
  have hyK : y ∈ K := (hmem y).mpr ⟨⟨⟨y, Finset.mem_sdiff.mpr ⟨hyD,hyW⟩⟩, rfl⟩, rfl⟩
  refine ⟨K, hyK, ?_, ?_, ?_, ?_⟩
  · have he : (K : Set U) = Set.range e := by ext u; simpa using hmem u
    rw [he]
    exact e.isoInduceRange.connected_iff.mp c.connected_toSimpleGraph
  · intro u hu
    obtain ⟨v, rfl⟩ := (hmem u).mp hu
    exact (Finset.mem_sdiff.mp v.val.property).1
  · apply Finset.disjoint_left.mpr
    intro u hu hw
    obtain ⟨v, rfl⟩ := (hmem u).mp hu
    exact (Finset.mem_sdiff.mp v.val.property).2 hw
  · intro u hu v hvD hvW huv
    obtain ⟨w, rfl⟩ := (hmem u).mp hu
    have hc : (⟨v, Finset.mem_sdiff.mpr ⟨hvD,hvW⟩⟩ : (D \ W : Finset U)) ∈ c.supp :=
      c.mem_supp_of_adj_mem_supp w.property huv
    exact (hmem v).mpr ⟨⟨⟨v, Finset.mem_sdiff.mpr ⟨hvD,hvW⟩⟩, hc⟩, rfl⟩

/-- The ordinary three-vertex P2 copy carried by a literal source fork. -/
def forkCopy {G : SimpleGraph U} (m x z : U) (hmx : G.Adj m x) (hmz : G.Adj m z) (hxz : x ≠ z) :
    Copy CommonNeighbor.P2 G where
  toHom := {
    toFun := fun v => match v with | none => m | some false => x | some true => z
    map_rel' := by
      apply (CommonNeighbor.P2_isHom_iff G _).mpr
      exact ⟨hmx,hmz⟩ }
  injective' := by
    apply (CommonNeighbor.P2_injective_iff G _ (by
      apply (CommonNeighbor.P2_isHom_iff G _).mpr
      exact ⟨hmx,hmz⟩)).mpr
    exact hxz

namespace Core
variable {A B : Type*} [Fintype A] [Fintype B] (C : Core A B)

/-- Unknown positions on the partial fibre. All private leaves are fixed. -/
def Unknown {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (W : Finset (A ⊕ B)) (v : C.SourceVertex _ (C.fullFold hN f p)) : Prop :=
  match v.val with
  | .inl _ => False
  | .inr u => u ∈ C.pendant p ∧ u ∉ W

/-- Absence of a geometric P2 with unknown middle and two fixed endpoints. -/
def NoFixedFork {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (W : Finset (A ⊕ B)) : Prop :=
  ∀ m, C.Unknown hN f p W m → ∀ x z,
    ¬C.Unknown hN f p W x → ¬C.Unknown hN f p W z →
    (C.source _ (C.fullFold hN f p)).Adj m x → (C.source _ (C.fullFold hN f p)).Adj m z → x = z

/-- Failure of the local condition supplies an ACTUAL ordinary connected P2. -/
theorem fixedFork_or_noFixedFork {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) (W : Finset (A ⊕ B)) :
    (∃ e : Copy CommonNeighbor.P2 (C.source _ (C.fullFold hN f p)),
      C.Unknown hN f p W (e none) ∧
      ¬C.Unknown hN f p W (e (some false)) ∧ ¬C.Unknown hN f p W (e (some true))) ∨
    C.NoFixedFork hN f p W := by
  by_cases h : C.NoFixedFork hN f p W
  · exact Or.inr h
  · simp only [NoFixedFork, not_forall] at h
    obtain ⟨m, hm, x, z, hx, hz, hmx, hmz, hxz⟩ := h
    exact Or.inl ⟨forkCopy m x z hmx hmz hxz, hm, hx, hz⟩

/-- No core B in the pendant has a neighbour outside it. -/
lemma pendant_B_closed {N : Finset (A ⊕ B)} (p : C.Port N) {b : B}
    (hb : Sum.inr b ∈ C.pendant p) {a : A} (hba : C.graph.Adj (.inr b) (.inl a)) :
    Sum.inl a ∈ C.pendant p := by
  by_contra ha
  have he := (C.pendant_boundary p hb ha hba).1
  cases he

/-- The root-position of each model A is exterior: its actual private leaf,
or the protected old B anchor at y. -/
lemma cutModel_root_fixed {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) (W : Finset (A ⊕ B)) (a : C.InsideA (C.pendant p)) :
    ¬C.Unknown hN f p W (C.cutModelCopy hN f p (.inl a)) := by
  by_cases ha : a.val = p.val
  · change ¬(match C.cutModelVertex p (.inl a) with | .inl _ => False | .inr u => u ∈ C.pendant p ∧ u ∉ W)
    simp only [cutModelVertex, if_pos ha]
    exact fun h => cutSide_not_anchor C.tree.isAcyclic (C.anchor_adj p).symm h.1
  · change ¬(match C.cutModelVertex p (.inl a) with | .inl _ => False | .inr u => u ∈ C.pendant p ∧ u ∉ W)
    simp only [cutModelVertex, if_neg ha, not_false_eq_true]

/-- An unknown A cannot have a fixed B neighbour INSIDE the pendant. This
includes y: its fixed neighbour b substitutes for its deleted private leaf. -/
theorem noFixedFork_A {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) {W : Finset (A ⊕ B)} (hn : C.NoFixedFork hN f p W)
    {a : A} {b : B} (ha : Sum.inl a ∈ C.pendant p) (haW : Sum.inl a ∉ W)
    (hb : Sum.inr b ∈ C.pendant p) (hab : C.graph.Adj (.inl a) (.inr b)) : Sum.inr b ∉ W := by
  intro hbW
  let aa : C.InsideA (C.pendant p) := ⟨a,ha⟩
  let u : C.pendant p := ⟨.inl a,ha⟩
  let v : C.pendant p := ⟨.inr b,hb⟩
  have hadj : (C.source _ (C.fullFold hN f p)).Adj
      (C.cutModelCopy hN f p (.inr u)) (C.cutModelCopy hN f p (.inl aa)) :=
    ((C.cutModelCopy hN f p).toHom.map_rel (show (C.cutModel p).Adj (.inr u) (.inl aa) from rfl)).1
  have he := hn (C.cutModelCopy hN f p (.inr u)) ⟨ha,haW⟩
    (C.cutModelCopy hN f p (.inl aa)) (C.cutModelCopy hN f p (.inr v))
    (C.cutModel_root_fixed hN f p W aa) (fun h => h.2 hbW) hadj hab
  cases (C.cutModelCopy hN f p).injective he

/-- Outside neighbours of a B in an unknown component are fixed A vertices. -/
lemma component_boundary_fixed {N : Finset (A ⊕ B)} (p : C.Port N) {W K : Finset (A ⊕ B)}
    (hK : UnknownComponent C.graph (C.pendant p) W K) {b : B} (hb : Sum.inr b ∈ K)
    {a : A} (ha : Sum.inl a ∉ K) (hba : C.graph.Adj (.inr b) (.inl a)) :
    Sum.inl a ∈ C.pendant p ∧ Sum.inl a ∈ W := by
  have hd := C.pendant_B_closed p (hK.subset hb) hba
  refine ⟨hd, ?_⟩
  by_contra hw
  exact ha (hK.closed _ hb _ hd hw hba)

lemma component_atB {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) {W K : Finset (A ⊕ B)} (hn : C.NoFixedFork hN f p W)
    (hK : UnknownComponent C.graph (C.pendant p) W K) {b : B} (hb : Sum.inr b ∈ K)
    {a a' : A} (ha : Sum.inl a ∉ K) (ha' : Sum.inl a' ∉ K)
    (hab : C.graph.Adj (.inl a) (.inr b)) (ha'b : C.graph.Adj (.inl a') (.inr b)) : a = a' := by
  obtain ⟨haD,haW⟩ := C.component_boundary_fixed p hK hb ha hab.symm
  obtain ⟨ha'D,ha'W⟩ := C.component_boundary_fixed p hK hb ha' ha'b.symm
  have he := hn (C.movingCore hN f p ⟨.inr b,hK.subset hb⟩) (hK.unknown hb)
    (C.movingCore hN f p ⟨.inl a,haD⟩) (C.movingCore hN f p ⟨.inl a',ha'D⟩)
    (fun h => h.2 haW) (fun h => h.2 ha'W) hab.symm ha'b.symm
  exact Sum.inl_injective (congrArg Subtype.val (C.movingCore_injective hN f p he))

/-- Case U: promote exactly the unknown component containing y. -/
theorem caseU_admissible {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) {W K : Finset (A ⊕ B)} (hWD : W ⊆ C.pendant p) (hW : W.Nonempty)
    (hn : C.NoFixedFork hN f p W) (hK : UnknownComponent C.graph (C.pendant p) W K)
    (hyK : Sum.inl p.val ∈ K) : C.Admissible (N ∪ K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    obtain ⟨w,hw⟩ := hW
    have hm : w ∈ N ∪ K := he ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp hm with hwN | hwK
    · exact Finset.disjoint_left.mp (C.pendant_disjoint hN p) hwN (hWD hw)
    · exact Finset.disjoint_left.mp hK.disjoint hwK hw
  · rw [Finset.coe_union]
    exact connected_induce_union hN.connected.preconnected hK.connected.preconnected
      (C.anchor_mem p) hyK (C.anchor_adj p).symm
  · intro a ha b hab
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (hN.closedA a ha b hab)
    · by_cases hb : Sum.inr b ∈ C.pendant p
      · exact Finset.mem_union_right _ (hK.closed _ ha _ hb
          (C.noFixedFork_A hN f p hn (hK.unknown ha).1 (hK.unknown ha).2 hb hab) hab)
      · have he := (C.pendant_boundary p (hK.subset ha) hb hab).2
        exact Finset.mem_union_left _ (he.symm ▸ C.anchor_mem p)
  · intro b hb a a' ha ha' hab ha'b
    rcases Finset.mem_union.mp hb with hb | hb
    · exact hN.atB b hb a a' (fun h => ha (Finset.mem_union_left _ h))
        (fun h => ha' (Finset.mem_union_left _ h)) hab ha'b
    · exact C.component_atB hN f p hn hK hb (fun h => ha (Finset.mem_union_right _ h))
        (fun h => ha' (Finset.mem_union_right _ h)) hab ha'b

/-- Every new Case-U boundary output is fixed, including arbitrary branching
boundaries, not just arm endpoints. -/
lemma caseU_port_fixed {N : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    {W K : Finset (A ⊕ B)} (hK : UnknownComponent C.graph (C.pendant p) W K)
    (hyK : Sum.inl p.val ∈ K) (q : C.Port (N ∪ K)) :
    Sum.inl q.val ∉ C.pendant p ∨ Sum.inl q.val ∈ W := by
  obtain ⟨b, hb, hqb⟩ := q.property.2
  rcases Finset.mem_union.mp hb with hbN | hbK
  · left
    intro hqD
    have hbD : Sum.inr b ∉ C.pendant p := fun h => Finset.disjoint_left.mp (C.pendant_disjoint hN p) hbN h
    have he := (C.pendant_boundary p hqD hbD hqb).1
    exact q.property.1 (Finset.mem_union_right _ (he.symm ▸ hyK))
  · right
    exact (C.component_boundary_fixed p hK hbK (fun h => q.property.1 (Finset.mem_union_right _ h)) hqb.symm).2

/-- Case K: when y is fixed, every unknown component is an ordinary admissible label. -/
theorem caseK_admissible {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) {W K : Finset (A ⊕ B)} (hyW : Sum.inl p.val ∈ W)
    (hn : C.NoFixedFork hN f p W) (hK : UnknownComponent C.graph (C.pendant p) W K) :
    C.Admissible K := by
  refine ⟨?_, hK.connected, ?_, ?_⟩
  · intro he
    exact Finset.disjoint_left.mp hK.disjoint (he ▸ Finset.mem_univ _) hyW
  · intro a ha b hab
    have hb : Sum.inr b ∈ C.pendant p := by
      by_contra hb
      have he := (C.pendant_boundary p (hK.subset ha) hb hab).1
      exact (hK.unknown ha).2 (he.symm ▸ hyW)
    exact hK.closed _ ha _ hb
      (C.noFixedFork_A hN f p hn (hK.unknown ha).1 (hK.unknown ha).2 hb hab) hab
  · intro b hb a a' ha ha' hab ha'b
    exact C.component_atB hN f p hn hK hb ha ha' hab ha'b

/-- The Case-U parent source is a literal connected subtree of the full source. -/
def caseUCopy {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    {W K : Finset (A ⊕ B)} (hK : UnknownComponent C.graph (C.pendant p) W K)
    (hyK : Sum.inl p.val ∈ K) :
    Copy (C.source (N ∪ K) (C.extendFold hN f p Finset.subset_union_left (Finset.mem_union_right _ hyK)))
      (C.source _ (C.fullFold hN f p)) :=
  C.parentCopy hN f p _ _ (Finset.union_subset_union_right hK.subset)

/-- All private parent outputs, folded or not, lie in the fixed exterior of D. -/
lemma parent_private_fixed {N M : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) (hNM : N ⊆ M) (hyM : Sum.inl p.val ∈ M)
    (hMK : M ⊆ N ∪ C.pendant p) (W : Finset (A ⊕ B)) (a : C.InsideA M) :
    ¬C.Unknown hN f p W (C.parentCopy hN f p hNM hyM hMK
      (C.output M (C.extendFold hN f p hNM hyM) (.inr a))) := by
  change ¬(match C.outputVertex M (C.extendFold hN f p hNM hyM) (.inr a) with
    | .inl _ => False | .inr u => u ∈ C.pendant p ∧ u ∉ W)
  cases hh : (C.extendFold hN f p hNM hyM).assignment a.val with
  | none => simp only [outputVertex, hh, not_false_eq_true]
  | some b =>
    simp only [outputVertex, hh]
    have hbN : Sum.inr b ∈ N := by
      by_cases ha : a.val = p.val
      · have he : C.anchor p = b := by simpa only [ha, extendFold_at, Option.some.injEq] using hh
        exact he ▸ C.anchor_mem p
      · rw [C.extendFold_ne hN f p hNM hyM ha] at hh
        exact (f.valid a.val b hh).2.1
    exact fun h => Finset.disjoint_left.mp (C.pendant_disjoint hN p) hbN h.1

/-- Every Case-U output is fixed on the full partial fibre. -/
theorem caseU_outputs_fixed {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) {W K : Finset (A ⊕ B)}
    (hK : UnknownComponent C.graph (C.pendant p) W K) (hyK : Sum.inl p.val ∈ K)
    (r : C.Root (N ∪ K)) :
    ¬C.Unknown hN f p W (C.caseUCopy hN f p hK hyK
      (C.output (N ∪ K) (C.extendFold hN f p Finset.subset_union_left (Finset.mem_union_right _ hyK)) r)) := by
  cases r with
  | inl q =>
    change ¬(Sum.inl q.val ∈ C.pendant p ∧ Sum.inl q.val ∉ W)
    rcases C.caseU_port_fixed hN p hK hyK q with hd | hw
    · exact fun h => hd h.1
    · exact fun h => h.2 hw
  | inr a => exact C.parent_private_fixed hN f p _ _ _ W a

/-- Case K retains all ACTUAL private source leaves needed by the ordinary
label, because the only newly deleted private leaf belongs to the fixed y. -/
def caseKCopy {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    {W K : Finset (A ⊕ B)} (hyW : Sum.inl p.val ∈ W)
    (hK : UnknownComponent C.graph (C.pendant p) W K) :
    Copy (C.source K Fold.ordinary) (C.source _ (C.fullFold hN f p)) :=
  C.sourceInclusion _ _ (C.sourceSet_mono (hK.subset.trans Finset.subset_union_right) _ _ (by
    intro a ha _
    apply (C.fullFold_private hN f p (hK.subset ha)).mpr
    intro he
    exact (hK.unknown ha).2 (he.symm ▸ hyW)))

/-- All ordinary Case-K roots, including new boundary A roots, are fixed. -/
theorem caseK_outputs_fixed {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) {W K : Finset (A ⊕ B)} (hyW : Sum.inl p.val ∈ W)
    (hK : UnknownComponent C.graph (C.pendant p) W K) (r : C.Root K) :
    ¬C.Unknown hN f p W (C.caseKCopy hN f p hyW hK (C.output K Fold.ordinary r)) := by
  cases r with
  | inl q =>
    obtain ⟨b,hb,hqb⟩ := q.property.2
    have hq := C.component_boundary_fixed p hK hb q.property.1 hqb.symm
    exact fun h => h.2 hq.2
  | inr a => exact not_false

/-- Complete proper-state dichotomy with actual P2 copies, or an admissible
connected Case-U parent, or an ordinary Case-K component. No test is silently
assumed to exist, and no potentially disconnected union is promoted. -/
theorem proper_state_dichotomy {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) (W : Finset (A ⊕ B)) (hWD : W ⊆ C.pendant p)
    (hW : W.Nonempty) (hproper : W ≠ C.pendant p) :
    (∃ e : Copy CommonNeighbor.P2 (C.source _ (C.fullFold hN f p)),
      C.Unknown hN f p W (e none) ∧
      ¬C.Unknown hN f p W (e (some false)) ∧ ¬C.Unknown hN f p W (e (some true))) ∨
    (∃ K, UnknownComponent C.graph (C.pendant p) W K ∧
      Sum.inl p.val ∈ K ∧ C.Admissible (N ∪ K)) ∨
    (Sum.inl p.val ∈ W ∧ ∃ K, UnknownComponent C.graph (C.pendant p) W K ∧ C.Admissible K) := by
  rcases C.fixedFork_or_noFixedFork hN f p W with hp | hn
  · exact Or.inl hp
  · by_cases hy : Sum.inl p.val ∈ W
    · have hex : ∃ u ∈ C.pendant p, u ∉ W := by
        by_contra hh
        apply hproper
        apply Finset.Subset.antisymm hWD
        intro u hu
        by_contra hw
        exact hh ⟨u,hu,hw⟩
      obtain ⟨u,hu,hw⟩ := hex
      obtain ⟨K,_,hK⟩ := exists_unknownComponent_through C.graph (C.pendant p) W u hu hw
      exact Or.inr (Or.inr ⟨hy,K,hK,C.caseK_admissible hN f p hy hn hK⟩)
    · obtain ⟨K,hyK,hK⟩ := exists_unknownComponent_through C.graph (C.pendant p) W
        (.inl p.val) (C.pendant_self p) hy
      exact Or.inr (Or.inl ⟨K,hK,hyK,C.caseU_admissible hN f p hWD hW hn hK hyK⟩)

end Core
end Erdos571.CoronaFrontier
