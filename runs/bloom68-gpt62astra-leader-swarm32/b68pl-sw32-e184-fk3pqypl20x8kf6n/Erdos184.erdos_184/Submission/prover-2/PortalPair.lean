import FormalConjecturesUtil

/-!
# Pairing cross edges for a core with portals

An edge from the exterior `X` into a core terminal `c : C` has a home block `home c : P`.
Pair these incidences at each exterior vertex within their home block. A pair forms a
stick `u-x-v`; in each fiber `(x,p)` there is at most one unpaired edge, called a spoke.
Thus one can compress the unpaired edges to a simple graph on `X ⊕ P`.
-/

namespace Erdos184.PortalPair

open Finset

variable {X C P : Type*}

/-- A two-edge path with middle vertex in the exterior and its two ends in a core. -/
structure Stick (X C : Type*) where
  mid : X
  fst : C
  snd : C
  deriving DecidableEq, Fintype

namespace Stick

variable (t : Stick X C)

/-- The masked `X × C` edge set of a stick. -/
noncomputable def edges : Finset (X × C) := by classical exact {(t.mid,t.fst), (t.mid,t.snd)}

@[simp] theorem mem_edges {e : X × C} :
    e ∈ t.edges ↔ e = (t.mid,t.fst) ∨ e = (t.mid,t.snd) := by classical simp [edges]

@[simp] theorem card_edges_of_ne (h : t.fst ≠ t.snd) : t.edges.card = 2 := by
  classical
  simp [edges, h]

/-- Support as a three-vertex unit suitable for disjoint chunking. -/
noncomputable def verts : Finset (X ⊕ C) := by
  classical exact {Sum.inl t.mid, Sum.inr t.fst, Sum.inr t.snd}

@[simp] theorem inl_mem_verts {x : X} : Sum.inl x ∈ t.verts ↔ x = t.mid := by
  classical simp [verts]

@[simp] theorem inr_mem_verts {c : C} : Sum.inr c ∈ t.verts ↔ c = t.fst ∨ c = t.snd := by
  classical simp [verts]

@[simp] theorem card_verts_of_ne (h : t.fst ≠ t.snd) : t.verts.card = 3 := by
  classical simp [verts, h]

end Stick

open scoped Classical in
/-- Exact partition of crossing incidences; no two unpaired edges enter the same port at `x`. -/
structure Pairing (home : C → P) (cross : Finset (X × C)) where
  sticks : Finset (Stick X C)
  spoke : Finset (X × C)
  good : ∀ t ∈ sticks, t.fst ≠ t.snd ∧ home t.fst = home t.snd
  covers : spoke ∪ sticks.biUnion Stick.edges = cross
  separate : Disjoint spoke (sticks.biUnion Stick.edges)
  pairwise : (↑sticks : Set (Stick X C)).PairwiseDisjoint Stick.edges
  one : ∀ x u v, (x,u) ∈ spoke → (x,v) ∈ spoke → home u = home v → u = v

variable (home : C → P) (cross : Finset (X × C))

/-- Per `(exterior vertex, core block)`, greedily pair off until at most one edge is left. -/
theorem exists_pairing : Nonempty (Pairing home cross) := by
  classical
  induction cross using Finset.strongInductionOn with
  | _ cross ih =>
    by_cases H : ∃ x u v, (x,u) ∈ cross ∧ (x,v) ∈ cross ∧ home u = home v ∧ u ≠ v
    · obtain ⟨x,u,v,hu,hv,hh,hne⟩ := H
      let t : Stick X C := ⟨x,u,v⟩
      have ht : t.edges ⊆ cross := by
        intro e he
        rcases (Stick.mem_edges _).mp he with rfl | rfl
        · exact hu
        · exact hv
      let R := cross \ t.edges
      have hu' : (x,u) ∉ R := by simp [R,t]
      have hR : R ⊂ cross := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun h => hu' (h ▸ hu)⟩
      obtain ⟨B⟩ := ih R hR
      have h0 : Disjoint t.edges R := by exact Finset.disjoint_sdiff
      have h1 : Disjoint t.edges B.spoke := h0.mono_right (Finset.subset_union_left.trans B.covers.le)
      have h2 : Disjoint t.edges (B.sticks.biUnion Stick.edges) :=
        h0.mono_right (Finset.subset_union_right.trans B.covers.le)
      refine ⟨{ sticks := insert t B.sticks, spoke := B.spoke, good := ?_, covers := ?_,
                separate := ?_, pairwise := ?_, one := B.one }⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact ⟨hne,hh⟩
        · exact B.good s hs
      · rw [Finset.biUnion_insert, Finset.union_left_comm, B.covers]
        exact Finset.union_sdiff_of_subset ht
      · rw [Finset.biUnion_insert, Finset.disjoint_union_right]
        exact ⟨h1.symm,B.separate⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨B.pairwise, fun s hs _ => h2.mono_right (Finset.subset_biUnion_of_mem _ hs)⟩
    · refine ⟨{ sticks := ∅, spoke := cross, good := by simp, covers := by simp,
                separate := by simp, pairwise := by simp, one := ?_ }⟩
      intro x u v hu hv hh
      by_contra hne
      exact H ⟨x,u,v,hu,hv,hh,hne⟩

/-- Add independent terminal vertices and the listed spokes to an exterior graph. -/
def sumGraph {T : Type*} (base : SimpleGraph X) (E : Finset (X × T)) : SimpleGraph (X ⊕ T) where
  Adj
    | .inl x, .inl y => base.Adj x y
    | .inl x, .inr c => (x,c) ∈ E
    | .inr c, .inl x => (x,c) ∈ E
    | .inr _, .inr _ => False
  symm := ⟨by rintro (x|a) (y|b) h; exacts [base.symm.symm x y h, h, h, h]⟩
  loopless := ⟨by rintro (x|a) h; exacts [base.loopless.irrefl x h, h]⟩

namespace Pairing

variable {home : C → P} {cross : Finset (X × C)} (B : Pairing home cross)

lemma spoke_subset : B.spoke ⊆ cross := by classical exact Finset.subset_union_left.trans B.covers.le

lemma stick_edges_subset {t : Stick X C} (ht : t ∈ B.sticks) : t.edges ⊆ cross := by
  classical
  exact (Finset.subset_biUnion_of_mem Stick.edges ht).trans
    (Finset.subset_union_right.trans B.covers.le)

lemma sticks_eq_of_edge {e : X × C} {t s : Stick X C}
    (ht : t ∈ B.sticks) (hs : s ∈ B.sticks) (ha : e ∈ t.edges) (hb : e ∈ s.edges) : t = s := by
  by_contra hn
  exact Finset.disjoint_left.mp (B.pairwise ht hs hn) ha hb

lemma spoke_not_stick {e : X × C} {t : Stick X C} (he : e ∈ B.spoke) (ht : t ∈ B.sticks) :
    e ∉ t.edges := by
  classical
  intro h
  exact Finset.disjoint_left.mp B.separate he (Finset.mem_biUnion.mpr ⟨t,ht,h⟩)

lemma mem_cross_iff {e : X × C} : e ∈ cross ↔ e ∈ B.spoke ∨ ∃ t ∈ B.sticks, e ∈ t.edges := by
  classical
  simpa using congrArg (fun F : Finset (X × C) => e ∈ F) B.covers.symm |> Iff.of_eq

lemma card_identity : B.spoke.card + 2 * B.sticks.card = cross.card := by
  classical
  calc _ = B.spoke.card + ∑ t ∈ B.sticks, t.edges.card := by
              rw [Finset.sum_congr rfl (fun t ht => t.card_edges_of_ne (B.good t ht).1)]
              simp [Nat.mul_comm]
       _ = (B.spoke ∪ B.sticks.biUnion Stick.edges).card := by
              rw [Finset.card_union_of_disjoint B.separate, Finset.card_biUnion B.pairwise]
       _ = cross.card := congrArg Finset.card B.covers

open scoped Classical in
/-- At a fixed outside vertex the load of sticks is at most its cross degree. -/
lemma mid_load (x : X) : (B.sticks.filter (fun t => Sum.inl x ∈ t.verts)).card ≤
    (cross.filter (fun e => e.1 = x)).card := by
  classical
  apply Finset.card_le_card_of_injOn fun t : Stick X C => (t.mid,t.fst)
  · intro t ht
    obtain ⟨ht,hx⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨B.stick_edges_subset ht (by simp), (t.inl_mem_verts.mp hx).symm⟩
  · intro t ht s hs h
    apply B.sticks_eq_of_edge (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hs).1
        (e := (t.mid,t.fst)) (by simp)
    simp [h]

open scoped Classical in
/-- Even including either end's occurrences, the load at a core terminal is at most its degree. -/
lemma end_load (c : C) : (B.sticks.filter (fun t => Sum.inr c ∈ t.verts)).card ≤
    (cross.filter (fun e => e.2 = c)).card := by
  classical
  apply Finset.card_le_card_of_injOn fun t : Stick X C => (t.mid,c)
  · intro t ht
    obtain ⟨ht,hc⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨B.stick_edges_subset ht (by simpa using t.inr_mem_verts.mp hc), rfl⟩
  · intro t ht s hs h
    obtain ⟨ht,hct⟩ := Finset.mem_filter.mp ht
    obtain ⟨hs,hcs⟩ := Finset.mem_filter.mp hs
    apply B.sticks_eq_of_edge ht hs (e := (t.mid,c)) (by simpa using t.inr_mem_verts.mp hct)
    change (t.mid,c) = (s.mid,c) at h
    rw [h]
    simpa using s.inr_mem_verts.mp hcs

/-- Projected spokes, with repeats compressed; the map is actually injective on the spokes. -/
noncomputable def ports : Finset (X × P) := by
  classical exact B.spoke.image fun e => (e.1,home e.2)

@[simp] lemma mem_ports {x : X} {p : P} : (x,p) ∈ B.ports ↔
    ∃ c, (x,c) ∈ B.spoke ∧ home c = p := by
  classical
  simp only [ports, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  aesop

lemma ports_card : B.ports.card = B.spoke.card := by
  classical
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  rcases a with ⟨x,c⟩
  rcases b with ⟨y,d⟩
  obtain ⟨rfl,hcd⟩ := Prod.mk.inj h
  rw [B.one x c d ha hb hcd]

/-- Decode the unique endpoint of a compressed spoke. -/
noncomputable def terminal {x : X} {p : P} (h : (x,p) ∈ B.ports) : C :=
  (B.mem_ports.mp h).choose

@[simp] lemma terminal_mem {x : X} {p : P} (h : (x,p) ∈ B.ports) : (x,B.terminal h) ∈ B.spoke :=
  (B.mem_ports.mp h).choose_spec.1

lemma home_terminal {x : X} {p : P} (h : (x,p) ∈ B.ports) : home (B.terminal h) = p :=
  (B.mem_ports.mp h).choose_spec.2

lemma terminal_eq {x : X} {p : P} (h : (x,p) ∈ B.ports) {c : C}
    (hc : (x,c) ∈ B.spoke) (hp : home c = p) : B.terminal h = c :=
  B.one x _ c (B.terminal_mem h) hc ((B.home_terminal h).trans hp.symm)

variable (base : SimpleGraph X)

/-- `base` on the exterior together with one unlabeled placeholder per home. -/
noncomputable abbrev compressed := sumGraph base B.ports

/-- Compress a real vertex to itself or its home. -/
def projection (home : C → P) : X ⊕ C → X ⊕ P := Sum.map id home

/-- Actual endpoint of an oriented link in the reduced graph. -/
noncomputable def attach : (B.compressed base).Dart → X ⊕ C
  | ⟨(.inl x,_),_⟩ => .inl x
  | ⟨(.inr _,.inl _),h⟩ => .inr (B.terminal h)
  | ⟨(.inr _,.inr _),h⟩ => h.elim

@[simp] lemma projection_attach (d : (B.compressed base).Dart) :
    projection home (B.attach base d) = d.fst := by
  rcases d with ⟨⟨x,y⟩,h⟩
  rcases x with x|p
  · rfl
  rcases y with y|q
  · change Sum.inr (home (B.terminal h)) = Sum.inr p
    exact congrArg Sum.inr (B.home_terminal h)
  · exact h.elim

lemma attach_adj (d : (B.compressed base).Dart) :
    (sumGraph base B.spoke).Adj (B.attach base d) (B.attach base d.symm) := by
  rcases d with ⟨⟨x,y⟩,h⟩
  rcases x with x|p <;> rcases y with y|q
  · exact h
  · exact B.terminal_mem h
  · exact B.terminal_mem h
  · exact h.elim

/-- Every exterior link or residual spoke occurs as a lifted edge of the compressed graph. -/
lemma exists_attach {a b : X ⊕ C} (h : (sumGraph base B.spoke).Adj a b) :
    ∃ d : (B.compressed base).Dart, B.attach base d = a ∧ B.attach base d.symm = b := by
  rcases a with x|u <;> rcases b with y|v
  · exact ⟨⟨(.inl x,.inl y),h⟩,rfl,rfl⟩
  · have hh : (x,home v) ∈ B.ports := B.mem_ports.mpr ⟨v,h,rfl⟩
    exact ⟨⟨(.inl x,.inr (home v)),hh⟩,rfl,congrArg Sum.inr (B.terminal_eq hh h rfl)⟩
  · have hh : (y,home u) ∈ B.ports := B.mem_ports.mpr ⟨u,h,rfl⟩
    exact ⟨⟨(.inr (home u),.inl y),hh⟩,congrArg Sum.inr (B.terminal_eq hh h rfl),rfl⟩
  · exact h.elim

lemma project_adj {a b : X ⊕ C} (h : (sumGraph base B.spoke).Adj a b) :
    (B.compressed base).Adj (projection home a) (projection home b) := by
  obtain ⟨d,h1,h2⟩ := B.exists_attach base h
  rw [← h1, ← h2, B.projection_attach, B.projection_attach]
  exact d.adj

/-- The link graph and compressed graph have bijective oriented edges, via actual attachment. -/
noncomputable def dartEquiv : (B.compressed base).Dart ≃ (sumGraph base B.spoke).Dart where
  toFun d := ⟨(B.attach base d, B.attach base d.symm), B.attach_adj base d⟩
  invFun d := ⟨(projection home d.fst, projection home d.snd), B.project_adj base d.adj⟩
  left_inv d := by
    ext <;> exact B.projection_attach base _
  right_inv d := by
    rcases d with ⟨⟨a,b⟩,h⟩
    obtain ⟨k,h1,h2⟩ := B.exists_attach base h
    dsimp only at h1 h2
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · change B.attach base ⟨(projection home a, projection home b),_⟩ = a
      convert h1 using 2
      apply SimpleGraph.Dart.ext
      simp only [← h1, ← h2, B.projection_attach]
      rfl
    · change B.attach base (⟨(projection home a, projection home b),_⟩ : (B.compressed base).Dart).symm = b
      convert h2 using 2
      apply congrArg SimpleGraph.Dart.symm
      apply SimpleGraph.Dart.ext
      simp only [← h1, ← h2, B.projection_attach]
      rfl

end Pairing

end Erdos184.PortalPair
