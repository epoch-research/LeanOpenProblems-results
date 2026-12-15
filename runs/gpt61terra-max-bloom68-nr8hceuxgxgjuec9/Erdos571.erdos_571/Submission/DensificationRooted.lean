import Submission.DensificationIterate
import Submission.RootedPowerLower

/-!
# Root-reduced densification

`U` is the set of **nonroots**.  The reduced graph deletes every edge whose
endpoints are both roots, including the newly added universal vertices.
The original root set must be independent to preserve the original edge
count, as required for the Bukh–Conlon balance formula.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571Densification

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Image of a set of original vertices in the universal extension. -/
noncomputable def oldSet (S : Finset W) (t : ℕ) : Finset (Vertex W t) :=
  S.image Sum.inl

@[simp] theorem mem_oldSet_old (S : Finset W) (t : ℕ) (w : W) :
    (Sum.inl w : Vertex W t) ∈ oldSet S t ↔ w ∈ S := by
  simp [oldSet]

@[simp] theorem mem_oldSet_new (S : Finset W) (t : ℕ) (b : Bool) (i : Fin t) :
    (Sum.inr (b,i) : Vertex W t) ∉ oldSet S t := by
  simp [oldSet]

@[simp] theorem oldSet_card (S : Finset W) (t : ℕ) : (oldSet S t).card = S.card := by
  simp [oldSet, Finset.card_image_of_injective, Sum.inl_injective]

/-- Root-reduced densification: retain precisely those edges of `F(t)`
incident with an original nonroot.  All newly adjoined vertices are roots. -/
noncomputable def reduced (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t : ℕ) :
    SimpleGraph (Vertex W t) where
  Adj x y := (graph F c t).Adj x y ∧ (x ∈ oldSet U t ∨ y ∈ oldSet U t)
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩⟩
  loopless := ⟨fun x h => (graph F c t).irrefl h.1⟩

@[simp] theorem reduced_adj_old_old (F : SimpleGraph W) (c : W → Bool)
    (U : Finset W) (t : ℕ) (x y : W) :
    (reduced F c U t).Adj (.inl x) (.inl y) ↔
      F.Adj x y ∧ (x ∈ U ∨ y ∈ U) := by
  simp [reduced]

@[simp] theorem reduced_adj_old_new (F : SimpleGraph W) (c : W → Bool)
    (U : Finset W) (t : ℕ) (x : W) (b : Bool) (i : Fin t) :
    (reduced F c U t).Adj (.inl x) (.inr (b,i)) ↔ c x ≠ b ∧ x ∈ U := by
  simp [reduced]

@[simp] theorem reduced_adj_new_old (F : SimpleGraph W) (c : W → Bool)
    (U : Finset W) (t : ℕ) (b : Bool) (i : Fin t) (x : W) :
    (reduced F c U t).Adj (.inr (b,i)) (.inl x) ↔ b ≠ c x ∧ x ∈ U := by
  simp [reduced]

@[simp] theorem reduced_adj_new_new (F : SimpleGraph W) (c : W → Bool)
    (U : Finset W) (t : ℕ) (b d : Bool) (i j : Fin t) :
    ¬ (reduced F c U t).Adj (.inr (b,i)) (.inr (d,j)) := by
  simp [reduced]

/-- The reduced graph is a spanning subgraph of the full densification. -/
theorem reduced_le (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t : ℕ) :
    reduced F c U t ≤ graph F c t := fun _ _ h => h.1

/-- Its inherited two-colouring remains proper. -/
theorem reduced_bipartite (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t : ℕ)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) : (reduced F c U t).IsBipartite := by
  obtain ⟨color⟩ := graph_bipartite F c t hc
  exact ⟨color.comap (SimpleGraph.Hom.ofLE (reduced_le F c U t))⟩

/-- Root independence, in the form that every edge has a nonroot endpoint. -/
def RootCover (F : SimpleGraph W) (U : Finset W) : Prop :=
  ∀ ⦃x y⦄, F.Adj x y → x ∈ U ∨ y ∈ U

/-- Under root independence the entire old graph survives the root reduction. -/
def oldReducedCopy (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t : ℕ)
    (hcover : RootCover F U) : F.Copy (reduced F c U t) :=
  ⟨⟨Sum.inl, fun h => ⟨h, by simpa using hcover h⟩⟩, Sum.inl_injective⟩

/-- If each side contains a nonroot, no newly adjoined root is isolated.
Old vertices are nonisolated whenever the original graph was. -/
theorem reduced_no_isolated (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t : ℕ)
    (hcover : RootCover F U) (hno : ∀ w, ∃ w', F.Adj w w')
    (hsides : ∀ b : Bool, ∃ w ∈ U, c w ≠ b) :
    ∀ x, ∃ y, (reduced F c U t).Adj x y := by
  intro x
  cases x with
  | inl w =>
    obtain ⟨w', hww'⟩ := hno w
    exact ⟨.inl w', ⟨hww', by simpa using hcover hww'⟩⟩
  | inr z =>
    rcases z with ⟨b,i⟩
    obtain ⟨w, hw, hcw⟩ := hsides b
    exact ⟨.inl w, (reduced_adj_new_old F c U t b i w).mpr ⟨hcw.symm, hw⟩⟩

/-- An unordered edge is incident with `S` exactly when one of its
endpoints lies in `S`. -/
theorem mem_incident_mk {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) (S : Finset X) (x y : X) :
    s(x,y) ∈ E571Greedy.incidentEdges H S ↔ H.Adj x y ∧ (x ∈ S ∨ y ∈ S) := by
  classical
  rw [E571Greedy.mem_incidentEdges_iff]
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
  aesop

/-- The original incident edges, relabelled as old-old edges. -/
noncomputable def oldIncident (F : SimpleGraph W) (S : Finset W) (t : ℕ) :
    Finset (Sym2 (Vertex W t)) :=
  (E571Greedy.incidentEdges F S).image (Sym2.map (Sum.inl : W → Vertex W t))

/-- New root edges incident to `S`, labelled by `(nonroot, root index)`. -/
def newEdge (c : W → Bool) (t : ℕ) (z : W × Fin t) : Sym2 (Vertex W t) :=
  s(Sum.inl z.1, Sum.inr (!c z.1, z.2))

noncomputable def newIncident (c : W → Bool) (S : Finset W) (t : ℕ) :
    Finset (Sym2 (Vertex W t)) :=
  (S ×ˢ (univ : Finset (Fin t))).image (newEdge c t)

/-- New root edges have no duplicate labels. -/
theorem newEdge_injective (c : W → Bool) (t : ℕ) : Function.Injective (newEdge c t) := by
  intro x y h
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  simp only [newEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, false_and, or_false, Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2.2

@[simp] theorem card_newIncident (c : W → Bool) (S : Finset W) (t : ℕ) :
    (newIncident c S t).card = S.card*t := by
  simp [newIncident, Finset.card_image_of_injective _ (newEdge_injective c t)]

@[simp] theorem card_oldIncident (F : SimpleGraph W) (S : Finset W) (t : ℕ) :
    (oldIncident F S t).card = (E571Greedy.incidentEdges F S).card := by
  simp [oldIncident, Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)]

end E571Densification

namespace E571Densification

variable {W : Type*} [Fintype W] [DecidableEq W]

@[simp] theorem oldIncident_old_old (F : SimpleGraph W) (S : Finset W) (t : ℕ) (x y : W) :
    s((Sum.inl x : Vertex W t), Sum.inl y) ∈ oldIncident F S t ↔
      s(x,y) ∈ E571Greedy.incidentEdges F S := by
  classical
  constructor
  · intro h
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
    have hxy : Sym2.map (Sum.inl : W → Vertex W t) e =
        Sym2.map (Sum.inl : W → Vertex W t) s(x,y) := by simpa using heq
    have : e = s(x,y) := (Sym2.map.injective Sum.inl_injective) hxy
    simpa [this] using he
  · intro h
    exact Finset.mem_image.mpr ⟨s(x,y), h, rfl⟩

@[simp] theorem oldIncident_old_new (F : SimpleGraph W) (S : Finset W) (t : ℕ)
    (x : W) (b : Bool) (i : Fin t) :
    s((Sum.inl x : Vertex W t), Sum.inr (b,i)) ∉ oldIncident F S t := by
  classical
  intro h
  obtain ⟨e, _, heq⟩ := Finset.mem_image.mp h
  induction e using Sym2.inductionOn with
  | _ y z => simp [Sym2.eq_iff] at heq

@[simp] theorem oldIncident_new_new (F : SimpleGraph W) (S : Finset W) (t : ℕ)
    (b d : Bool) (i j : Fin t) :
    s((Sum.inr (b,i) : Vertex W t), Sum.inr (d,j)) ∉ oldIncident F S t := by
  classical
  intro h
  obtain ⟨e, _, heq⟩ := Finset.mem_image.mp h
  induction e using Sym2.inductionOn with
  | _ y z => simp [Sym2.eq_iff] at heq

@[simp] theorem newIncident_old_old (c : W → Bool) (S : Finset W) (t : ℕ) (x y : W) :
    s((Sum.inl x : Vertex W t), Sum.inl y) ∉ newIncident c S t := by
  classical
  intro h
  obtain ⟨⟨w,i⟩, _, heq⟩ := Finset.mem_image.mp h
  simp [newEdge, Sym2.eq_iff] at heq

@[simp] theorem newIncident_new_new (c : W → Bool) (S : Finset W) (t : ℕ)
    (b d : Bool) (i j : Fin t) :
    s((Sum.inr (b,i) : Vertex W t), Sum.inr (d,j)) ∉ newIncident c S t := by
  classical
  intro h
  obtain ⟨⟨w,k⟩, _, heq⟩ := Finset.mem_image.mp h
  simp [newEdge, Sym2.eq_iff] at heq

@[simp] theorem newIncident_old_new (c : W → Bool) (S : Finset W) (t : ℕ)
    (x : W) (b : Bool) (i : Fin t) :
    s((Sum.inl x : Vertex W t), Sum.inr (b,i)) ∈ newIncident c S t ↔
      x ∈ S ∧ b = !c x := by
  classical
  constructor
  · intro h
    obtain ⟨⟨w,j⟩, hj, heq⟩ := Finset.mem_image.mp h
    have hw : w ∈ S := (Finset.mem_product.mp hj).1
    have he : w = x ∧ (!c w, j) = (b,i) := by
      simpa only [newEdge, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
        Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, false_and, or_false] using heq
    rcases he with ⟨rfl, he⟩
    exact ⟨hw, (congrArg Prod.fst he).symm⟩
  · rintro ⟨hx, rfl⟩
    exact Finset.mem_image.mpr ⟨(x,i), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩

/-- Original and newly added incident edges are disjoint as unordered edges. -/
theorem oldIncident_disjoint_newIncident (F : SimpleGraph W) (c : W → Bool)
    (S : Finset W) (t : ℕ) : Disjoint (oldIncident F S t) (newIncident c S t) := by
  apply Finset.disjoint_left.mpr
  intro e heold henew
  induction e using Sym2.inductionOn with
  | _ x y =>
    cases x with
    | inl x =>
      cases y with
      | inl y => exact (newIncident_old_old c S t x y) henew
      | inr y => rcases y with ⟨b,i⟩; exact (oldIncident_old_new F S t x b i) heold
    | inr x =>
      rcases x with ⟨b,i⟩
      cases y with
      | inl y =>
        rw [Sym2.eq_swap] at heold
        exact (oldIncident_old_new F S t y b i) heold
      | inr y =>
        rcases y with ⟨d,j⟩
        exact (oldIncident_new_new F S t b d i j) heold

/-- The exact incident-edge decomposition: densification adds precisely `t`
edges for every nonroot in the chosen subset. -/
theorem incidentEdges_reduced_eq (F : SimpleGraph W) (c : W → Bool)
    (U S : Finset W) (t : ℕ) (hSU : S ⊆ U) :
    E571Greedy.incidentEdges (reduced F c U t) (oldSet S t) =
      oldIncident F S t ∪ newIncident c S t := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [mem_incident_mk]
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        simp only [reduced_adj_old_old, mem_oldSet_old, Finset.mem_union,
          oldIncident_old_old, newIncident_old_old, or_false, mem_incident_mk]
        constructor
        · rintro ⟨⟨hF, _⟩, hS⟩; exact ⟨hF, hS⟩
        · rintro ⟨hF, hS⟩
          exact ⟨⟨hF, hS.elim (fun hx => Or.inl (hSU hx)) (fun hy => Or.inr (hSU hy))⟩, hS⟩
      | inr y =>
        rcases y with ⟨b,i⟩
        simp only [reduced_adj_old_new, mem_oldSet_old, mem_oldSet_new, or_false,
          Finset.mem_union, oldIncident_old_new, false_or, newIncident_old_new]
        cases hx : c x <;> cases b <;> simp_all <;> exact fun h => hSU h
    | inr x =>
      rcases x with ⟨b,i⟩
      cases y with
      | inl y =>
        rw [Sym2.eq_swap]
        simp only [reduced_adj_new_old, mem_oldSet_new, mem_oldSet_old, false_or,
          Finset.mem_union, oldIncident_old_new, newIncident_old_new]
        cases hy : c y <;> cases b <;> simp_all <;> exact fun h => hSU h
      | inr y =>
        rcases y with ⟨d,j⟩
        simp only [reduced_adj_new_new, false_and, mem_oldSet_new, not_false_eq_true,
          Finset.mem_union, oldIncident_new_new, newIncident_new_new, or_self]

/-- The numerical incident-edge formula. -/
theorem incidentEdges_reduced_card (F : SimpleGraph W) (c : W → Bool)
    (U S : Finset W) (t : ℕ) (hSU : S ⊆ U) :
    (E571Greedy.incidentEdges (reduced F c U t) (oldSet S t)).card =
      (E571Greedy.incidentEdges F S).card + t*S.card := by
  rw [incidentEdges_reduced_eq F c U S t hSU,
    Finset.card_union_of_disjoint (oldIncident_disjoint_newIncident F c S t),
    card_oldIncident, card_newIncident]
  rw [Nat.mul_comm S.card t]

end E571Densification

namespace E571Densification

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Root independence is equivalent to saying that all original edges are
incident with the nonroot set. -/
theorem incidentEdges_eq_edgeFinset (F : SimpleGraph W) (U : Finset W)
    (hcover : RootCover F U) : E571Greedy.incidentEdges F U = F.edgeFinset := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [mem_incident_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨And.left, fun h => ⟨h, hcover h⟩⟩

/-- By construction every surviving edge of the reduced graph meets its
nonroot set. -/
theorem reduced_incident_all (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t : ℕ) :
    E571Greedy.incidentEdges (reduced F c U t) (oldSet U t) =
      (reduced F c U t).edgeFinset := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [mem_incident_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · exact And.left
    · intro h
      exact ⟨h, h.2⟩

/-- Under root independence, the root-reduced densification has exactly
`e(F)+t|U|` edges, not the much larger count of the full `F(t)`. -/
theorem reduced_edge_card (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t : ℕ)
    (hcover : RootCover F U) :
    (reduced F c U t).edgeFinset.card = F.edgeFinset.card + t*U.card := by
  have h := incidentEdges_reduced_card F c U U t (by rfl)
  rw [reduced_incident_all, incidentEdges_eq_edgeFinset F U hcover] at h
  exact h

/-- Every subset of the lifted nonroots is the lift of a unique subset of
`U`. -/
theorem subset_oldSet_eq (U : Finset W) (t : ℕ) (T : Finset (Vertex W t))
    (hT : T ⊆ oldSet U t) : ∃ S ⊆ U, oldSet S t = T := by
  classical
  let S : Finset W := U.filter fun w => (Sum.inl w : Vertex W t) ∈ T
  refine ⟨S, Finset.filter_subset _ _, ?_⟩
  ext z
  cases z with
  | inl w =>
    simp only [mem_oldSet_old, S, Finset.mem_filter]
    constructor
    · exact And.right
    · intro hw
      exact ⟨(mem_oldSet_old U t w).mp (hT hw), hw⟩
  | inr z =>
    rcases z with ⟨b,i⟩
    simp only [mem_oldSet_new, false_iff]
    intro h
    exact mem_oldSet_new U t b i (hT h)

/-- **Rooted balance survives densification.**  The edge-to-nonroot ratio
increases by exactly `t`.  The original roots must be independent; omitting
this hypothesis would count deleted root-root edges in the old total. -/
theorem reduced_balanced (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t : ℕ)
    (hcover : RootCover F U) (hbalanced : E571Greedy.BalancedDensity F U) :
    E571Greedy.BalancedDensity (reduced F c U t) (oldSet U t) := by
  intro T hT
  obtain ⟨S, hSU, rfl⟩ := subset_oldSet_eq U t T hT
  have h := hbalanced S hSU
  rw [reduced_edge_card F c U t hcover, oldSet_card, oldSet_card,
    incidentEdges_reduced_card F c U S t hSU]
  nlinarith

/-- With a nonroot on each side, the reduced graph remains connected when
the original connected graph has independent roots. -/
theorem reduced_connected (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t : ℕ)
    (hconn : F.Connected) (hcover : RootCover F U)
    (hsides : ∀ b : Bool, ∃ w ∈ U, c w ≠ b) :
    (reduced F c U t).Connected := by
  obtain ⟨w₀⟩ := hconn.nonempty
  let copy := oldReducedCopy F c U t hcover
  have hreach (x : Vertex W t) : (reduced F c U t).Reachable x (.inl w₀) := by
    cases x with
    | inl w =>
      have h := (hconn w w₀).map copy.toHom
      exact h
    | inr z =>
      rcases z with ⟨b,i⟩
      obtain ⟨w, hw, hc⟩ := hsides b
      have he : (reduced F c U t).Adj (.inr (b,i)) (.inl w) :=
        (reduced_adj_new_old F c U t b i w).mpr ⟨hc.symm, hw⟩
      exact he.reachable.trans ((hconn w w₀).map copy.toHom)
  letI : Nonempty (Vertex W t) := ⟨.inl w₀⟩
  exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩

/-- Combining the balance formula with the existing general rooted-power
lower construction gives an actual fixed forbidden graph and an explicit
integral lower bound.  The hypotheses include root independence and a
nonroot on each side, so no unrestricted `Attains` transfer is asserted. -/
theorem reduced_power_extremal_lower
    (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (t : ℕ)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hcover : RootCover F U) (hbalanced : E571Greedy.BalancedDensity F U)
    (hb : 0 < F.edgeFinset.card) (hsize : U.card < 2*F.edgeFinset.card)
    (hU : U.Nonempty) (hno : ∀ w, ∃ w', F.Adj w w')
    (hsides : ∀ b : Bool, ∃ w ∈ U, c w ≠ b) :
    ∃ p N : ℕ, 0 < p ∧
      (E571RootedPower.graph (reduced F c U t) (oldSet U t) p).IsBipartite ∧
      ∀ n ≥ N,
        n^(2*(F.edgeFinset.card+t*U.card)-U.card) ≤
        (2^(F.edgeFinset.card+t*U.card) *
          (2^(F.edgeFinset.card+t*U.card+1))^
            (2*(F.edgeFinset.card+t*U.card)-U.card)) *
        (SimpleGraph.extremalNumber n
          (E571RootedPower.graph (reduced F c U t) (oldSet U t) p))^
            (F.edgeFinset.card+t*U.card) := by
  classical
  let B := F.edgeFinset.card+t*U.card
  have hB : 0 < B := by dsimp [B]; positivity
  have hsize' : (oldSet U t).card < 2*B := by
    rw [oldSet_card]
    dsimp [B]
    nlinarith
  have hU' : (oldSet U t).Nonempty := by
    apply Finset.card_pos.mp
    rw [oldSet_card]
    exact Finset.card_pos.mpr hU
  have h := E571RootedPower.balanced_family_and_power_extremal_lower_exists_degree
    (reduced F c U t) (oldSet U t) B (reduced_balanced F c U t hcover hbalanced)
    (by dsimp [B]; exact reduced_edge_card F c U t hcover)
    hB hsize' hU' (reduced_no_isolated F c U t hcover hno hsides)
    (reduced_bipartite F c U t hc)
  obtain ⟨p, N, hp, hbip, hN⟩ := h
  refine ⟨p, N, hp, hbip, ?_⟩
  intro n hn
  have hh := (hN n hn).2.2
  simpa only [oldSet_card, B] using hh

end E571Densification
