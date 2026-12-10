import Submission.LightDefs

/-! # The endpoint graph of a family of routes

The two parts contain only labels actually used as left and right endpoints. The sum tags
orient each unordered edge from left to right, even before the two supports are known to
be disjoint in the original label type. For packed routes this orientation recovers a
unique route.
-/

namespace Erdos571.Anchor

universe u
variable {V : Type u} {k : ℕ} (P : Finset (Seq V (k+2)))

/-- Left endpoint labels of the middle `k`-edge segments. -/
noncomputable def srcs : Finset V := by
  classical
  exact P.image (fun p => p (leftIx k))

/-- Right endpoint labels of the middle `k`-edge segments. -/
noncomputable def tgts : Finset V := by
  classical
  exact P.image (fun p => p (rightIx k))

variable {P}

@[simp] theorem mem_srcs {a : V} : a ∈ srcs P ↔ ∃ p ∈ P, p (leftIx k) = a := by
  classical
  exact Finset.mem_image

@[simp] theorem mem_tgts {b : V} : b ∈ tgts P ↔ ∃ p ∈ P, p (rightIx k) = b := by
  classical
  exact Finset.mem_image

theorem left_mem_srcs {p : Seq V (k+2)} (hp : p ∈ P) : p (leftIx k) ∈ srcs P :=
  mem_srcs.mpr ⟨p, hp, rfl⟩

theorem right_mem_tgts {p : Seq V (k+2)} (hp : p ∈ P) : p (rightIx k) ∈ tgts P :=
  mem_tgts.mpr ⟨p, hp, rfl⟩

variable (P)

/-- The endpoint supports, with tags recording which role each vertex plays. -/
abbrev AuxVertex := ↥(srcs P) ⊕ ↥(tgts P)

@[simp] theorem card_auxVertex : Fintype.card (AuxVertex P) = (srcs P).card + (tgts P).card := by
  simp [AuxVertex]

/-- Two vertices are adjacent exactly when they are the two endpoints of a used segment. -/
def auxGraph : SimpleGraph (AuxVertex P) where
  Adj
    | .inl a, .inr b | .inr b, .inl a => ∃ p ∈ P, p (leftIx k) = a.val ∧ p (rightIx k) = b.val
    | _, _ => False
  symm.symm x y := by cases x <;> cases y <;> exact id
  loopless.irrefl x := by cases x <;> exact id

noncomputable instance auxGraph_decidableAdj : DecidableRel (auxGraph P).Adj :=
  fun _ _ => Classical.propDecidable _

@[simp] theorem auxGraph_adj_inl_inr (a : srcs P) (b : tgts P) :
    (auxGraph P).Adj (.inl a) (.inr b) ↔ ∃ p ∈ P, p (leftIx k) = a.val ∧ p (rightIx k) = b.val :=
  Iff.rfl

@[simp] theorem auxGraph_adj_inr_inl (b : tgts P) (a : srcs P) :
    (auxGraph P).Adj (.inr b) (.inl a) ↔ ∃ p ∈ P, p (leftIx k) = a.val ∧ p (rightIx k) = b.val :=
  Iff.rfl

@[simp] theorem auxGraph_not_adj_inl_inl (a a' : srcs P) : ¬ (auxGraph P).Adj (.inl a) (.inl a') :=
  id

@[simp] theorem auxGraph_not_adj_inr_inr (b b' : tgts P) : ¬ (auxGraph P).Adj (.inr b) (.inr b') :=
  id

theorem auxGraph_isBipartiteWith :
    (auxGraph P).IsBipartiteWith {v | v.isLeft} {v | v.isRight} where
  disjoint := by simp [Set.disjoint_iff_forall_ne]
  mem_of_adj := by rintro (a | b) (a' | b') <;> simp

theorem auxGraph_isBipartite : (auxGraph P).IsBipartite :=
  (auxGraph_isBipartiteWith P).isBipartite

/-- The unordered, tagged endpoint pair of a route, as an edge of the auxiliary graph. -/
def routeEdge (p : P) : (auxGraph P).edgeSet :=
  ⟨s(.inl ⟨p.val (leftIx k), left_mem_srcs p.property⟩,
     .inr ⟨p.val (rightIx k), right_mem_tgts p.property⟩), ⟨p.val, p.property, rfl, rfl⟩⟩

@[simp] theorem routeEdge_eq_cross_iff (p : P) (a : srcs P) (b : tgts P) :
    (routeEdge P p).val = s(.inl a, .inr b) ↔
      p.val (leftIx k) = a.val ∧ p.val (rightIx k) = b.val := by
  simp [routeEdge, Subtype.ext_iff]

theorem routeEdge_surjective : Function.Surjective (routeEdge P) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : (auxGraph P).Adj u v := he
    rcases u with a | b <;> rcases v with a' | b'
    · exact (auxGraph_not_adj_inl_inl P a a' hadj).elim
    · obtain ⟨p, hp, hl, hr⟩ := (auxGraph_adj_inl_inr P a b').mp hadj
      exact ⟨⟨p, hp⟩, Subtype.ext ((routeEdge_eq_cross_iff P _ _ _).mpr ⟨hl, hr⟩)⟩
    · obtain ⟨p, hp, hl, hr⟩ := (auxGraph_adj_inr_inl P b a').mp hadj
      exact ⟨⟨p, hp⟩,
        Subtype.ext (((routeEdge_eq_cross_iff P _ _ _).mpr ⟨hl, hr⟩).trans Sym2.eq_swap)⟩
    · exact (auxGraph_not_adj_inr_inr P b b' hadj).elim

variable {P} {G : SimpleGraph V} {z w : V}
namespace PackedRoutes

variable (h : PackedRoutes G k z w P)
include h

/-- Adjacency recovers the unique route with these ordered endpoint labels. -/
theorem existsUnique_route {a : srcs P} {b : tgts P} (hab : (auxGraph P).Adj (.inl a) (.inr b)) :
    ∃! p : Seq V (k+2), p ∈ P ∧ p (leftIx k) = a.val ∧ p (rightIx k) = b.val := by
  obtain ⟨p, hp, hl, hr⟩ := (auxGraph_adj_inl_inr P a b).mp hab
  refine ⟨p, ⟨hp, hl, hr⟩, ?_⟩
  rintro q ⟨hq, hl', hr'⟩
  exact h.pair hq hp (Prod.ext (hl'.trans hl.symm) (hr'.trans hr.symm))

theorem routeEdge_injective : Function.Injective (routeEdge P) := by
  intro p q he
  apply Subtype.ext
  apply h.pair p.property q.property
  have hval := congrArg Subtype.val he
  simpa [routeEdge, Sym2.eq_iff, Subtype.ext_iff] using hval

/-- The route represented by an arbitrary edge is obtained by applying the inverse. -/
noncomputable def routeEdgeEquiv : ↥P ≃ (auxGraph P).edgeSet :=
  Equiv.ofBijective (routeEdge P) ⟨h.routeEdge_injective, routeEdge_surjective P⟩

@[simp] theorem routeEdgeEquiv_apply (p : P) : h.routeEdgeEquiv p = routeEdge P p := rfl

/-- Each edge in the finite edge set has exactly one representative in the route family. -/
theorem existsUnique_routeEdge {e : Sym2 (AuxVertex P)} (he : e ∈ (auxGraph P).edgeFinset) :
    ∃! p : P, (routeEdge P p).val = e := by
  obtain ⟨p, hp⟩ := routeEdge_surjective P ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
  refine ⟨p, congrArg Subtype.val hp, ?_⟩
  exact fun q hq => h.routeEdge_injective ((Subtype.ext hq).trans hp.symm)

theorem card_auxGraph_edgeFinset : (auxGraph P).edgeFinset.card = P.card := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr h.routeEdgeEquiv, Fintype.card_coe]

/- The two parts in the host graph. -/

/-- A left endpoint is the neighbor immediately following `z` on its route. -/
theorem adj_srcs {a : V} (ha : a ∈ srcs P) : G.Adj z a := by
  obtain ⟨p, hp, rfl⟩ := mem_srcs.mp ha
  rw [← (h.ends p hp).1]
  exact h.walking p hp (0 : Fin (k+2))

/-- A right endpoint is the neighbor immediately preceding `w` on its route. -/
theorem adj_tgts {b : V} (hb : b ∈ tgts P) : G.Adj w b := by
  obtain ⟨p, hp, rfl⟩ := mem_tgts.mp hb
  rw [← (h.ends p hp).2]
  exact (h.walking p hp (Fin.last (k+1))).symm

theorem srcs_subset_neighborFinset [Fintype (G.neighborSet z)] : srcs P ⊆ G.neighborFinset z :=
  fun a ha => (G.mem_neighborFinset z a).mpr (h.adj_srcs ha)

theorem tgts_subset_neighborFinset [Fintype (G.neighborSet w)] : tgts P ⊆ G.neighborFinset w :=
  fun b hb => (G.mem_neighborFinset w b).mpr (h.adj_tgts hb)

theorem card_srcs_le_degree [Fintype (G.neighborSet z)] : (srcs P).card ≤ G.degree z :=
  Finset.card_le_card h.srcs_subset_neighborFinset

theorem card_tgts_le_degree [Fintype (G.neighborSet w)] : (tgts P).card ≤ G.degree w :=
  Finset.card_le_card h.tgts_subset_neighborFinset

theorem card_supports_le [G.LocallyFinite] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) :
    (srcs P).card ≤ D ∧ (tgts P).card ≤ D :=
  ⟨h.card_srcs_le_degree.trans (hD z), h.card_tgts_le_degree.trans (hD w)⟩

theorem card_auxVertex_le [G.LocallyFinite] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) :
    Fintype.card (AuxVertex P) ≤ 2 * D := by
  obtain ⟨hs, ht⟩ := h.card_supports_le hD
  rw [card_auxVertex]
  omega

/- Separation of used labels. -/

theorem injective_of_mem {p : Seq V (k+2)} (hp : p ∈ P) : Function.Injective p :=
  fun i j => h.roles p hp p hp i j

/-- A used interior value specifies both its position and its whole route. -/
theorem interior_eq_iff {p q : Seq V (k+2)} (hp : p ∈ P) (hq : q ∈ P) {i j : Fin (k+2+1)}
    (hi : 2 ≤ i.val) (hik : i.val ≤ k) : p i = q j ↔ p = q ∧ i = j := by
  constructor
  · intro he
    have hij := h.roles p hp q hq i j he
    subst j
    exact ⟨h.inner i hi hik hp hq he, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem anchors_ne (hne : P.Nonempty) : z ≠ w := by
  obtain ⟨p, hp⟩ := hne
  rw [← (h.ends p hp).1, ← (h.ends p hp).2]
  exact (h.injective_of_mem hp).ne (Fin.ne_of_val_ne (by change 0 ≠ k+2; omega))

theorem ne_anchors {p : Seq V (k+2)} (hp : p ∈ P) {i : Fin (k+2+1)} (h₀ : i ≠ 0)
    (hlast : i ≠ Fin.last (k+2)) : p i ≠ z ∧ p i ≠ w := by
  rw [← (h.ends p hp).1, ← (h.ends p hp).2]
  exact ⟨(h.injective_of_mem hp).ne h₀, (h.injective_of_mem hp).ne hlast⟩

theorem ne_anchors_of_mem_srcs {a : V} (ha : a ∈ srcs P) : a ≠ z ∧ a ≠ w := by
  obtain ⟨p, hp, rfl⟩ := mem_srcs.mp ha
  exact h.ne_anchors hp (Fin.ne_of_val_ne Nat.one_ne_zero)
    (Fin.ne_of_val_ne (by change 1 ≠ k+2; omega))

theorem ne_anchors_of_mem_tgts {b : V} (hb : b ∈ tgts P) : b ≠ z ∧ b ≠ w := by
  obtain ⟨p, hp, rfl⟩ := mem_tgts.mp hb
  exact h.ne_anchors hp (Fin.ne_of_val_ne (by change k+1 ≠ 0; omega))
    (Fin.ne_of_val_ne (by change k+1 ≠ k+2; omega))

theorem anchors_notMem_srcs : z ∉ srcs P ∧ w ∉ srcs P :=
  ⟨fun hz => (h.ne_anchors_of_mem_srcs hz).1 rfl, fun hw => (h.ne_anchors_of_mem_srcs hw).2 rfl⟩

theorem anchors_notMem_tgts : z ∉ tgts P ∧ w ∉ tgts P :=
  ⟨fun hz => (h.ne_anchors_of_mem_tgts hz).1 rfl, fun hw => (h.ne_anchors_of_mem_tgts hw).2 rfl⟩

theorem notMem_srcs_of_ne_leftIx {p : Seq V (k+2)} (hp : p ∈ P) {i : Fin (k+2+1)}
    (hi : i ≠ leftIx k) : p i ∉ srcs P := by
  intro ha
  obtain ⟨q, hq, hqv⟩ := mem_srcs.mp ha
  exact hi (h.roles p hp q hq i _ hqv.symm)

theorem notMem_tgts_of_ne_rightIx {p : Seq V (k+2)} (hp : p ∈ P) {i : Fin (k+2+1)}
    (hi : i ≠ rightIx k) : p i ∉ tgts P := by
  intro hb
  obtain ⟨q, hq, hqv⟩ := mem_tgts.mp hb
  exact hi (h.roles p hp q hq i _ hqv.symm)

theorem disjoint_srcs_tgts (hk : 1 ≤ k) : Disjoint (srcs P) (tgts P) := by
  apply Finset.disjoint_left.mpr
  intro a ha
  obtain ⟨p, hp, rfl⟩ := mem_srcs.mp ha
  exact h.notMem_tgts_of_ne_rightIx hp (Fin.ne_of_val_ne (by change 1 ≠ k+1; omega))

/-- Forgetting the part tag embeds the auxiliary vertices into the original label type.
The hypothesis `1 ≤ k` is needed because for `k = 0` the two roles coincide. -/
def auxEmbedding (hk : 1 ≤ k) : AuxVertex P ↪ V where
  toFun := Sum.elim Subtype.val Subtype.val
  inj' := Subtype.val_injective.sumElim Subtype.val_injective fun a b =>
    Finset.disjoint_iff_ne.mp (h.disjoint_srcs_tgts hk) a.val a.property b.val b.property

@[simp] theorem auxEmbedding_inl (hk : 1 ≤ k) (a : srcs P) :
    h.auxEmbedding hk (.inl a) = a.val := rfl

@[simp] theorem auxEmbedding_inr (hk : 1 ≤ k) (b : tgts P) :
    h.auxEmbedding hk (.inr b) = b.val := rfl

theorem auxEmbedding_ne_anchors (hk : 1 ≤ k) (v : AuxVertex P) :
    h.auxEmbedding hk v ≠ z ∧ h.auxEmbedding hk v ≠ w := by
  cases v with
  | inl a => exact h.ne_anchors_of_mem_srcs a.property
  | inr b => exact h.ne_anchors_of_mem_tgts b.property

end PackedRoutes
end Erdos571.Anchor
