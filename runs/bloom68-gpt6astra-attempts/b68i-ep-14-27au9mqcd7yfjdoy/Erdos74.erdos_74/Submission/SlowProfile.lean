import Submission.RadiusCertificate
import Submission.CollarColoring

/-!
# A divergent slow profile forcing four-colorability

This file is independent of the original profile specification. Its hypothesis
only concerns finite graphs admitting an injective homomorphism into the given
graph. Bounded-radius certificates turn that hypothesis into the local binary
colorings required by the collar theorem.

All scales are natural numbers. The profile is the least index whose explicit
certificate threshold reaches the given order; no logarithms are needed.
-/

namespace Erdos74Aux

universe u

open SimpleGraph Filter

/-- The exact threshold for a vertex deletion set in the collar theorem. -/
def vertexScale (b : ℕ) : ℕ := 100 * (b + 1) * 8 ^ b

/-- An edge deletion budget of `k + 1` has at most `2 * (k + 1)` endpoints. -/
def radiusScale (k : ℕ) : ℕ := vertexScale (2 * (k + 1))

/-- The order threshold used to define the inverse slow profile. -/
def profileThreshold (k : ℕ) : ℕ :=
  k + radiusCertificateBound (radiusScale k) k

theorem vertexScale_mono : Monotone vertexScale := by
  intro b b' h
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 100 (Nat.add_le_add_right h 1))
    (Nat.pow_le_pow_right (by omega) h)

theorem radiusScale_mono : Monotone radiusScale := by
  intro k k' h
  exact vertexScale_mono (by omega)

theorem profileThreshold_mono : Monotone profileThreshold := by
  intro k k' h
  exact Nat.add_le_add h (radiusCertificateBound_mono (radiusScale_mono h) h)

theorem le_profileThreshold (k : ℕ) : k ≤ profileThreshold k :=
  Nat.le_add_right _ _

private theorem exists_profileThreshold (n : ℕ) : ∃ k, n ≤ profileThreshold k :=
  ⟨n, le_profileThreshold n⟩

/-- The least certificate index whose order threshold reaches `n`. -/
noncomputable def slowProfile (n : ℕ) : ℕ := Nat.find (exists_profileThreshold n)

theorem le_profileThreshold_slowProfile (n : ℕ) :
    n ≤ profileThreshold (slowProfile n) := Nat.find_spec (exists_profileThreshold n)

/-- A small certificate is assigned a budget no larger than its index. -/
theorem slowProfile_le_of_le {n k : ℕ} (h : n ≤ profileThreshold k) :
    slowProfile n ≤ k := Nat.find_min' (exists_profileThreshold n) h

theorem slowProfile_mono : Monotone slowProfile := by
  intro n m h
  exact slowProfile_le_of_le (h.trans (le_profileThreshold_slowProfile m))

theorem lt_slowProfile_of_lt {k n : ℕ} (h : profileThreshold k < n) :
    k < slowProfile n := by
  by_contra hnot
  have hle := profileThreshold_mono (Nat.le_of_not_gt hnot)
  have hn := le_profileThreshold_slowProfile n
  omega

/-- The concrete slow profile diverges to infinity. -/
theorem slowProfile_tendsto_atTop : Tendsto slowProfile atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun k => ⟨profileThreshold k + 1, ?_⟩
  intro n hn
  exact (lt_slowProfile_of_lt (by omega)).le

variable {V : Type u}

/-- The specification-free hypothesis needed for the slow-profile theorem.
Only finite graphs in the ambient vertex universe are quantified over. -/
def SlowProfileBudget (G : SimpleGraph V) : Prop :=
  ∀ {W : Type u} [Finite W] (H : SimpleGraph W) (φ : H →g G),
    Function.Injective φ → EdgeBudget H (slowProfile (Nat.card W))

/-- Increasing the number of permitted edge deletions preserves the budget. -/
theorem EdgeBudget.mono {G : SimpleGraph V} {k l : ℕ}
    (h : EdgeBudget G k) (hkl : k ≤ l) : EdgeBudget G l := by
  obtain ⟨D, hD, hG⟩ := h
  exact ⟨D, hD.trans hkl, hG⟩

/-- A finite graph admits some edge deletion budget: delete every edge. -/
theorem exists_edgeBudget [Finite V] (G : SimpleGraph V) : ∃ b, EdgeBudget G b := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  refine ⟨G.edgeFinset.card, G.edgeFinset, le_rfl, ?_⟩
  rw [SimpleGraph.coe_edgeFinset, SimpleGraph.deleteEdges_edgeSet, sdiff_self]
  exact ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) (by simp)⟩

/-- Shortest root walks stay in the closed distance ball and lift to its
induced graph, with the same length. -/
theorem closedBall_walk_bound (H : SimpleGraph V) (hH : H.Connected)
    (v : V) (R : ℕ) :
    ∀ w : {w | H.dist v w ≤ R},
      ∃ p : (H.induce {w | H.dist v w ≤ R}).Walk ⟨v, by simp⟩ w,
        p.length ≤ R := by
  classical
  intro w
  obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist v w
  have hs : ∀ z ∈ p.support, z ∈ {w | H.dist v w ≤ R} := by
    intro z hz
    exact (H.dist_le (p.takeUntil z hz)).trans
      ((p.length_takeUntil_le_length hz).trans (hp.le.trans w.property))
  refine ⟨p.induce _ hs, ?_⟩
  have hlen := congrArg SimpleGraph.Walk.length (p.map_induce hs)
  rw [SimpleGraph.Walk.length_map] at hlen
  exact hlen.le.trans (hp.le.trans w.property)

/-- Any ball whose radius is at most the `k`th radius scale satisfies budget
`k`. Otherwise its bounded certificate contradicts the universal slow budget.
The ambient connected graph itself need not be finite. -/
theorem edgeBudget_closedBall_of_radius_le (G : SimpleGraph V)
    (hbudget : SlowProfileBudget G) {W : Type u} (H : SimpleGraph W)
    (φ : H →g G) (hφ : Function.Injective φ) (hH : H.Connected)
    (v : W) (R k : ℕ) (hR : R ≤ radiusScale k) :
    EdgeBudget (H.induce {w | H.dist v w ≤ R}) k := by
  classical
  let X : Set W := {w | H.dist v w ≤ R}
  by_contra hnot
  obtain ⟨T, hT, hbad⟩ := bounded_radius_edge_certificate (H.induce X)
    ⟨v, by simp [X]⟩ R k (closedBall_walk_bound H hH v R) hnot
  let J := (H.induce X).induce (T : Set X)
  let ψ : J →g G := φ.comp ((SimpleGraph.Embedding.induce X).toHom.comp
    (SimpleGraph.Embedding.induce (T : Set X)).toHom)
  have hψ : Function.Injective ψ :=
    hφ.comp (Subtype.val_injective.comp Subtype.val_injective)
  have horder : Nat.card (T : Set X) ≤ profileThreshold k := by
    calc
      Nat.card (T : Set X) = T.card := by simp
      _ ≤ radiusCertificateBound R k := hT
      _ ≤ radiusCertificateBound (radiusScale k) k :=
        radiusCertificateBound_mono hR le_rfl
      _ ≤ profileThreshold k := Nat.le_add_left _ _
  exact hbad ((hbudget J ψ hψ).mono (slowProfile_le_of_le horder))

/-- Replacing deleted edges by all their endpoints leaves a local binary
coloring. The coloring is extended arbitrarily off the induced vertex set. -/
theorem local_binary_coloring_of_edgeBudget (H : SimpleGraph V) (X : Set V)
    {b : ℕ} (hb : EdgeBudget (H.induce X) b) :
    ∃ (S : Finset V) (c : V → Fin 2), S.card ≤ 2 * b ∧
      ∀ x y, H.Adj x y → x ∈ X → y ∈ X → x ∉ S → y ∉ S → c x ≠ c y := by
  classical
  obtain ⟨D, hD, ⟨C⟩⟩ := hb
  let T : Finset X := D.biUnion Sym2.toFinset
  let S : Finset V := T.image Subtype.val
  let c : V → Fin 2 := fun x => if hx : x ∈ X then C ⟨x, hx⟩ else 0
  have hT : T.card ≤ D.card * 2 := by
    apply Finset.card_biUnion_le_card_mul
    intro e _
    rw [Sym2.card_toFinset]
    split_ifs <;> omega
  have hS : S.card ≤ 2 * b := by
    have himage : S.card ≤ T.card := Finset.card_image_le
    omega
  refine ⟨S, c, hS, ?_⟩
  intro x y hxy hx hy hxs _
  have hadj : ((H.induce X).deleteEdges (D : Set (Sym2 X))).Adj
      ⟨x, hx⟩ ⟨y, hy⟩ := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy, ?_⟩
    intro he
    apply hxs
    exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_biUnion.mpr
      ⟨s(⟨x, hx⟩, ⟨y, hy⟩), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩, rfl⟩
  simpa only [c, dif_pos hx, dif_pos hy] using C.valid hadj

/-- The minimum edge budget of a finite closed ball is either zero, or its
endpoint deletion set satisfies exactly the collar threshold. -/
theorem local_deletion_of_slowProfile (G : SimpleGraph V)
    (hbudget : SlowProfileBudget G) {W : Type u} [Finite W] (H : SimpleGraph W)
    (φ : H →g G) (hφ : Function.Injective φ) (hH : H.Connected) :
    ∀ v R, 1 ≤ R → ∃ (S : Finset W) (c : W → Fin 2),
      (∀ x y, H.Adj x y → H.dist v x ≤ R → H.dist v y ≤ R →
        x ∉ S → y ∉ S → c x ≠ c y) ∧
      (S = ∅ ∨ 100 * (S.card + 1) * 8 ^ S.card ≤ R) := by
  classical
  intro v R _
  let X : Set W := {w | H.dist v w ≤ R}
  have hex := exists_edgeBudget (H.induce X)
  let b := Nat.find hex
  have hb : EdgeBudget (H.induce X) b := Nat.find_spec hex
  obtain ⟨S, c, hS, hc⟩ := local_binary_coloring_of_edgeBudget H X hb
  refine ⟨S, c, hc, ?_⟩
  cases hb0 : b with
  | zero =>
    left
    apply Finset.card_eq_zero.mp
    omega
  | succ k =>
    right
    have hnot : ¬ EdgeBudget (H.induce X) k := Nat.find_min hex (by
      change k < b
      omega)
    have hR : radiusScale k ≤ R := by
      by_contra hlt
      exact hnot (edgeBudget_closedBall_of_radius_le G hbudget H φ hφ hH v R k
        (by omega))
    calc
      100 * (S.card + 1) * 8 ^ S.card = vertexScale S.card := rfl
      _ ≤ vertexScale (2 * b) := vertexScale_mono hS
      _ = radiusScale k := by simp [radiusScale, hb0]
      _ ≤ R := hR

/-- A finite connected graph injectively homomorphing into a graph with the
universal slow-profile budget is four-colorable. -/
theorem finite_connected_colorable_four_of_slowProfile (G : SimpleGraph V)
    (hbudget : SlowProfileBudget G) {W : Type u} [Finite W] (H : SimpleGraph W)
    (φ : H →g G) (hφ : Function.Injective φ) (hH : H.Connected) :
    H.Colorable 4 := by
  exact colorable_four_of_local_bipartite_deletion H H.dist
    (fun _ => SimpleGraph.dist_self) (fun _ _ => SimpleGraph.dist_comm)
    (fun _ _ _ => hH.dist_triangle)
    (fun _ _ hxy => (SimpleGraph.dist_eq_one_iff_adj.mpr hxy).le)
    (local_deletion_of_slowProfile G hbudget H φ hφ hH)

/-- Apply the connected result componentwise to an arbitrary finite graph. -/
theorem finite_colorable_four_of_slowProfile (G : SimpleGraph V)
    (hbudget : SlowProfileBudget G) {W : Type u} [Finite W] (H : SimpleGraph W)
    (φ : H →g G) (hφ : Function.Injective φ) : H.Colorable 4 := by
  apply SimpleGraph.colorable_iff_forall_connectedComponent.mpr
  intro C
  exact finite_connected_colorable_four_of_slowProfile G hbudget C.toSimpleGraph
    (φ.comp C.toSimpleGraph_hom) (hφ.comp Subtype.val_injective) C.connected_toSimpleGraph

/-- **Universal slow-profile theorem.** If every finite graph admitting an
injective homomorphism into `G` satisfies the concrete slow edge budget at its
own order, then `G` is four-colorable. There is no finiteness or connectedness
assumption on `G`, and no dependency on the original profile specification. -/
theorem colorable_four_of_slowProfile (G : SimpleGraph V)
    (hbudget : ∀ {W : Type u} [Finite W] (H : SimpleGraph W) (φ : H →g G),
      Function.Injective φ → EdgeBudget H (slowProfile (Nat.card W))) :
    G.Colorable 4 := by
  classical
  apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    (F := SimpleGraph.completeGraph (Fin 4))
  intro A hA
  let : Finite A.verts := hA.to_subtype
  exact (finite_colorable_four_of_slowProfile G hbudget A.coe A.hom
    SimpleGraph.Subgraph.hom_injective).some

end Erdos74Aux
