import FormalConjecturesUtil
import Submission.ExtremalBasic

/-!
# Rooted Bipartite Graphs, Balancedness, and Rooted Blow-ups

Shared definitions and lemmas for `Submission.Densification`, `Submission.BukhConlon`,
and `Submission.UpperBound`:
- `RootedGraph`: finite simple graph `G` with a distinguished subset `roots`,
- `incEdges` and `IsBalanced`: Bukh–Conlon balancedness (`b * |S| ≤ a * e_S` for nonempty
  `S ⊆ V \ R`),
- `blowup t`: rooted blow-up `F^t` obtained by taking `t` copies of `F` identified along `roots`,
- `copy_blowup_of_extensions`: constructing a `Copy (F.blowup t) H` from a root injection and `t`
  pairwise disjoint non-root extensions,
- `extremalNumber_congr` and `exists_fin_graph_eq_extremalNumber`: transferring `SimpleGraph W`
  to `SimpleGraph (Fin q)`.
-/

open Filter SimpleGraph Finset

namespace Erdos571

/-- Isomorphic graphs have identical extremal numbers for all `n`. -/
theorem extremalNumber_congr {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (he : ∀ u v : W₁, H₁.Adj u v ↔ H₂.Adj (e u) (e v)) (n : ℕ) :
    extremalNumber n H₁ = extremalNumber n H₂ := by
  let copyTo : ∀ (G : SimpleGraph (Fin n)), Copy H₁ G → Copy H₂ G := fun G f ↦
    ⟨⟨fun w₂ ↦ f (e.symm w₂), by
        intro x y hxy
        apply f.toHom.map_adj
        rw [he, e.apply_symm_apply, e.apply_symm_apply]
        exact hxy⟩,
      f.injective.comp e.symm.injective⟩
  let copyFrom : ∀ (G : SimpleGraph (Fin n)), Copy H₂ G → Copy H₁ G := fun G g ↦
    ⟨⟨fun w₁ ↦ g (e w₁), by
        intro x y hxy
        apply g.toHom.map_adj
        exact (he x y).mp hxy⟩,
      g.injective.comp e.injective⟩
  open scoped Classical in
  apply le_antisymm
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hG_free
    have hG_free' : H₂.Free G := fun ⟨g⟩ ↦ hG_free ⟨copyFrom G g⟩
    simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hG_free'
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hG_free
    have hG_free' : H₁.Free G := fun ⟨f⟩ ↦ hG_free ⟨copyTo G f⟩
    simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hG_free'

/-- Any finite bipartite graph `H` on `W` is isomorphic to a bipartite graph on `Fin q` with
identical extremal numbers. -/
theorem exists_fin_graph_eq_extremalNumber {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hBip : H.IsBipartite) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      ∀ n : ℕ, extremalNumber n G = extremalNumber n H := by
  open scoped Classical in
  let q : ℕ := Fintype.card W
  let e : Fin q ≃ W := (Fintype.equivFin W).symm
  let G : SimpleGraph (Fin q) := H.comap e
  have hG_bip : G.IsBipartite := by
    rcases hBip with ⟨f⟩
    exact ⟨f.comp ⟨e, fun {_ _} h ↦ h⟩⟩
  refine ⟨q, G, hG_bip, fun n ↦ ?_⟩
  exact extremalNumber_congr e G H (fun _ _ ↦ Iff.rfl) n

/-- A finite simple graph `G` equipped with a set of root vertices `roots`. -/
structure RootedGraph where
  /-- Underlying vertex type. -/
  V : Type
  [instFintype : Fintype V]
  [instDecidableEq : DecidableEq V]
  /-- Underlying simple graph. -/
  G : SimpleGraph V
  [instDecidableAdj : DecidableRel G.Adj]
  /-- Set of root vertices `R ⊆ V`. -/
  roots : Finset V

attribute [instance] RootedGraph.instFintype RootedGraph.instDecidableEq
  RootedGraph.instDecidableAdj

namespace RootedGraph

/-- Non-root vertices `V \ R`. -/
def nonRoots (F : RootedGraph) : Finset F.V :=
  Finset.univ \ F.roots

@[simp]
theorem mem_nonRoots {F : RootedGraph} {v : F.V} :
    v ∈ F.nonRoots ↔ v ∉ F.roots := by
  simp [nonRoots]

/-- Number of non-root vertices `a = |V \ R|`. -/
def numNonRoots (F : RootedGraph) : ℕ :=
  F.nonRoots.card

/-- Number of edges `b = |E(F)|`. -/
def numEdges (F : RootedGraph) : ℕ :=
  F.G.edgeFinset.card

/-- Edges of `F.G` incident with at least one vertex in `S` (`e_S` in Bukh–Conlon). -/
def incEdges (F : RootedGraph) (S : Finset F.V) : Finset (Sym2 F.V) :=
  F.G.edgeFinset.filter (fun e ↦ ∃ v ∈ S, v ∈ e)

@[simp]
theorem mem_incEdges {F : RootedGraph} {S : Finset F.V} {e : Sym2 F.V} :
    e ∈ F.incEdges S ↔ e ∈ F.G.edgeFinset ∧ ∃ v ∈ S, v ∈ e :=
  Finset.mem_filter

/-- `roots` forms an independent set in `F.G`. -/
def IsRootIndep (F : RootedGraph) : Prop :=
  ∀ ⦃u v : F.V⦄, u ∈ F.roots → v ∈ F.roots → ¬ F.G.Adj u v

/-- Every edge of `F.G` is incident to `nonRoots` when `roots` is independent. -/
theorem incEdges_nonRoots_eq_edgeFinset {F : RootedGraph} (hIndep : F.IsRootIndep) :
    F.incEdges F.nonRoots = F.G.edgeFinset := by
  ext e
  simp only [mem_incEdges, mem_nonRoots, and_iff_left_iff_imp]
  intro he
  rcases e with ⟨u, v⟩
  have hadj : F.G.Adj u v := F.G.mem_edgeFinset.mp he
  by_cases hu : u ∈ F.roots
  · by_cases hv : v ∈ F.roots
    · exact False.elim (hIndep hu hv hadj)
    · exact ⟨v, hv, Sym2.mem_mk_right u v⟩
  · exact ⟨u, hu, Sym2.mem_mk_left u v⟩

/-- Bukh–Conlon balancedness: `a > 0`, `b > 0`, and `b * |S| ≤ a * e_S` for every nonempty
`S ⊆ V \ R`. -/
def IsBalanced (F : RootedGraph) : Prop :=
  0 < F.numNonRoots ∧ 0 < F.numEdges ∧
    ∀ S : Finset F.V, S.Nonempty → S ⊆ F.nonRoots →
      F.numEdges * S.card ≤ F.numNonRoots * (F.incEdges S).card

/-- Every vertex of `F.G` has at least one neighbor. -/
def HasNoIsolated (F : RootedGraph) : Prop :=
  ∀ v : F.V, ∃ w : F.V, F.G.Adj v w

/-- Vertex type of the `t`-fold rooted blow-up `F^t`. -/
abbrev BlowupVert (F : RootedGraph) (t : ℕ) : Type :=
  { r : F.V // r ∈ F.roots } ⊕ (Fin t × { u : F.V // u ∉ F.roots })

/-- Projection from `F^t` onto `F.V`. -/
def blowupProj (F : RootedGraph) (t : ℕ) : F.BlowupVert t → F.V
  | Sum.inl r => r.1
  | Sum.inr (_, u) => u.1

/-- Adjacency relation of the `t`-fold rooted blow-up `F^t`: `t` copies of `F` sharing `roots`. -/
def blowupAdj (F : RootedGraph) (t : ℕ) : F.BlowupVert t → F.BlowupVert t → Prop
  | Sum.inl r₁, Sum.inl r₂ => F.G.Adj r₁.1 r₂.1
  | Sum.inl r, Sum.inr (_, u) => F.G.Adj r.1 u.1
  | Sum.inr (_, u), Sum.inl r => F.G.Adj u.1 r.1
  | Sum.inr (i, u₁), Sum.inr (j, u₂) => i = j ∧ F.G.Adj u₁.1 u₂.1

instance instDecidableBlowupAdj (F : RootedGraph) (t : ℕ) :
    DecidableRel (F.blowupAdj t) := fun x y ↦
  match x, y with
  | Sum.inl r₁, Sum.inl r₂ => inferInstanceAs (Decidable (F.G.Adj r₁.1 r₂.1))
  | Sum.inl r, Sum.inr (_, u) => inferInstanceAs (Decidable (F.G.Adj r.1 u.1))
  | Sum.inr (_, u), Sum.inl r => inferInstanceAs (Decidable (F.G.Adj u.1 r.1))
  | Sum.inr (i, u₁), Sum.inr (j, u₂) =>
      inferInstanceAs (Decidable (i = j ∧ F.G.Adj u₁.1 u₂.1))

/-- The `t`-fold rooted blow-up `F^t` as a `SimpleGraph`. -/
def blowup (F : RootedGraph) (t : ℕ) : SimpleGraph (F.BlowupVert t) where
  Adj := F.blowupAdj t
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact F.G.loopless.irrefl _ h
    · exact F.G.loopless.irrefl _ h.2⟩

@[simp]
theorem blowup_adj_inl_inl {F : RootedGraph} {t : ℕ}
    (r₁ r₂ : { r : F.V // r ∈ F.roots }) :
    (F.blowup t).Adj (Sum.inl r₁) (Sum.inl r₂) ↔ F.G.Adj r₁.1 r₂.1 := Iff.rfl

@[simp]
theorem blowup_adj_inl_inr {F : RootedGraph} {t : ℕ}
    (r : { r : F.V // r ∈ F.roots }) (iu : Fin t × { u : F.V // u ∉ F.roots }) :
    (F.blowup t).Adj (Sum.inl r) (Sum.inr iu) ↔ F.G.Adj r.1 iu.2.1 := Iff.rfl

@[simp]
theorem blowup_adj_inr_inl {F : RootedGraph} {t : ℕ}
    (iu : Fin t × { u : F.V // u ∉ F.roots }) (r : { r : F.V // r ∈ F.roots }) :
    (F.blowup t).Adj (Sum.inr iu) (Sum.inl r) ↔ F.G.Adj iu.2.1 r.1 := Iff.rfl

@[simp]
theorem blowup_adj_inr_inr {F : RootedGraph} {t : ℕ}
    (iu ju : Fin t × { u : F.V // u ∉ F.roots }) :
    (F.blowup t).Adj (Sum.inr iu) (Sum.inr ju) ↔ iu.1 = ju.1 ∧ F.G.Adj iu.2.1 ju.2.1 := Iff.rfl

instance instDecidableAdjBlowup (F : RootedGraph) (t : ℕ) :
    DecidableRel (F.blowup t).Adj := fun x y ↦
  F.instDecidableBlowupAdj t x y

/-- Canonical graph homomorphism `F^t →g F.G`. -/
def blowupHom (F : RootedGraph) (t : ℕ) : F.blowup t →g F.G where
  toFun := F.blowupProj t
  map_rel' {x y} h := by
    cases x <;> cases y <;> simp only [blowup_adj_inl_inl, blowup_adj_inl_inr,
      blowup_adj_inr_inl, blowup_adj_inr_inr, blowupProj] at h ⊢
    · exact h
    · exact h
    · exact h
    · exact h.2

/-- If `F.G` is bipartite, then `F^t` is bipartite for every `t`. -/
theorem blowup_isBipartite (F : RootedGraph) (t : ℕ) (hBip : F.G.IsBipartite) :
    (F.blowup t).IsBipartite := by
  rcases hBip with ⟨c⟩
  exact ⟨c.comp (F.blowupHom t)⟩

/-- If `F` has no isolated vertices and `1 ≤ t`, then `F^t` has no isolated vertices. -/
theorem blowup_hasNoIsolated (F : RootedGraph) {t : ℕ} (ht : 1 ≤ t)
    (hNoIso : F.HasNoIsolated) :
    ∀ x : F.BlowupVert t, ∃ y : F.BlowupVert t, (F.blowup t).Adj x y := by
  let i0 : Fin t := ⟨0, ht⟩
  intro x
  cases x with
  | inl r =>
      obtain ⟨w, hw⟩ := hNoIso r.1
      by_cases hwr : w ∈ F.roots
      · exact ⟨Sum.inl ⟨w, hwr⟩, by simpa using hw⟩
      · exact ⟨Sum.inr (i0, ⟨w, hwr⟩), by simpa using hw⟩
  | inr iu =>
      obtain ⟨w, hw⟩ := hNoIso iu.2.1
      by_cases hwr : w ∈ F.roots
      · exact ⟨Sum.inl ⟨w, hwr⟩, by simpa using hw⟩
      · exact ⟨Sum.inr (iu.1, ⟨w, hwr⟩), by simpa using hw⟩

/-- Embedding `t` copies of `F` into `H` sharing an injective root map `σ` and having pairwise
disjoint non-root maps `τ i` (also disjoint from `σ`) yields a `Copy (F.blowup t) H`. -/
def copyBlowupOfExtensions (F : RootedGraph) (t : ℕ)
    {U : Type*} (H : SimpleGraph U)
    (σ : { r : F.V // r ∈ F.roots } → U)
    (τ : Fin t → { u : F.V // u ∉ F.roots } → U)
    (hσ_inj : Function.Injective σ)
    (hτ_inj : ∀ i : Fin t, Function.Injective (τ i))
    (h_disj_root : ∀ (i : Fin t) (r : { r : F.V // r ∈ F.roots })
      (u : { u : F.V // u ∉ F.roots }), σ r ≠ τ i u)
    (h_disj_copies : ∀ ⦃i j : Fin t⦄, i ≠ j →
      ∀ (u₁ u₂ : { u : F.V // u ∉ F.roots }), τ i u₁ ≠ τ j u₂)
    (h_adj_rr : ∀ (r₁ r₂ : { r : F.V // r ∈ F.roots }),
      F.G.Adj r₁.1 r₂.1 → H.Adj (σ r₁) (σ r₂))
    (h_adj_ru : ∀ (i : Fin t) (r : { r : F.V // r ∈ F.roots })
      (u : { u : F.V // u ∉ F.roots }),
      F.G.Adj r.1 u.1 → H.Adj (σ r) (τ i u))
    (h_adj_uu : ∀ (i : Fin t) (u₁ u₂ : { u : F.V // u ∉ F.roots }),
      F.G.Adj u₁.1 u₂.1 → H.Adj (τ i u₁) (τ i u₂)) :
    Copy (F.blowup t) H :=
  ⟨⟨fun x ↦ match x with
      | Sum.inl r => σ r
      | Sum.inr (i, u) => τ i u,
    by
      intro x y hxy
      cases x with
      | inl r₁ =>
          cases y with
          | inl r₂ =>
              rw [blowup_adj_inl_inl] at hxy
              exact h_adj_rr r₁ r₂ hxy
          | inr ju =>
              rw [blowup_adj_inl_inr] at hxy
              exact h_adj_ru ju.1 r₁ ju.2 hxy
      | inr iu =>
          cases y with
          | inl r₂ =>
              rw [blowup_adj_inr_inl] at hxy
              exact (h_adj_ru iu.1 r₂ iu.2 hxy.symm).symm
          | inr ju =>
              rw [blowup_adj_inr_inr] at hxy
              rcases hxy with ⟨hij, hadj⟩
              cases iu with | mk i u₁ =>
              cases ju with | mk j u₂ =>
              dsimp at hij hadj
              subst hij
              exact h_adj_uu i u₁ u₂ hadj⟩,
    by
      intro x y h_eq
      cases x with
      | inl r₁ =>
          cases y with
          | inl r₂ => exact congrArg Sum.inl (hσ_inj h_eq)
          | inr ju => exact False.elim (h_disj_root ju.1 r₁ ju.2 h_eq)
      | inr iu =>
          cases y with
          | inl r₂ => exact False.elim (h_disj_root iu.1 r₂ iu.2 h_eq.symm)
          | inr ju =>
              by_cases hij : iu.1 = ju.1
              · cases iu with | mk i u₁ =>
                cases ju with | mk j u₂ =>
                dsimp at hij h_eq
                subst hij
                exact congrArg (fun u ↦ Sum.inr (i, u)) (hτ_inj i h_eq)
              · exact False.elim (h_disj_copies hij iu.2 ju.2 h_eq)⟩

end RootedGraph

end Erdos571
