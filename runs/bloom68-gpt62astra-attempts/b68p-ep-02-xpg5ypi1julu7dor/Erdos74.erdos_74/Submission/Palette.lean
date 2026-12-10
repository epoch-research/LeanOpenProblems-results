import Submission.Local

/-! # A finite palette for a graph with bipartite layers -/

namespace Erdos74Aux

open SimpleGraph

/-- On the union, use a layer's parity together with its local two-coloring. -/
private lemma coloring_on_layers {V : Type*} (G : SimpleGraph V) (B : ℕ → Set V)
    (h0 : B 0 = ∅) (hm : Monotone B)
    (hn : ∀ i, ∀ ⦃x y⦄, x ∈ B i → G.Adj x y → y ∈ B (i + 1))
    (hl : ∀ i, BipOn G (B (i + 1) \ B i)) :
    Nonempty ((G.induce (⋃ i, B i)).Coloring (Fin 2 × Fin 2)) := by
  classical
  let U : Set V := ⋃ i, B i
  have layer (x : U) : ∃ i, x.1 ∈ B (i + 1) \ B i := by
    have hx := Set.mem_iUnion.mp x.2
    have hmem := Nat.find_spec hx
    cases e : Nat.find hx with
    | zero => simp [e, h0] at hmem
    | succ i => exact ⟨i, e ▸ hmem, Nat.find_min hx (by omega)⟩
  choose level hlevel using layer
  choose c hc using hl
  -- An edge can advance by at most one layer in either direction.
  have step {x y : U} (e : G.Adj x.1 y.1) : level y ≤ level x + 1 := by
    by_contra! hfar
    exact (hlevel y).2 (hm hfar (hn _ (hlevel x).1 e))
  let parity (x : U) : Fin 2 := ⟨level x % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨Coloring.mk (fun x ↦ (parity x, c (level x) x.1)) ?_⟩
  intro x y e heq
  change G.Adj x.1 y.1 at e
  have hxy := step (x := x) (y := y) e
  have hyx := step (x := y) (y := x) e.symm
  have hpar : level x % 2 = level y % 2 :=
    congrArg (fun p : Fin 2 × Fin 2 ↦ p.1.val) heq
  have same : level x = level y := by omega
  have hcol : c (level x) x.1 = c (level y) y.1 := congrArg Prod.snd heq
  rw [same] at hcol
  exact hc (level y) (same ▸ hlevel x) (hlevel y) e hcol

/-- If every layer and every finite subset outside the layers is bipartite, the graph
has finite chromatic number. -/
theorem colorable_of_layers {V : Type*} (G : SimpleGraph V) (B : ℕ → Set V)
    (h0 : B 0 = ∅) (hm : Monotone B)
    (hn : ∀ i, ∀ ⦃x y⦄, x ∈ B i → G.Adj x y → y ∈ B (i + 1))
    (hl : ∀ i, BipOn G (B (i + 1) \ B i))
    (hout : ∀ X : Finset V, (X : Set V) ⊆ (⋃ i, B i)ᶜ → BipOn G (X : Set V)) :
    G.chromaticNumber ≠ ⊤ := by
  classical
  let U : Set V := ⋃ i, B i
  obtain ⟨inside⟩ := coloring_on_layers G B h0 hm hn hl
  have closed {x y : V} (hx : x ∈ U) (e : G.Adj x y) : y ∈ U := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i + 1, hn i hi e⟩
  have finiteColor (H : G.Subgraph) (hH : H.verts.Finite) :
      Nonempty (H.coe.Coloring (Fin 2 × Fin 2)) := by
    have hD : (H.verts \ U).Finite := hH.subset fun _ h ↦ h.1
    obtain ⟨outside, ho⟩ := hout hD.toFinset (fun _ hv ↦ (hD.mem_toFinset.mp hv).2)
    refine ⟨Coloring.mk (fun x ↦ if hx : x.1 ∈ U then inside ⟨x.1, hx⟩
      else (0, outside x.1)) ?_⟩
    intro x y hxy
    have e : G.Adj x.1 y.1 := H.adj_sub hxy
    by_cases hx : x.1 ∈ U
    · have hy := closed hx e
      simp only [dif_pos hx, dif_pos hy]
      exact inside.valid e
    · have hy : y.1 ∉ U := fun hy ↦ hx (closed hy e.symm)
      simp only [dif_neg hx, dif_neg hy]
      intro heq
      exact ho (hD.mem_toFinset.mpr ⟨x.2, hx⟩) (hD.mem_toFinset.mpr ⟨y.2, hy⟩) e
        (congrArg Prod.snd heq)
  have h : Nonempty (G.Coloring (Fin 2 × Fin 2)) :=
    nonempty_hom_of_forall_finite_subgraph_hom fun H hH ↦ (finiteColor H hH).some
  exact chromaticNumber_ne_top_iff_exists.mpr ⟨_, h.some.colorable⟩

end Erdos74Aux
