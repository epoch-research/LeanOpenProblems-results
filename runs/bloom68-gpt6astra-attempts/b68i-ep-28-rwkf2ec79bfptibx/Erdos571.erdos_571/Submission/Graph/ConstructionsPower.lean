import Submission.Graph.Core

/-! Elementary operations on rooted powers. All containments in this file are ordinary
(noninduced) graph copies. -/
namespace Erdos571Proof
namespace RootedGraph

open SimpleGraph

/-- The specified coloring on a power, inherited from the original graph. -/
def powerColoring (F : RootedGraph) (t : ℕ) : (F.power t).Coloring (Fin 2) :=
  .mk (fun x => F.coloring (F.project x)) (fun h => F.coloring.valid h.1)

/-- A single labelled copy inside a rooted power. -/
def powerLift (F : RootedGraph) {t : ℕ} (i : Fin t) : F.graph.Copy (F.power t) where
  toHom :=
    { toFun := Sum.map id (fun u => (i, u))
      map_rel' := by
        intro x y h
        refine ⟨?_, ?_⟩
        · cases x <;> cases y <;> simpa [project, Sum.map] using h
        · cases x <;> cases y <;> simp [Sum.map, compatible] }
  injective' := by
    intro x y h
    cases x <;> cases y <;> simp_all [Sum.map]

@[simp] theorem powerLift_root (F : RootedGraph) {t : ℕ} (i : Fin t) (r : Fin F.roots) :
    F.powerLift i (.inl r) = .inl r := rfl

@[simp] theorem powerLift_nonroot (F : RootedGraph) {t : ℕ} (i : Fin t)
    (u : Fin F.nonroots) : F.powerLift i (.inr u) = .inr (i, u) := rfl

/-- Every power edge lies inside one of the labelled copies. Root independence
rules out edges with no copy tag at either endpoint. -/
theorem power_adj_exists_lift (F : RootedGraph) {t : ℕ} {x y : F.PowerVertex t}
    (h : (F.power t).Adj x y) :
    ∃ (i : Fin t) (u v : F.Vertex), F.graph.Adj u v ∧
      F.powerLift i u = x ∧ F.powerLift i v = y := by
  cases x with
  | inl r =>
    cases y with
    | inl s => exact (F.independent r s h.1).elim
    | inr p => exact ⟨p.1, .inl r, .inr p.2, h.1, rfl, rfl⟩
  | inr p =>
    cases y with
    | inl r => exact ⟨p.1, .inr p.2, .inl r, h.1, rfl, rfl⟩
    | inr q =>
      refine ⟨p.1, .inr p.2, .inr q.2, h.1, rfl, ?_⟩
      exact congrArg Sum.inr (Prod.ext h.2 rfl)

/-- Injecting the copy tags gives an injective homomorphism of powers. -/
def powerCopy (F : RootedGraph) {s t : ℕ} (e : Fin s ↪ Fin t) :
    (F.power s).Copy (F.power t) where
  toHom :=
    { toFun := Sum.map id (fun p => (e p.1, p.2))
      map_rel' := by
        intro x y h
        refine ⟨?_, ?_⟩
        · cases x <;> cases y <;> simpa [project, Sum.map] using h.1
        · cases x with
          | inl r => cases y <;> trivial
          | inr x =>
            cases y with
            | inl r => trivial
            | inr y => exact congrArg e h.2 }
  injective' := by
    intro x y h
    change Sum.map id (fun p => (e p.1, p.2)) x =
      Sum.map id (fun p => (e p.1, p.2)) y at h
    cases x with
    | inl r => cases y <;> simp_all [Sum.map]
    | inr x =>
      cases y with
      | inl r => simp [Sum.map] at h
      | inr y =>
        simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at h
        exact congrArg Sum.inr (Prod.ext (e.injective h.1) h.2)

 theorem power_mono (F : RootedGraph) {s t : ℕ} (h : s ≤ t) :
    (F.power s).IsContained (F.power t) :=
  ⟨F.powerCopy (Fin.castLEEmb h)⟩

/-- A root shared by all copies is essential here: without it powers need not be connected. -/
theorem power_connected (F : RootedGraph) (hF : F.graph.Connected)
    (hr : 0 < F.roots) {t : ℕ} (ht : 0 < t) : (F.power t).Connected := by
  let r : Fin F.roots := ⟨0, hr⟩
  let i : Fin t := ⟨0, ht⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨.inl r, ?_⟩
  intro v
  cases v with
  | inl s => exact (hF (.inl r) (.inl s)).map (F.powerLift i).toHom
  | inr p => exact (hF (.inl r) (.inr p.2)).map (F.powerLift p.1).toHom

/-- Root-preserving and nonroot-preserving relabelling. -/
def relabel (F : RootedGraph) {r a : ℕ}
    (er : Fin r ≃ Fin F.roots) (eu : Fin a ≃ Fin F.nonroots) : RootedGraph where
  roots := r
  nonroots := a
  graph := F.graph.comap (Equiv.sumCongr er eu)
  coloring := .mk (fun x => F.coloring (Equiv.sumCongr er eu x))
    (fun h => F.coloring.valid h)
  independent := fun i j => F.independent (er i) (er j)

/-- Explicit graph isomorphism implementing a root-preserving relabelling. -/
def relabelIso (F : RootedGraph) {r a : ℕ}
    (er : Fin r ≃ Fin F.roots) (eu : Fin a ≃ Fin F.nonroots) :
    (F.relabel er eu).graph ≃g F.graph :=
  SimpleGraph.Iso.comap (Equiv.sumCongr er eu) F.graph

/-- Relabelling commutes with every rooted power. -/
def powerRelabelIso (F : RootedGraph) {r a : ℕ}
    (er : Fin r ≃ Fin F.roots) (eu : Fin a ≃ Fin F.nonroots) (t : ℕ) :
    ((F.relabel er eu).power t) ≃g F.power t where
  toEquiv := Equiv.sumCongr er (Equiv.prodCongr (Equiv.refl _) eu)
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> rfl

@[simp] theorem relabel_edges (F : RootedGraph) {r a : ℕ}
    (er : Fin r ≃ Fin F.roots) (eu : Fin a ≃ Fin F.nonroots) :
    (F.relabel er eu).edges = F.edges := by
  classical
  exact (F.relabelIso er eu).card_edgeFinset_eq

theorem relabel_bothColors (F : RootedGraph) {r a : ℕ}
    (er : Fin r ≃ Fin F.roots) (eu : Fin a ≃ Fin F.nonroots)
    (h : F.BothColors) : (F.relabel er eu).BothColors := by
  intro c
  obtain ⟨u, hu⟩ := h c
  refine ⟨eu.symm u, ?_⟩
  change F.coloring (.inr (eu (eu.symm u))) = c
  simpa using hu

end RootedGraph
end Erdos571Proof
