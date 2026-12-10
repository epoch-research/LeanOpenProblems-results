import Submission.Graph.ConstructionsHubs

/-! The rooted constructor, with an explicit separation of roots and nonroots,
followed by finite reindexing. -/
namespace Erdos571Proof
namespace RootedGraph

open Function SimpleGraph
attribute [local instance] Classical.propDecidable

abbrev AEdge (F : RootedGraph) := ColoredEdge.Edge F.graph F.coloring
abbrev ARoot (F : RootedGraph) := Fin F.roots ⊕ Fin 2
abbrev ANonroot (F : RootedGraph) (m : ℕ) := Fin F.nonroots ⊕ (F.AEdge × Fin m)

def isNonroot (F : RootedGraph) : F.Vertex → Prop
  | .inl _ => False
  | .inr _ => True

/-- Exactly the old nonroots, not the old roots, receive hub edges. -/
def attachEquiv (F : RootedGraph) : {v : F.Vertex // F.isNonroot v} ≃ Fin F.nonroots where
  toFun v := match v with
    | ⟨.inl _, h⟩ => h.elim
    | ⟨.inr u, _⟩ => u
  invFun u := ⟨.inr u, trivial⟩
  left_inv := by
    rintro ⟨v, h⟩
    cases v with
    | inl r => exact False.elim h
    | inr u => rfl
  right_inv := by intro u; rfl

/-- Shuffle the raw root/nonroot split to the hub/subdivision vertex type. -/
def ArawEquiv (F : RootedGraph) (m : ℕ) :
    (F.ARoot ⊕ F.ANonroot m) ≃ TwoHub.Vertex F.graph F.coloring m where
  toFun
    | .inl (.inl r) => .inr (.inl (.inl r))
    | .inl (.inr d) => .inl d
    | .inr (.inl u) => .inr (.inl (.inr u))
    | .inr (.inr p) => .inr (.inr p)
  invFun
    | .inl d => .inl (.inr d)
    | .inr (.inl (.inl r)) => .inl (.inl r)
    | .inr (.inl (.inr u)) => .inr (.inl u)
    | .inr (.inr p) => .inr (.inr p)
  left_inv := by rintro ((r | d) | (u | p)) <;> rfl
  right_inv := by rintro (d | ((r | u) | p)) <;> rfl

noncomputable def ARootIndex (F : RootedGraph) : Fin (Fintype.card F.ARoot) ≃ F.ARoot :=
  (Fintype.equivFin F.ARoot).symm

noncomputable def ANonrootIndex (F : RootedGraph) (m : ℕ) :
    Fin (Fintype.card (F.ANonroot m)) ≃ F.ANonroot m :=
  (Fintype.equivFin (F.ANonroot m)).symm

noncomputable def AEquiv (F : RootedGraph) (m : ℕ) :
    (Fin (Fintype.card F.ARoot) ⊕ Fin (Fintype.card (F.ANonroot m))) ≃
      TwoHub.Vertex F.graph F.coloring m :=
  (Equiv.sumCongr F.ARootIndex (F.ANonrootIndex m)).trans (F.ArawEquiv m)

 theorem Araw_independent (F : RootedGraph) (m : ℕ) (r s : F.ARoot) :
    ¬ (TwoHub.graph F.graph F.coloring m F.isNonroot).Adj
      (F.ArawEquiv m (.inl r)) (F.ArawEquiv m (.inl s)) := by
  rcases r with r | d <;> rcases s with s | e
  · intro h
    exact F.independent r s (Subdivision.old_adj F.graph F.coloring m
      ((TwoHub.adj_nonhub_iff _ _ _ _ _ _).1 h))
  · intro h
    exact (TwoHub.hub_old_adj_iff _ _ _ _ _ _).1 h.symm |>.1
  · intro h
    exact (TwoHub.hub_old_adj_iff _ _ _ _ _ _).1 h |>.1
  · exact TwoHub.hubs_not_adj _ _ _ _ _ _

/-- `AInternal m` uses `m` private internal vertices per old edge. The two hubs
are always present as two different new roots. -/
noncomputable def AInternal (F : RootedGraph) (m : ℕ) : RootedGraph where
  roots := Fintype.card F.ARoot
  nonroots := Fintype.card (F.ANonroot m)
  graph := (TwoHub.graph F.graph F.coloring m F.isNonroot).comap (F.AEquiv m)
  coloring := .mk (fun v => TwoHub.coloring F.graph F.coloring m F.isNonroot (F.AEquiv m v))
    (fun h => (TwoHub.coloring _ _ _ _).valid h)
  independent := fun i j => F.Araw_independent m (F.ARootIndex i) (F.ARootIndex j)

noncomputable def AInternalIso (F : RootedGraph) (m : ℕ) :
    (F.AInternal m).graph ≃g TwoHub.graph F.graph F.coloring m F.isNonroot :=
  SimpleGraph.Iso.comap (F.AEquiv m) _

@[simp] theorem AInternal_roots (F : RootedGraph) (m : ℕ) :
    (F.AInternal m).roots = F.roots + 2 := by simp [AInternal, ARoot]

@[simp] theorem AInternal_nonroots (F : RootedGraph) (m : ℕ) :
    (F.AInternal m).nonroots = F.nonroots + m * F.edges := by
  simp [AInternal, ANonroot, AEdge, ColoredEdge.card, edges, Nat.mul_comm]

@[simp] theorem AInternal_edges (F : RootedGraph) (m : ℕ) :
    (F.AInternal m).edges = F.nonroots + (m + 1) * F.edges := by
  have hc : Fintype.card {v : F.Vertex // F.isNonroot v} = F.nonroots := by
    simpa using Fintype.card_congr F.attachEquiv
  calc
    _ = (TwoHub.graph F.graph F.coloring m F.isNonroot).edgeFinset.card :=
      (F.AInternalIso m).card_edgeFinset_eq
    _ = _ := by rw [TwoHub.card_edges, hc]; rfl

 theorem AInternal_connected (F : RootedGraph) (m : ℕ)
    (hF : F.graph.Connected) (hc : F.BothColors) : (F.AInternal m).graph.Connected := by
  apply (F.AInternalIso m).connected_iff.2
  apply TwoHub.connected _ _ _ _ hF
  intro d
  obtain ⟨u, hu⟩ := hc d
  exact ⟨.inr u, trivial, hu⟩

/-- Connectedness and both nonroot colors force the old edge set to be nonempty. -/
theorem aEdge_nonempty (F : RootedGraph) (hF : F.graph.Connected) (hc : F.BothColors) :
    Nonempty F.AEdge := by
  obtain ⟨u, hu⟩ := hc 0
  obtain ⟨v, hv⟩ := hc 1
  have hne : (Sum.inr u : F.Vertex) ≠ .inr v := by
    intro h
    have hh := congrArg F.coloring h
    rw [hu, hv] at hh
    norm_num at hh
  obtain ⟨w, hw⟩ := (hF (.inr u) (.inr v)).nonempty_neighborSet_left hne
  rcases ColoredEdge.colors_of_adj F.graph F.coloring hw with hcol | hcol
  · exact ⟨⟨(.inr u, w), hw, hcol⟩⟩
  · exact ⟨⟨(w, .inr u), hw.symm, hcol.2, hcol.1⟩⟩

 theorem AInternal_bothColors (F : RootedGraph) (m : ℕ)
    (hF : F.graph.Connected) (hc : F.BothColors) : (F.AInternal m).BothColors := by
  have raw : ∀ d : Fin 2, ∃ u : F.ANonroot m,
      TwoHub.coloring F.graph F.coloring m F.isNonroot (F.ArawEquiv m (.inr u)) = d := by
    intro d
    fin_cases d
    · obtain ⟨u, hu⟩ := hc 0
      refine ⟨.inl u, ?_⟩
      change TwoHub.coloring F.graph F.coloring m F.isNonroot (.inr (.inl (.inr u))) = 0
      simp [hu, TwoHub.oldColor]
    · cases m with
      | zero =>
        obtain ⟨u, hu⟩ := hc 1
        refine ⟨.inl u, ?_⟩
        change TwoHub.coloring F.graph F.coloring 0 F.isNonroot (.inr (.inl (.inr u))) = 1
        simp [hu, TwoHub.oldColor, Subdivision.bit]
      | succ m =>
        obtain ⟨e⟩ := F.aEdge_nonempty hF hc
        refine ⟨.inr (e, 0), ?_⟩
        change Subdivision.bit (0 + 1) = 1
        rfl
  intro d
  obtain ⟨u, hu⟩ := raw d
  refine ⟨(F.ANonrootIndex m).symm u, ?_⟩
  change TwoHub.coloring F.graph F.coloring m F.isNonroot
    (F.ArawEquiv m (.inr (F.ANonrootIndex m ((F.ANonrootIndex m).symm u)))) = d
  simpa using hu

/-- Rooted length-`k` subdivision with two new hub roots. The old roots do not
receive hub edges. -/
noncomputable def A (F : RootedGraph) (k : ℕ) : RootedGraph := F.AInternal (k - 1)

@[simp] theorem A_roots (F : RootedGraph) (k : ℕ) : (F.A k).roots = F.roots + 2 :=
  F.AInternal_roots _

@[simp] theorem A_nonroots (F : RootedGraph) (k : ℕ) :
    (F.A k).nonroots = F.nonroots + (k - 1) * F.edges := F.AInternal_nonroots _

 theorem A_edges (F : RootedGraph) {k : ℕ} (hk : 1 ≤ k) :
    (F.A k).edges = F.nonroots + k * F.edges := by
  rw [A, AInternal_edges, Nat.sub_add_cancel hk]

 theorem A_connected (F : RootedGraph) (k : ℕ) (hF : F.graph.Connected) (hc : F.BothColors) :
    (F.A k).graph.Connected := F.AInternal_connected _ hF hc

 theorem A_bothColors (F : RootedGraph) (k : ℕ) (hF : F.graph.Connected) (hc : F.BothColors) :
    (F.A k).BothColors := F.AInternal_bothColors _ hF hc

 theorem A_power_connected (F : RootedGraph) (k : ℕ)
    (hF : F.graph.Connected) (hc : F.BothColors) {t : ℕ} (ht : 0 < t) :
    ((F.A k).power t).Connected :=
  (F.A k).power_connected (F.A_connected k hF hc) (by simp) ht

end RootedGraph
end Erdos571Proof
