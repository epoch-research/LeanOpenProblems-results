import Submission.Proof.F160AssemblyData

/-! Extend the actual outer-scaffold copy to the complete literal F160.
The finite plan proves that EVERY one of the247 source edges is an actual
G0/G1/G2 adjacency, and its160-vertex permutation is globally injective. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
namespace F160
open Upper Assembly
open scoped Classical
attribute [local instance 2000] Upper.graphDecidable
universe u
variable {V : Type u} [Fintype V] {G0 G1 G2 : SimpleGraph V}

/-- Full160/247 extension, retaining the given scaffold on every one of its
24 source vertices. No shore restrictions or local-injectivity substitutes. -/
theorem full_extension (h1 : CleanLevel G0 G1 160 320) (h2 : CleanLevel G1 G2 160 320)
    (s : Scaffold.graph.Copy G2) :
    ∃ f : graph.Copy G0, ∀ a : Fin 24, f (Scaffold.toSource a) = s a := by
  obtain ⟨f,hf,hrel,hseed⟩ := ExtensionPlan.plan.realize (by decide) (by decide) (by decide)
    h1 h2 (fun a => s a) s.injective (by
      intro l a b hab
      obtain ⟨rfl,he⟩ := ExtensionPlan.seed_checked l a b hab
      exact s.toHom.map_adj he)
  have hi : Function.Injective ExtensionPlan.inverse := by
    intro a b hab
    have h := congrArg ExtensionPlan.order hab
    exact (ExtensionPlan.order_inverse a).symm.trans (h.trans (ExtensionPlan.order_inverse b))
  let cp : graph.Copy G0 := {
    toHom := {
      toFun := fun v => f (ExtensionPlan.inverse v)
      map_rel' := Finite713.edgeGraph_hom (f := fun v => f (ExtensionPlan.inverse v)) (by
        intro e he
        rcases ExtensionPlan.source_edge_checked e he with h | h | h
        · exact hrel .e0 (ExtensionPlan.inverse e.1) (ExtensionPlan.inverse e.2) h
        · exact h1.subgraph (hrel .e1 (ExtensionPlan.inverse e.1) (ExtensionPlan.inverse e.2) h)
        · exact h1.subgraph (h2.subgraph (hrel .e2 (ExtensionPlan.inverse e.1) (ExtensionPlan.inverse e.2) h))) }
    injective' := hf.comp hi }
  refine ⟨cp,?_⟩
  intro a
  change f (ExtensionPlan.inverse (Scaffold.toSource a)) = s a
  rw [← ExtensionPlan.seed_order a, ExtensionPlan.inverse_order (a.castLE (by decide))]
  exact hseed a

theorem full_copy_of_clean_levels (h1 : CleanLevel G0 G1 160 320)
    (h2 : CleanLevel G1 G2 160 320) (s : Scaffold.graph.Copy G2) : Nonempty (graph.Copy G0) := by
  obtain ⟨f,_⟩ := full_extension h1 h2 s
  exact ⟨f⟩
end F160
