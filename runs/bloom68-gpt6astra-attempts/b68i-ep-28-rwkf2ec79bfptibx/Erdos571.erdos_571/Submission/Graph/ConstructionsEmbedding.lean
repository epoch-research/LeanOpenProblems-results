import Submission.Graph.ConstructionsMaps

/-! The ordinary injective copy `A_k(F)^t ⊑ B_k(F^t)`. The proof keeps hubs
fixed and gives every old edge in each copy its own private path. -/
namespace Erdos571Proof
namespace RootedGraph

open Function SimpleGraph
attribute [local instance] Classical.propDecidable

@[simp] theorem project_powerLift (F : RootedGraph) {t : ℕ} (i : Fin t) (v : F.Vertex) :
    F.project (F.powerLift i v) = v := by cases v <;> rfl

@[simp] theorem powerLift_coloring (F : RootedGraph) {t : ℕ} (i : Fin t) (v : F.Vertex) :
    F.powerColoring t (F.powerLift i v) = F.coloring v := by cases v <;> rfl

 def powerEdge (F : RootedGraph) {t : ℕ} (i : Fin t) (e : F.AEdge) :
    ColoredEdge.Edge (F.power t) (F.powerColoring t) :=
  ColoredEdge.map (F.powerLift i) (F.powerLift_coloring i) e

@[simp] theorem powerEdge_left (F : RootedGraph) {t : ℕ} (i : Fin t) (e : F.AEdge) :
    (F.powerEdge i e).1.1 = F.powerLift i e.1.1 := rfl

@[simp] theorem powerEdge_right (F : RootedGraph) {t : ℕ} (i : Fin t) (e : F.AEdge) :
    (F.powerEdge i e).1.2 = F.powerLift i e.1.2 := rfl

/-- Independence of roots is exactly what prevents edges from different copies
from becoming the same edge in the power. -/
theorem powerEdge_injective (F : RootedGraph) (t : ℕ) :
    Injective (fun p : Fin t × F.AEdge => F.powerEdge p.1 p.2) := by
  rintro ⟨i, e⟩ ⟨j, f⟩ h
  have hl := congrArg (fun e : ColoredEdge.Edge (F.power t) (F.powerColoring t) => e.1.1) h
  have hr := congrArg (fun e : ColoredEdge.Edge (F.power t) (F.powerColoring t) => e.1.2) h
  change F.powerLift i e.1.1 = F.powerLift j f.1.1 at hl
  change F.powerLift i e.1.2 = F.powerLift j f.1.2 at hr
  have hef : e = f := by
    apply Subtype.ext
    apply Prod.ext
    · simpa using congrArg F.project hl
    · simpa using congrArg F.project hr
  subst f
  have hij : i = j := by
    cases hx : e.1.1 with
    | inl r =>
      cases hy : e.1.2 with
      | inl s => exact (F.independent r s (hx ▸ hy ▸ e.2.1)).elim
      | inr u =>
        rw [hy, powerLift_nonroot, powerLift_nonroot] at hr
        exact congrArg Prod.fst (Sum.inr.inj hr)
    | inr u =>
      rw [hx, powerLift_nonroot, powerLift_nonroot] at hl
      exact congrArg Prod.fst (Sum.inr.inj hl)
  exact Prod.ext hij rfl

 theorem powerEdge_surjective (F : RootedGraph) (t : ℕ) :
    Surjective (fun p : Fin t × F.AEdge => F.powerEdge p.1 p.2) := by
  intro e
  obtain ⟨i, u, v, huv, hu, hv⟩ := F.power_adj_exists_lift e.2.1
  have hcu : F.coloring u = 0 := by rw [← F.powerLift_coloring i, hu]; exact e.2.2.1
  have hcv : F.coloring v = 1 := by rw [← F.powerLift_coloring i, hv]; exact e.2.2.2
  refine ⟨(i, ⟨(u, v), huv, hcu, hcv⟩), ?_⟩
  exact Subtype.ext (Prod.ext hu hv)

noncomputable def powerEdgeEquiv (F : RootedGraph) (t : ℕ) :
    (Fin t × F.AEdge) ≃ ColoredEdge.Edge (F.power t) (F.powerColoring t) :=
  Equiv.ofBijective _ ⟨F.powerEdge_injective t, F.powerEdge_surjective t⟩

 theorem power_edges (F : RootedGraph) (t : ℕ) :
    (F.power t).edgeFinset.card = t * F.edges := by
  rw [← ColoredEdge.card (F.power t) (F.powerColoring t),
    ← Fintype.card_congr (F.powerEdgeEquiv t), Fintype.card_prod, Fintype.card_fin]
  rw [ColoredEdge.card]
  rfl

/-- The vertex map before the finite reindexing of the rooted constructor. -/
def ArawPowerToB (F : RootedGraph) (m t : ℕ) :
    (F.ARoot ⊕ (Fin t × F.ANonroot m)) → TwoHub.Vertex (F.power t) (F.powerColoring t) m
  | .inl (.inl r) => .inr (.inl (.inl r))
  | .inl (.inr d) => .inl d
  | .inr (i, .inl u) => .inr (.inl (.inr (i, u)))
  | .inr (i, .inr (e, n)) => .inr (.inr (F.powerEdge i e, n))

 theorem ArawPowerToB_injective (F : RootedGraph) (m t : ℕ) :
    Injective (F.ArawPowerToB m t) := by
  rintro ((r | d) | ⟨i, u | ⟨e, n⟩⟩) ((s | h) | ⟨j, v | ⟨f, l⟩⟩) heq <;>
    simp only [ArawPowerToB, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
      Sum.inr_ne_inl, Prod.mk.injEq] at heq ⊢
  all_goals try exact heq
  obtain ⟨he, hn⟩ := heq
  have hij : (i, e) = (j, f) := F.powerEdge_injective t he
  simp only [Prod.mk.injEq] at hij
  exact ⟨hij.1, hij.2, hn⟩

noncomputable def APowerIndex (F : RootedGraph) (m t : ℕ) :
    (F.AInternal m).PowerVertex t ≃ (F.ARoot ⊕ (Fin t × F.ANonroot m)) :=
  Equiv.sumCongr F.ARootIndex (Equiv.prodCongr (Equiv.refl _) (F.ANonrootIndex m))

noncomputable def APowerToB (F : RootedGraph) (m t : ℕ) :
    (F.AInternal m).PowerVertex t → TwoHub.Vertex (F.power t) (F.powerColoring t) m :=
  F.ArawPowerToB m t ∘ F.APowerIndex m t

 theorem APowerToB_injective (F : RootedGraph) (m t : ℕ) :
    Injective (F.APowerToB m t) :=
  (F.ArawPowerToB_injective m t).comp (F.APowerIndex m t).injective

 theorem APowerToB_lift (F : RootedGraph) (m : ℕ) {t : ℕ} (i : Fin t)
    (v : (F.AInternal m).Vertex) :
    F.APowerToB m t ((F.AInternal m).powerLift i v) =
      TwoHub.mapVertex (F.powerLift i) (F.powerLift_coloring i) m (F.AEquiv m v) := by
  cases v with
  | inl r =>
    change F.ArawPowerToB m t (.inl (F.ARootIndex r)) =
      TwoHub.mapVertex _ _ _ (F.ArawEquiv m (.inl (F.ARootIndex r)))
    generalize F.ARootIndex r = s
    cases s <;> rfl
  | inr u =>
    change F.ArawPowerToB m t (.inr (i, F.ANonrootIndex m u)) =
      TwoHub.mapVertex _ _ _ (F.ArawEquiv m (.inr (F.ANonrootIndex m u)))
    generalize F.ANonrootIndex m u = w
    cases w <;> rfl

/-- An actual injective homomorphism, not just an existential containment. -/
noncomputable def APowerCopy (F : RootedGraph) (m t : ℕ) :
    ((F.AInternal m).power t).Copy
      (TwoHub.graph (F.power t) (F.powerColoring t) m (fun _ => True)) where
  toHom :=
    { toFun := F.APowerToB m t
      map_rel' := by
        intro x y h
        obtain ⟨i, u, v, huv, rfl, rfl⟩ := (F.AInternal m).power_adj_exists_lift h
        rw [F.APowerToB_lift, F.APowerToB_lift]
        exact (TwoHub.mapCopy (F.powerLift i) (F.powerLift_coloring i) m
          (p := F.isNonroot) (q := fun _ => True) (fun _ _ => trivial)).toHom.map_rel
            ((F.AInternalIso m).toHom.map_rel huv) }
  injective' := F.APowerToB_injective m t

/-- The containment required by the upper transfer: old roots receive extra
hub edges only in the target `B`, so this is ordinary, not induced, containment. -/
theorem A_power_isContained_B (F : RootedGraph) (k t : ℕ) :
    ((F.A k).power t).IsContained (B (F.power t) (F.powerColoring t) k) :=
  ⟨F.APowerCopy (k - 1) t⟩

end RootedGraph
end Erdos571Proof
