import Submission.AlgebraicLower.ColorOrientation

/-! Padding by isolates preserves freeness when the target has no isolated vertices. -/
noncomputable section
namespace Erdos571Lower
variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem free_map_of_no_isolated (hH : ∀ v, ∃ w, H.Adj v w)
    (f : V ↪ U) (hG : H.Free G) : H.Free (G.map f) := by
  classical
  rintro ⟨ψ⟩
  have hr : ∀ v, ∃ u, f u = ψ v := by
    intro v
    obtain ⟨w, hw⟩ := hH v
    obtain ⟨u, u', hu, hu', he⟩ := (SimpleGraph.map_adj f G _ _).mp (ψ.toHom.map_rel' hw)
    exact ⟨u, hu'⟩
  choose g hg using hr
  apply hG
  refine ⟨{ toHom := { toFun := g, map_rel' := ?_ }, injective' := ?_ }⟩
  · intro v w hvw
    have hh := ψ.toHom.map_rel' hvw
    change (G.map f).Adj (ψ v) (ψ w) at hh
    rw [← hg v, ← hg w] at hh
    exact SimpleGraph.map_adj_apply.mp hh
  · intro v w hvw
    apply ψ.injective
    change ψ v = ψ w
    change g v = g w at hvw
    rw [← hg v, ← hg w, hvw]

/-- Extremal numbers are monotone for targets without isolated vertices. -/
theorem extremalNumber_mono (hH : ∀ v, ∃ w, H.Adj v w) :
    Monotone (fun n ↦ SimpleGraph.extremalNumber n H) := by
  classical
  intro m n hmn
  change SimpleGraph.extremalNumber m H ≤ SimpleGraph.extremalNumber n H
  rw [SimpleGraph.extremalNumber_of_fintypeCard_eq (V := Fin m) (Fintype.card_fin m)]
  apply Finset.sup_le
  intro G hG
  have hfree : H.Free G := (Finset.mem_filter.mp hG).2
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  have hh := SimpleGraph.card_edgeFinset_le_extremalNumber (free_map_of_no_isolated hH f hfree)
  have heq := SimpleGraph.card_edgeFinset_map f G
  simp only [← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card] at heq hh ⊢
  rw [heq] at hh
  simpa only [Nat.card_fin] using hh

namespace Frame
variable {V E : Type} (F : RootedGraph.Frame V E)

theorem no_isolated (hF : F.Valid) : ∀ v, ∃ w, F.graph.Adj v w := by
  obtain ⟨r⟩ := hF.root_nonempty
  obtain ⟨u⟩ := hF.nonroot_nonempty
  have hne : r.val ≠ u.val := fun h ↦ u.property (h ▸ r.property)
  let : Nontrivial V := nontrivial_of_ne _ _ hne
  exact hF.connected.preconnected.exists_adj_of_nontrivial

end Frame
end Erdos571Lower
