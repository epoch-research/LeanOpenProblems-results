import Submission.RootedPower

/-! The rooted-edge seed: balance, counts, and star powers. -/

namespace RootedGraph

/-- The single edge rooted at its zero endpoint. -/
def seed : Frame (Fin 2) Unit where
  net := {
    src := fun _ => 0
    dst := fun _ => 1
    ne := by intro; decide
    unique := by intros; exact Subsingleton.elim _ _ }
  root v := v = 0
  color := id
  src_color _ := rfl
  dst_color _ := rfl

@[simp] theorem seed_nonroot (v : Fin 2) : ¬ seed.root v ↔ v = 1 := by
  fin_cases v <;> simp [seed]

theorem seed_valid : seed.Valid where
  independent := by intro e; simp [seed]
  root_nonempty := ⟨⟨0, rfl⟩⟩
  nonroot_nonempty := ⟨⟨1, by simp [seed]⟩⟩
  connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0, ?_⟩
    intro v
    fin_cases v
    · exact .rfl
    · exact (seed.net.edge_adj ()).reachable

@[simp] theorem seed_a : seed.a = 1 := by
  classical
  unfold Frame.a
  have e : seed.Nonroot ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨1, by simp [seed]⟩
    left_inv := by intro v; apply Subtype.ext; exact (seed_nonroot v.val).mp v.property |>.symm
    right_inv := by intro; rfl }
  exact (Fintype.card_congr e).trans (by simp)

@[simp] theorem seed_b : seed.b = 1 := by simp [Frame.b]

theorem seed_balanced : seed.Balanced := by
  classical
  intro S hS
  have hsub : S ⊆ {1} := by
    intro v hv
    simpa only [Finset.mem_singleton] using (seed_nonroot v).mp (hS v hv)
  have hc : S.card ≤ 1 := by simpa using Finset.card_le_card hsub
  by_cases h : 1 ∈ S
  · have hi : seed.net.incident S = 1 := by simp [EdgeGraph.incident, seed, h]
    simp only [seed_a, seed_b, Int.natCast_one, one_mul, hi]
    exact_mod_cast hc
  · have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have : v = 1 := by simpa using hsub hv
      exact h (this ▸ hv)
    simp [he, seed_a, seed_b]

/-- Every power of the seed is literally a star, with the common root as center. -/
theorem seed_power_star (t : ℕ) :
    (seed.power seed_valid.independent t).graph =
      SimpleGraph.starGraph (Sum.inl (⟨0, rfl⟩ : seed.Root)) := by
  classical
  have hr (r : seed.Root) : r = ⟨0, rfl⟩ := Subtype.ext r.property
  have hn (v : seed.Nonroot) : v = ⟨1, by simp [seed]⟩ :=
    Subtype.ext ((seed_nonroot v.val).mp v.property)
  ext x y
  rw [SimpleGraph.starGraph_adj]
  change (∃ p : Fin t × Unit, _) ↔ _
  rcases x with r | ⟨i, u⟩ <;> rcases y with s | ⟨j, v⟩
  · rw [hr r, hr s]
    simp [Frame.power, Frame.powerNet, Frame.lift, seed]
  · rw [hr r, hn v]
    simp [Frame.power, Frame.powerNet, Frame.lift, seed]
  · rw [hn u, hr s]
    simp [Frame.power, Frame.powerNet, Frame.lift, seed]
  · simp [Frame.power, Frame.powerNet, Frame.lift, seed]

end RootedGraph
