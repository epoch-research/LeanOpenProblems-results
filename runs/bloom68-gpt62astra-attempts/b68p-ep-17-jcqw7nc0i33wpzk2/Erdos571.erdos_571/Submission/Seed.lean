import Submission.Power

namespace E571.Shape

/-- A single edge, oriented from its root to its nonroot. -/
def seed : Shape where
  R := Unit
  U := Unit
  E := Unit
  src _ := .inl ()
  dst _ := .inr ()
  col := Sum.elim (fun _ => false) (fun _ => true)
  src_col _ := rfl
  dst_col _ := rfl
  simple := fun _ _ _ => Subsingleton.elim _ _
  privateEdge _ := Or.inr ⟨(), rfl⟩

@[simp] theorem seed_card_E : Fintype.card seed.E = 1 := Fintype.card_unit

@[simp] theorem seed_card_U : Fintype.card seed.U = 1 := Fintype.card_unit

/-- The color of the shared root determines the color of every leaf. -/
private theorem seed_power_rigid (t : ℕ) : (seed.power t).Rigid := by
  intro c hc
  refine ⟨c (.inl ()), ?_⟩
  rintro (⟨⟩ | ⟨i, ⟨⟩⟩)
  · exact (Bool.false_xor _).symm
  · have h : c (.inl ()) ≠ c (.inr (i, ())) := hc (i, ())
    exact (Bool.eq_not_of_ne h.symm).trans (Bool.true_xor _).symm

/-- Distinct neighbors of `v` serve as the leaves in a copy of the power. -/
private theorem seed_occurs_of_le_degree {t : ℕ} {W : Type} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) (h : t ≤ G.degree v) :
    (seed.power t).Occurs G := by
  obtain ⟨leaf⟩ : Nonempty (Fin t ↪ G.neighborSet v) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using h)
  have hadj (i : Fin t) : G.Adj v (leaf i) := (leaf i).property
  let f : seed.Vert t → W := Sum.elim (fun _ => v) (fun p => (leaf p.1 : W))
  refine ⟨⟨f, ?_⟩, ?_⟩
  · rintro (⟨⟩ | ⟨i, ⟨⟩⟩) (⟨⟩ | ⟨j, ⟨⟩⟩) heq
    · rfl
    · exact ((hadj j).ne heq).elim
    · exact ((hadj i).ne heq.symm).elim
    · have hij : i = j := leaf.injective (Subtype.ext heq)
      cases hij
      rfl
  · intro e
    exact hadj e.1

theorem seed_good : seed.Good 0 := by
  intro t ht
  refine ⟨seed_power_rigid t, (t : ℝ), by exact_mod_cast ht, ?_⟩
  intro W _ G _ hfree
  have hdeg (v : W) : G.degree v < t :=
    lt_of_not_ge fun hv => hfree (seed_occurs_of_le_degree G v hv)
  have hcard : G.edgeFinset.card ≤ t * Fintype.card W := calc
    G.edgeFinset.card ≤ 2 * G.edgeFinset.card := by omega
    _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v : W, t := Finset.sum_le_sum fun v _ => (hdeg v).le
    _ = t * Fintype.card W := by simp [Nat.mul_comm]
  rw [add_zero, Real.rpow_one]
  exact_mod_cast hcard

end E571.Shape
