import Submission.Core

/-! Passing from bounds on pattern-free hosts to the extremal number of a bipartite graph. -/

namespace TurEx
open SimpleGraph

/-- Forget the edge orientations, keeping every vertex of the pattern. -/
def Pat.toSimpleGraph (P : Pat) : SimpleGraph P.V :=
  fromRel fun v w ↦ ∃ e, P.left e = v ∧ P.right e = w

theorem Pat.adj_left_right (P : Pat) (e : P.E) :
    P.toSimpleGraph.Adj (P.left e) (P.right e) := by
  refine ⟨?_, Or.inl ⟨e, rfl, rfl⟩⟩
  intro h
  have hs := congrArg P.side h
  simp [P.sl, P.sr] at hs

/-- An occurrence is a (not necessarily induced) copy of the underlying graph. -/
theorem Pat.occ_iff_isContained (P : Pat) {W : Type} (G : SimpleGraph W) :
    P.Occ G ↔ P.toSimpleGraph ⊑ G := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    intro v w hvw
    rcases hvw.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact hf e
    · exact (hf e).symm
  · rintro ⟨f⟩
    exact ⟨f.toEmbedding, fun e ↦ f.toHom.map_adj (P.adj_left_right e)⟩

/-- The two sides of the pattern give a proper coloring. -/
def Pat.bicoloring (P : Pat) : P.toSimpleGraph.Coloring Bool :=
  Coloring.mk P.side (by
    intro v w hvw
    rcases hvw.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;> simp [P.sl, P.sr])

private theorem Pat.fin_realization (P : Pat) :
    ∃ H : SimpleGraph (Fin (Fintype.card P.V)), H.IsBipartite ∧
      ∀ {W : Type} (G : SimpleGraph W), P.Occ G ↔ H ⊑ G := by
  let e := Fintype.equivFin P.V
  let i := Iso.map e P.toSimpleGraph
  refine ⟨P.toSimpleGraph.map e, ?_, fun {_} G ↦
    (P.occ_iff_isContained G).trans (isContained_congr_left i)⟩
  simpa only [IsBipartite, Fintype.card_bool] using
    (Colorable.of_hom i.symm.toHom P.bicoloring.colorable)

/-- Matching upper and lower edge bounds for a pattern give the extremal-number
Θ estimate for a bipartite graph on `Fin (Fintype.card P.V)`. -/
theorem bounds_to_spec (P : Pat) (α : ℚ) (hu : P.Upper ((α : ℝ) - 1))
    (hl : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
      ∃ _ : DecidableRel G.Adj, ¬ P.Occ G ∧ c * (n : ℝ) ^ (α : ℝ) ≤ G.edgeFinset.card) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  obtain ⟨H, hH, occ⟩ := P.fin_realization
  obtain ⟨C, hC, force⟩ := hu
  obtain ⟨c, hc, N, hosts⟩ := hl
  have hp (n : ℕ) : 0 ≤ (n : ℝ) ^ (α : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨_, H, hH, ?_, ?_⟩
  · refine Asymptotics.isBigO_iff'.mpr ⟨C, hC, Filter.Eventually.of_forall fun n ↦ ?_⟩
    simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (hp n)]
    have hub := extremalNumber_le_iff_of_nonneg (V := Fin n) H (mul_nonneg hC.le (hp n))
    rw [Fintype.card_fin] at hub
    apply hub.mpr
    intro G _ hfree
    refine le_of_not_gt fun hgt ↦ hfree ((occ G).mp (force (Fin n) G ?_))
    rwa [Fintype.card_fin, add_comm 1, sub_add_cancel]
  · refine Asymptotics.isBigO_iff''.mpr ⟨c, hc, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
    simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (hp n)]
    obtain ⟨G, decG, havoid, hlarge⟩ := hosts n hn
    have hfree : H.Free G := (occ G).not.mp havoid
    have hcard := card_edgeFinset_le_extremalNumber hfree
    rw [Fintype.card_fin] at hcard
    exact hlarge.trans (by exact_mod_cast hcard)

end TurEx
