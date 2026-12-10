import Submission.Exponents
import Submission.Lower

/-! Turn the lower and upper estimates for a fixed power into an extremal-number
estimate for its underlying simple graph. -/

open SimpleGraph Filter Asymptotics

namespace E571

namespace Frame

private theorem col_ne_of_adj (F : Frame) {v w : F.V} (h : F.graph.Adj v w) :
    F.col v ≠ F.col w := by
  rcases h.2 with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ <;> simp

theorem graph_bipartite (F : Frame) : F.graph.IsBipartite := by
  let C : F.graph.Coloring Bool := Coloring.mk F.col (F.col_ne_of_adj ·)
  simpa only [Fintype.card_bool] using C.colorable

theorem graph_contained_iff (F : Frame) {W : Type} (G : SimpleGraph W) :
    F.graph ⊑ G ↔ F.Occurs G := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toEmbedding, fun e => f.toHom.map_rel' ?_⟩
    refine ⟨?_, Or.inl ⟨e,rfl,rfl⟩⟩
    intro he
    simpa using congrArg F.col he
  · rintro ⟨f,hf⟩
    refine ⟨⟨⟨f,?_⟩, f.injective⟩⟩
    intro v w h
    rcases h.2 with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · exact hf e
    · exact (hf e).symm

end Frame

/-- Fix the multiplicity chosen by the algebraic construction. The upper bound
proved for *every* positive multiplicity applies in particular to this graph. -/
theorem realization {b : ℝ} (wb : Witness b) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (1+b)) := by
  classical
  obtain ⟨T,hu,hue,hexp,hgood⟩ := wb
  obtain ⟨t,ht,c,hc,hl⟩ := shape_lower T hu hue
  let F := T.power t
  obtain ⟨C,hC,hCbound⟩ := (hgood t ht).2
  have hUpper (n : ℕ) : (extremalNumber n F.graph : ℝ) ≤ C*(n:ℝ)^(1+b) := by
    have hm : 0 ≤ C*(n:ℝ)^(1+b) := mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    suffices (extremalNumber (Fintype.card (Fin n)) F.graph : ℝ) ≤ C*(n:ℝ)^(1+b) by simpa
    apply (extremalNumber_le_iff_of_nonneg F.graph hm).mpr
    intro G _ hfr
    simpa only [Fintype.card_fin] using hCbound G (fun occ => hfr ((F.graph_contained_iff G).mpr occ))
  have hLower : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^(1+b) ≤ (extremalNumber n F.graph : ℝ) := by
    have heq : 2 - (Fintype.card T.U : ℝ) / Fintype.card T.E = 1+b := by linarith
    rw [heq] at hl
    filter_upwards [hl] with n hn
    obtain ⟨G,inst,hfree,hsize⟩ := hn
    have hfr : F.graph.Free G := fun h => hfree ((T.power_occurs t G).mp ((F.graph_contained_iff G).mp h))
    apply hsize.trans
    exact_mod_cast ((card_edgeFinset_le_extremalNumber hfr).trans_eq (by rw [Fintype.card_fin]))
  let e := Iso.map (Fintype.equivFin F.V) F.graph
  refine ⟨Fintype.card F.V, _, (colorable_congr e).mp F.graph_bipartite, ?_⟩
  constructor
  · apply isBigO_iff'.mpr
    refine ⟨C, hC, Eventually.of_forall fun n => ?_⟩
    simpa only [← extremalNumber_congr_right e, Real.norm_natCast,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hUpper n
  · apply isBigO_iff''.mpr
    refine ⟨c, hc, ?_⟩
    filter_upwards [hLower] with n hn
    simpa only [← extremalNumber_congr_right e, Real.norm_natCast,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hn

theorem rational_turan (α : ℚ) (ha : 1 ≤ α) (ha' : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α:ℝ)) := by
  have h := realization (witness_rat α ha ha')
  simpa only [show 1+((α:ℝ)-1)=(α:ℝ) by ring] using h

end E571
