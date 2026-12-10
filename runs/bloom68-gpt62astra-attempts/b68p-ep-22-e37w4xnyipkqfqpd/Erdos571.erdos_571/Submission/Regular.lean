import Submission.Regularize
import Submission.RegularCut

/-! Public regularization and ordinary extremal-number bridges for `E571.Shape.Upper`. -/
namespace E571
open SimpleGraph

/-- Forget the coloring constraint of a fitting copy. -/
lemma Regular.contained_of_fits {H : Shape} {W : Type} {G : SimpleGraph W} {c : W → Bool}
    (h : H.Fits G c) : H.graph ⊑ G := by
  obtain ⟨f,_,hf,_,he⟩ := h
  refine ⟨⟨⟨f,?_⟩,hf⟩⟩
  rintro v w ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact he i
  · exact (he i).symm

/-- A uniform, ordinary extremal-number bound; no coloring or connectedness
hypothesis on ordinary hosts is needed. -/
theorem upper_extremal_bound {H : Shape} {x : ℝ} (h : H.Upper x) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H.graph : ℝ) ≤ C * (n : ℝ)^(1+x) := by
  obtain ⟨C,hC,hupper⟩ := h
  refine ⟨2*C,by positivity,fun n => ?_⟩
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg H.graph (by positivity)]
  intro G _ hfree
  obtain ⟨c,hcut⟩ := bipartite_extraction _ G
  have hproper : ∀ ⦃u v⦄, (Regular.cut G c).Adj u v → c u ≠ c v := fun _ _ h => (Regular.cut_adj.mp h).2
  have hmass := hupper _ _ _ hproper (fun hfit => hfree ((Regular.contained_of_fits hfit).mono_right between_le))
  rw [← Regular.edges_eq G]
  calc (edges G:ℝ) ≤ 2*(edges (Regular.cut G c):ℝ) := by exact_mod_cast hcut
       _ ≤ 2*(C*(Fintype.card (Fin n):ℝ)^(1+x)) := by gcongr
       _ = _ := by ring

/-- The ordinary upper-asymptotic half of a Turán exponent from `Shape.Upper`. -/
theorem upper_extremal_isBigO {H : Shape} {x : ℝ} (h : H.Upper x) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (extremalNumber n H.graph : ℝ))
      (fun n : ℕ => (n : ℝ)^(1+x)) := by
  obtain ⟨C,_,hC⟩ := upper_extremal_bound h
  apply Asymptotics.isBigO_of_le' (c := C)
  intro n
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hC n

end E571
