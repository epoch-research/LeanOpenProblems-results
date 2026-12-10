import Submission.Upper.RegularDensity
import Submission.Upper.RegularCover

/-! # Removing the high-degree vertices from a density maximizer -/
namespace TuranLift.RegularProof
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Any set of at most `n/M` vertices touches at most half the edges of
this maximizer, by the small extension and its powered-density bound. -/
private theorem retain_half {γ : ℝ} (hγ : 0 < γ) {M : ℕ} (hM : 0 < M)
    (hscale : (M : ℝ) * (3 / (M : ℝ)) ^ (1 + γ) ≤ 1 / 2)
    (hmax : ∀ T : Finset V, score (G.induce (T : Set V)) γ ≤ score G γ)
    (A : Finset V) (hA : A.card * M ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 2 * (G.induce (↑Aᶜ : Set V)).edgeFinset.card := by
  by_cases ha : A.Nonempty
  · have hn : M ≤ Fintype.card V := (Nat.le_mul_of_pos_left M (card_pos.mpr ha)).trans hA
    obtain ⟨T, hs, hcover⟩ := small_extension G A hM hn hA
    have hcost := small_set_bound G hγ hM hscale T hs (hmax T)
    omega
  · have ha' := not_nonempty_iff_eq_empty.mp ha
    have hc : (G.induce (↑Aᶜ : Set V)).edgeFinset.card = G.edgeFinset.card := by
      rw [← G.card_filter_edgeFinset_toFinset_subset]
      simp [ha']
    omega

/-- Cut at the fixed maximum degree `8 M d`. This replaces sorting the
vertices by degree: all vertices above the cutoff fit in the small set. -/
theorem trim_high {γ : ℝ} (hγ : 0 < γ) {M : ℕ} (hM : 0 < M)
    (hscale : (M : ℝ) * (3 / (M : ℝ)) ^ (1 + γ) ≤ 1 / 2)
    (hmax : ∀ T : Finset V, score (G.induce (T : Set V)) γ ≤ score G γ)
    {d : ℕ} (hd : 0 < d) (he : G.edgeFinset.card ≤ 4 * Fintype.card V * d) :
    ∃ L : Finset V, G.edgeFinset.card ≤ 2 * (G.induce (L : Set V)).edgeFinset.card ∧
      ∀ v, (G.induce (L : Set V)).degree v ≤ (8*M)*d := by
  let A := univ.filter fun v => (8*M)*d < G.degree v
  refine ⟨Aᶜ, retain_half G hγ hM hscale hmax A (high_card G hd he), ?_⟩
  intro v
  have hv : v.val ∉ A := mem_compl.mp v.property
  calc
    _ ≤ G.degree v.val := (Copy.induce G (↑Aᶜ : Set V)).degree_le v
    _ ≤ _ := le_of_not_gt fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩)

end TuranLift.RegularProof
