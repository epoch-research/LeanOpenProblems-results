import Submission.Caps
import Submission.Batch
/-! # Restoring regularity at a smaller scale by pruning both endpoint families -/
noncomputable section
namespace Erdos1083.Inc
open Module Finset
variable {I : Type} [Fintype I] {Q : Form I} {A B C T : Family I} {d a b k : ℕ} {L D ε : ℝ}

lemma restore (sp : Split Q d) (he : 0 < ε)
    (l : ∀ D : ℝ, 1 < D → Prune Q d a b ε D) (r : ∀ D : ℝ, 1 < D → Prune Q d b a ε D) :
    Restore Q d a b ε := by
  intro D hD
  obtain ⟨K₁, hK₁, pl⟩ := l D hD
  obtain ⟨K₂, hK₂, pr⟩ := r D hD
  refine ⟨K₁ + K₂ + 20 * (20 + 10 * 4), by positivity, ?_⟩
  intro L hL A B hA hB t ht hfst hsnd
  let T := t.image Prod.fst
  let T' := t.image Prod.snd
  have hT : T ⊆ A := by
    intro X hX
    obtain ⟨e, het, rfl⟩ := mem_image.mp hX
    exact (mem_clean.mp (mem_main.mp (ht het)).1).1
  have hT' : T' ⊆ B := by
    intro Y hY
    obtain ⟨e, het, rfl⟩ := mem_image.mp hY
    exact (mem_clean.mp (mem_main.mp (ht het)).1).2.1
  obtain ⟨U, _, hU, hu⟩ := pl L hL A B hA hB T hT hfst
  obtain ⟨V, _, hV, hv⟩ := pr L hL B A hB hA T' hT' hsnd
  refine ⟨U, V, hU, hV, ?_⟩
  -- Return the edges paid for on the right to their original orientation.
  let E₁ := (clean Q d a b L A B).filter fun e => e.1 ∈ T \ U
  let E₂ := (clean Q d b a L B A).filter fun e => e.1 ∈ T' \ V
  have hcut : count (E₁ ∪ E₂.image Prod.swap) ≤ (K₁ + K₂) * fee L a b ε := by
    rw [fee_symm L b a] at hv
    rw [add_mul]
    exact (cnt_union ..).trans (add_le_add hu ((cnt_image Prod.swap E₂).trans hv))
  -- Every new doubly rich plane is on the small-scale list for U.
  obtain ⟨R, hR, hr, _⟩ := hU.list sp
  have hrL : count R ≤ 4 * L :=
    hr.trans (mul_le_mul_of_nonneg_left (div_le_self hA.Lpos.le hD.le) (by norm_num))
  let C := covered R (clean Q d a b L A B)
  have hcharge : count C ≤ 20 * (20 + 10 * 4) * fee L a b ε := by
    have hm : ∀ M ∈ R, MaxIso Q d M := fun M h => ((hR M).mp h).1
    exact (charge sp hA hB hm hrL).trans
      (mul_le_mul_of_nonneg_left (fee_le hA.one he a b) (by norm_num))
  have sub : t ⊆ main Q d a b (L/D) U V ∪ (E₁ ∪ E₂.image Prod.swap ∪ C) := by
    intro e het
    obtain ⟨hc, hn⟩ := mem_main.mp (ht het)
    rw [mem_union, mem_union, mem_union]
    by_cases hx : e.1 ∈ U
    case neg =>
      right; left; left
      exact mem_filter.mpr ⟨hc, mem_sdiff.mpr ⟨mem_image_of_mem Prod.fst het, hx⟩⟩
    by_cases hy : e.2 ∈ V
    case neg =>
      right; left; right
      exact mem_image.mpr ⟨e.swap, mem_filter.mpr ⟨(clean_swap sp.sym).mpr hc,
        mem_sdiff.mpr ⟨mem_image_of_mem Prod.snd het, hy⟩⟩, rfl⟩
    by_cases hcov : e ∈ C
    · exact .inr (.inr hcov)
    left
    refine mem_main.mpr ⟨mem_clean.mpr ⟨hx, hy, (mem_clean.mp hc).2.2.1, ?_⟩, hn⟩
    intro M hm h₁ h₂ hrich
    exact hcov (mem_covered.mpr ⟨hc, M, (hR M).mpr ⟨hm, hrich.1⟩, h₁, h₂⟩)
  rw [add_mul]
  exact ((cnt_mono sub).trans (cnt_union ..)).trans
    (add_le_add le_rfl ((cnt_union ..).trans (add_le_add hcut hcharge)))

end Erdos1083.Inc
