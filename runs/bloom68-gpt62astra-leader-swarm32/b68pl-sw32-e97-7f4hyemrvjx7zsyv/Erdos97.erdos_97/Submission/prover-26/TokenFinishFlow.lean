import Submission.TokenFinish

/-! # Assemble an eventually valid equal-distance construction at one parameter value. -/

open scoped ComplexConjugate
open Filter

namespace TokenFinish

/-- Repeated distances need no separate positivity check: if they all vanished, the four
moves would all send the site to itself, contradicting strict exposure and distinct labels. -/
theorem of_row_constant {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℂ)
    (sep : ∀ i, ∃ n : ℂ, ∀ j, i ≠ j → (conj n * p j).re < (conj n * p i).re)
    (move : ι → Fin 4 → ι) (hm : ∀ i, Function.Injective (move i))
    (r : ι → ℝ) (heq : ∀ i k, ‖p (move i k) - p i‖ = r i) : HasWitness := by
  apply counterexample p sep move hm r _ heq
  have hpinj : Function.Injective p := by
    intro i j h
    by_contra hn
    obtain ⟨n,hn'⟩ := sep i
    simpa [h] using hn' j hn
  intro i
  have hnn : 0 ≤ r i := heq i 0 ▸ norm_nonneg _
  refine lt_of_le_of_ne hnn ?_
  intro h0
  have hal (k : Fin 4) : move i k = i := by
    apply hpinj
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact (heq i k).trans h0.symm
  have hk := hm i ((hal 0).trans (hal 1).symm)
  omega

/-- Simultaneous radius/move/strict support on an arbitrary nontrivial parameter filter.
Strict support can be supplied one pair of real coefficients per site as in `TokenPhysicalRat`.
No lower bounds on factors or radii needed. -/
theorem eventually_uv {ι α : Type*} [Fintype ι] [Nonempty ι] {l : Filter α} [NeBot l]
    (p : α → ι → ℂ) (move : ι → Fin 4 → ι) (hm : ∀ i, Function.Injective (move i))
    (g : α → ι → Fin 4 → ℂ) (r : α → ι → ℝ)
    (hs : ∀ᶠ e in l, ∃ u v : ι → ℝ, ∀ i j, i ≠ j →
      u i * (p e j).re + v i * (p e j).im < u i * (p e i).re + v i * (p e i).im)
    (hprod : ∀ i k, ∀ᶠ e in l, p e (move i k) = p e i * g e i k)
    (hrad : ∀ i k, ∀ᶠ e in l, ‖g e i k - 1‖ = r e i) : HasWitness := by
  have hp := Filter.eventually_all.mpr (fun i ↦ Filter.eventually_all.mpr (hprod i))
  have hr := Filter.eventually_all.mpr (fun i ↦ Filter.eventually_all.mpr (hrad i))
  obtain ⟨e,he,hs',he'⟩ := (hs.and (hp.and hr)).exists
  obtain ⟨u,v,huv⟩ := he
  refine of_row_constant (p e) ?_ move hm (fun i ↦ ‖p e i‖ * r e i) ?_
  · intro i
    refine ⟨⟨u i,v i⟩, fun j h ↦ ?_⟩
    simpa [Complex.mul_re] using huv i j h
  · intro i k
    rw [hs' i k, show p e i * g e i k - p e i = p e i * (g e i k - 1) by ring,
      norm_mul, he' i k]

end TokenFinish
