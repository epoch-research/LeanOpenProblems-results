import Submission.LowerPetal
import Submission.LowerPacking

/-! Uniform exclusion of a clean power at all levels outside one coefficient hypersurface. -/

namespace Ex571.Lower
open SimpleGraph MvPolynomial Finset
open scoped Classical
noncomputable section

lemma copy_covers_grid (T : Tpl) {K : Type} [Field K] [Algebra (ZMod 2) K] (c : Coeff T → K)
    (l : Fin T.a → K) {t : ℕ} (hst : slots T ≤ t) (f : (T.power t).Copy (levelGraph (system T c) l))
    (u : T.I) (k : Fin T.b) (z : Fin (slots T) → K)
    (hz : ∀ j, z j ∈ univ.image (fun i : Fin t ↦ (f (.inr (i,u))).2 k)) :
    ∃ (i : Chart T) (x : Input i → K), (fun j ↦ aeval x (chartPoly T u i j)) = Sum.elim z c := by
  have hs (j : Fin (slots T)) : ∃ i : Fin t, (f (.inr (i,u))).2 k = z j := by
    obtain ⟨i, _, hi⟩ := mem_image.mp (hz j)
    exact ⟨i, hi⟩
  choose q hq using hs
  obtain ⟨p, μ, hμ⟩ := pad_selector q hst
  obtain ⟨i, x, hx⟩ := copy_charts T c l f p μ u k
  have he : (fun j ↦ (f (.inr (p (μ j),u))).2 k) = z := funext fun j ↦ by rw [hμ, hq]
  exact ⟨i, x, he ▸ hx⟩

/-- A single generic coefficient condition and a single power work in every extension field,
simultaneously for every root tuple and level. Only copies disjoint off the roots are used. -/
theorem free_certificate (T : Tpl) (u : T.I) :
    ∃ (g : MvPolynomial (Coeff T) (ZMod 2)) (t : ℕ), g ≠ 0 ∧ 0 < t ∧
      ∀ {K : Type} [Field K] [Algebra (ZMod 2) K] (c : Coeff T → K), aeval c g ≠ 0 →
        ∀ l : Fin T.a → K, (T.power t).Free (levelGraph (system T c) l) := by
  obtain ⟨g, D, hg, hgrid⟩ := generic_grid_bound (fun i : Chart T ↦ Input i) (input_lt T) (chartPoly T u)
  let t := max (slots T) (2 * D ^ T.b + 1)
  have hst : slots T ≤ t := le_max_left ..
  have hlarge : 2 * D ^ T.b < t := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
  refine ⟨g, t, hg, Nat.zero_lt_of_lt hlarge, ?_⟩
  intro K _ _ c hc l ⟨f⟩
  let w : Fin t ↪ Host T.b K := ⟨fun j ↦ f (.inr (j,u)), fun _ _ h ↦
    (Prod.mk.inj (Sum.inr.inj (f.injective h))).1⟩
  apply hlarge.not_ge
  refine packing_size w (fun k ↦ hgrid c hc _ ?_)
  exact copy_covers_grid T c l hst f u k

end
end Ex571.Lower
