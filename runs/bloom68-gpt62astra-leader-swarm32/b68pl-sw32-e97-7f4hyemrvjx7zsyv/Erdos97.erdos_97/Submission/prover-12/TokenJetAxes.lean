import Submission.TokenJet
import Submission.TokenPhysicalRat

/-! Exposing all perturbed product points from their prefix moments and base vertices. -/
namespace TokenJetAxes
open Complex Filter
open scoped Topology

noncomputable section

theorem exposed {A J : Type*} [Finite A] [Fintype J] {m : ℕ}
    (σ : A → J → Fin m) (n : ℂ) (g : Fin m → ℂ) (η lam : Fin m → ℝ)
    (x : ℝ → J → Fin m → ℝ) (d : J → Fin m → ℝ) (hn : n.re = 1)
    (hη : ∀ l, η l ≠ 0) (hx : ∀ j l, Tendsto (fun e => x e j l) (𝓝[>] 0) (𝓝 (d j l))) :
    let B := fun i => ∏ j, ∏ l ∈ Finset.Iio (σ i j), g l
    let T := fun i => ∑ j, ∑ l ∈ Finset.Iio (σ i j), d j l
    let H := fun i => ∑ j, ∑ l ∈ Finset.Iio (σ i j), ((1 - 1 / η l) * (d j l)^2 - 2*lam l*η l)
    let P := fun e i => ∏ j, ∏ l ∈ Finset.Iio (σ i j), (g l * TokenJet.factor n (η l) (lam l) e (x e j l))
    (∀ i, B i ≠ 0) →
      (∀ i j, B j ≠ B i → ((B j / B i - 1)/n).re < 0) →
      (∀ i j, i ≠ j → B j = B i → H j - H i < (T j - T i)^2) →
      ∀ᶠ e in 𝓝[>] 0, ∃ u v : A → ℝ, ∀ i j, i ≠ j →
        u i*(P e j).re + v i*(P e j).im < u i*(P e i).re + v i*(P e i).im := by
  intro B T H P hb cross same
  have he : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hj := fun i => TokenJet.prefix_chart (σ i) id n g η lam x d hn hη he hx
  choose u v V hu hv hV hch using hj
  have hn' : n ≠ 0 := by intro h; rw [h, zero_re] at hn; exact zero_ne_one hn
  apply TokenPhysicalRat.eventually_axes (B := B) (P := P) (T := T) (H := H) (R := V)
    (t := fun e i => u i e) (r := fun e i => v i e) hn' hb hu hv hV cross same
  intro i
  apply Eventually.of_forall
  intro e
  simpa only [TokenPhysicalRat.chart, mul_assoc, id_eq] using hch i e

end
end TokenJetAxes
