import Submission.X.Hyperbola
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}
namespace Pole

lemma split {b c d σ : ℕ → ℝ} {w : Node → Touch l}
    (hp : Correct z p) (huv : V₀ (w 0) ≠ V₀ (w 1))
    (hb : ∀ j, Bd z.time (fun i => coeff b c d p (w j) i / σ i)) :
    ∃ (A B : ℕ → ℝ) (a b' : ℝ), Tendsto A z.U (𝓝 a) ∧ Tendsto B z.U (𝓝 b') ∧
      ∀ f : Touch l, ∀ i, coeff b c d p f i / σ i = A i + B i * v₀ p f i +
        c i / (z.r i * σ i) * (t₀ p f i - projected p (w 0) (w 1) f i) := by
  let A := fun i => (b i + c i * chordOff p (w 0) (w 1) i / z.r i) / σ i
  let B := fun i => (c i * a.s + d i + c i * chordSlope p (w 0) (w 1) i / z.r i) / σ i
  have he (f : Touch l) (i : ℕ) : coeff b c d p f i / σ i = A i + B i * v₀ p f i +
      c i / (z.r i * σ i) * (t₀ p f i - projected p (w 0) (w 1) f i) := by
    have hx : (p i (f.e i)).1 = t₀ p f i / z.r i + a.s * v₀ p f i := by
      rw [t₀, tangent, mul_div_cancel_left₀ _ (z.pos i).ne']
      exact (sub_add_cancel _ _).symm
    rw [coeff, hx, projected, div_mul_eq_div_div]
    dsimp only [A, B, v₀, yAt]
    ring
  -- At either endpoint the chord residual vanishes, so the sample bounds transfer.
  have hbd (j : Node) (hj : ∀ᶠ i in z.U,
      projected p (w 0) (w 1) (w j) i = t₀ p (w j) i) :
      Bd z.time (fun i => A i + B i * v₀ p (w j) i) := by
    obtain ⟨K, hK⟩ := hb j
    refine ⟨K, ?_⟩
    filter_upwards [hK, hj] with i hi hij
    rwa [he, hij, sub_self, mul_zero, add_zero] at hi
  have h₀ := vel hp (w 0)
  have h₁ := vel hp (w 1)
  obtain ⟨a', b', ha, hb'⟩ := Ve.affine_samples h₀ h₁ huv
    (hbd 0 (Eventually.of_forall fun i => sub_add_cancel _ _)) (hbd 1 (by
      filter_upwards [(h₁.sub h₀).eventually_ne (sub_ne_zero.mpr huv.symm)] with i hi
      have hs : chordSlope p (w 0) (w 1) i * (v₀ p (w 1) i - v₀ p (w 0) i) =
          t₀ p (w 1) i - t₀ p (w 0) i := div_mul_cancel₀ _ hi
      rw [projected, chordOff]
      linear_combination hs))
  exact ⟨A, B, a', b', ha, hb', he⟩

end Pole
end Erdos104.Flex
