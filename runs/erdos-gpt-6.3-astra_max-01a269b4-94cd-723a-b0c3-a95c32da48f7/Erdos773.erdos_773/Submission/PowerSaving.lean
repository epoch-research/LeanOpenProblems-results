import Submission.SidonSeq
import Submission.SidonInput
import Submission.Gram
import Submission.Inverse
import Submission.Transfer

/-! # A power saving for Sidon sets of squares

## Road map

* `SidonSeq` and `SidonInput`: failure of a power saving gives intervals
  `[1,M]` with sets of density `M^(-o(1))` whose squares are Sidon.
  Round up the ambient interval to `N = R^(2D)` with `D` large and fixed.
  In `Soft` we measure sizes along an ultrafilter: `Mild` means bounded by
  every positive power of `R`, `Tiny` means bounded by a negative power.
* `Data`: for `p = (c,d)` in a square shell of radius `R` and `a = (u,v)`,
  multiply `u + iv` by `c - id` and `c + id`, obtaining `x + iw` and
  `y + iz` respectively. Thus `x² + w² = y² + z²`. The form `L` averages
  `f₁(x) conj(f₂(y)) conj(f₃(z)) f₄(w)` with multiplier `W(p)`, omitting
  both trivial pairings of the squares. It vanishes on the root indicator.
* `Gram`: construct a real, signed, symmetric weight for which `L(g,g,f,f)`
  is bounded below by a positive constant times `|mean g * mean f|²`, up to
  tiny error, when the functions are structured. Here structure means a
  mild linear combination of ordinary quadratic phases times envelopes
  varying slowly on the scale `N`. `Resonance` uses Weyl inversion to
  identify all significant interactions. After removing a common radial
  phase, `GMSpatial` realizes these interactions as inner products of
  rotation averages. This uses joint sampling of angles and modular
  Gaussian units (`GMAngular`), with high modes handled by van der Corput.
* `Inverse`: if the form is not tiny with one input bounded in normalized
  L² and the others bounded pointwise, that first input correlates with a
  structured packet. For the pointwise bounded slots, `Extraction` finds
  linked large Fourier coefficients of multiplicative differences and
  `Rigidity` forces the associated frequencies to be linear up to small
  lists. Duality reduces the remaining slot to slicing three packets.
* `Transfer`: a non-tiny violation of the lower bound yields a negative
  eigenvalue after fixing one input. The inverse theorem allows greedy
  approximation of its eigenvector by a packet sum without losing the
  violation. Repeat in the other input, contradicting `Gram`. The lower
  bound therefore applies to the root indicator itself.
-/
noncomputable section
namespace E773
open Filter

private theorem no_counter_input [Scale] : ¬ CounterInput := by
  rintro ⟨f,hf,hμ,hL⟩
  obtain ⟨W,c,hw,hs,hc,hg⟩ := exists_gram
  have hd := transfer_gram hw hs (inverse_lattice hw hs) hg hf hf
  apply not_tiny_mul (not_tiny_mul (not_tiny_rc hc.ne') (not_tiny_pow hμ 2)) (not_tiny_pow hμ 2)
  apply hd.mono (mul_nonneg (mul_nonneg (show 0 ≤ rc c from val_nonneg fun _ => hc.le)
    (sq_nonneg _)) (sq_nonneg _))
  to_ev
  filter_upwards [veq.mp (hL W)] with i hi
  rw [norm_eq_zero.mp hi, Complex.zero_re, sub_zero]
  exact le_max_left _ _

/-- There is a fixed positive saving in the exponent, for every sufficiently large `n`. -/
theorem power_saving : ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (Finset.maxSidonSubsetCard ((Finset.Icc 1 n).image (fun j : ℕ => j ^ 2)) : ℝ) <
      (n:ℝ) ^ (1 - ε) := by
  change Saving
  by_contra h
  obtain ⟨s,m,hm,hb⟩ := big_sequence h
  exact no_counter_input (sidon_input m hm hb)

end E773
