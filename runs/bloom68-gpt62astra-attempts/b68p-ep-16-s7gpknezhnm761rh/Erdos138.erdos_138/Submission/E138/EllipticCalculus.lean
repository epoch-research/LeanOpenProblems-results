import Submission.E138.EllipticBasic

/-! Directional differentiation is done on the real line. In particular `h` in
`deriv2_line` is an arbitrary *constant*, not a function to be differentiated. -/
namespace E138.Elliptic
noncomputable section
open scoped BigOperators
variable {m : ℕ}

private structure Jet (f p q : ℝ → ℝ) : Prop where
  first : ∀ t, HasDerivAt f (p t) t
  second : ∀ t, HasDerivAt p (q t) t

private theorem jet_mul {f p q g r l : ℝ → ℝ} (hf : Jet f p q) (hg : Jet g r l) :
    Jet (fun t => f t * g t) (fun t => p t * g t + f t * r t)
      (fun t => q t * g t + 2 * (p t * r t) + f t * l t) := by
  constructor
  · intro t; exact (hf.first t).mul (hg.first t)
  · intro t
    rw [show q t * g t + 2 * (p t * r t) + f t * l t =
      (q t * g t + p t * r t) + (p t * r t + f t * l t) by ring]
    exact ((hf.second t).mul (hg.first t)).add ((hf.first t).mul (hg.second t))

private def Twice (f q : ℝ → ℝ) : Prop := ∃ p, Jet f p q

private theorem twice_const_mul (k : ℝ) {f q : ℝ → ℝ} (h : Twice f q) :
    Twice (fun t => k * f t) (fun t => k * q t) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨fun t => k * p t, fun t => (hp.first t).const_mul k, fun t => (hp.second t).const_mul k⟩

private theorem twice_sub {f q g l : ℝ → ℝ} (hf : Twice f q) (hg : Twice g l) :
    Twice (fun t => f t - g t) (fun t => q t - l t) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨r, hr⟩ := hg
  exact ⟨fun t => p t - r t, fun t => (hp.first t).sub (hr.first t),
    fun t => (hp.second t).sub (hr.second t)⟩

private theorem twice_sum {ι : Type*} [Fintype ι] {f q : ι → ℝ → ℝ}
    (hs : ∀ i, Twice (f i) (q i)) :
    Twice (fun t => ∑ i, f i t) (fun t => ∑ i, q i t) := by
  choose p hp using hs
  exact ⟨fun t => ∑ i, p i t, fun t => HasDerivAt.fun_sum (fun i _ => (hp i).first t),
    fun t => HasDerivAt.fun_sum (fun i _ => (hp i).second t)⟩

private theorem twice_deriv {f q : ℝ → ℝ} (h : Twice f q) (u : ℝ) :
    deriv (deriv f) u = q u := by
  obtain ⟨p, hp⟩ := h
  rw [show deriv f = p from funext fun t => (hp.first t).deriv]
  exact (hp.second u).deriv

private theorem jet_sine (x v : Vect m) (i : Fin m) :
    Jet (fun t => S (x + t • v) i) (fun t => C (x + t • v) i * (freq • v) i)
      (fun t => -(S (x + t • v) i * ((freq • v) i)^2)) := by
  have hang (t : ℝ) : HasDerivAt (fun u : ℝ => freq * (x + u • v) i) ((freq • v) i) t := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((((hasDerivAt_id t).mul_const (v i)).const_add (x i)).const_mul freq)
  constructor
  · intro t; exact (hang t).sin
  · intro t
    rw [show -(S (x + t • v) i * ((freq • v) i)^2) =
      (-S (x + t • v) i * (freq • v) i) * (freq • v) i by ring]
    exact (hang t).cos.mul_const ((freq • v) i)

private theorem twice_F (x v : Vect m) :
    Twice (fun t => F (x + t • v)) (fun t => -lin (S (x + t • v)) (freq • v)) := by
  have h := twice_sum (fun i => twice_const_mul (a i) ⟨_, jet_sine x v i⟩)
  simpa only [F, lin, mul_neg, Finset.sum_neg_distrib] using h

private theorem twice_G (x v : Vect m) :
    Twice (fun t => G (x + t • v))
      (fun t => ∑ i, ∑ j, raw (S (x + t • v)) (C (x + t • v)) (freq • v) i j) := by
  apply twice_sum; intro i; apply twice_sum; intro j
  have h := jet_mul (jet_sine x v i) (jet_sine x v j)
  obtain ⟨p, hp⟩ := twice_const_mul (coeff i j) ⟨_, h⟩
  refine ⟨p, hp.first, fun t => ?_⟩
  convert hp.second t using 1
  unfold raw; ring

theorem deriv2_line (x v : Vect m) (h u : ℝ) :
    deriv (deriv (fun t : ℝ => G (x + t • v) - h * F (x + t • v))) u =
      curve (S (x + u • v)) (C (x + u • v)) (freq • v) h := by
  simpa only [curve, mul_neg, sub_neg_eq_add] using
    twice_deriv (twice_sub (twice_G x v) (twice_const_mul h (twice_F x v))) u

end
end E138.Elliptic
