import FormalConjecturesUtil

/-! # An approximate-Jacobian contraction certificate for square quadratic systems -/

namespace ApproxRoot

open Matrix
open scoped NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- ℓ∞ matrix bound written in a form directly checkable using rational arithmetic. -/
theorem norm_mulVec_of_rows {M : Matrix ι ι ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hM : ∀ i, ∑ j, |M i j| ≤ r) (x : ι → ℝ) : ‖M *ᵥ x‖ ≤ r * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hr (norm_nonneg _))).mpr
  intro i
  change ‖∑ j, M i j * x j‖ ≤ r * ‖x‖
  calc
    _ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |M i j| * ‖x‖ := by
      apply Finset.sum_le_sum; intro j _
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ = (∑ j, |M i j|) * ‖x‖ := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

/-- Produces a root of `R + Jx + Q(x,x)` with all coordinates in `[-ε,ε]`.
The rational approximate inverse `K` does not need a supplied determinant or exact inverse. -/
theorem root {K J : Matrix ι ι ℝ} {R : ι → ℝ}
    (Q : (ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (γ : ℝ) (hγ : 0 ≤ γ) (Qnorm : ∀ x y, ‖Q x y‖ ≤ (‖x‖ * ‖y‖) * γ)
    (Qdiff : ∀ x y, Q x x - Q y y = Q x (x-y) + Q (x-y) y)
    (ε κ η : ℝ) (hε : 0 < ε) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (Kbd : ∀ i, ∑ j, |K i j| ≤ κ)
    (Ebd : ∀ i, ∑ j, |(1 - K*J) i j| ≤ η)
    (hstart : ∀ i, |(K *ᵥ R) i| ≤ ε / 2) (hcon : η + 2 * κ * ε * γ ≤ 1/2) :
    ∃ x : ι → ℝ, (∀ i, |x i| ≤ ε) ∧ R + J *ᵥ x + Q x x = 0 := by
  classical
  let E := 1 - K*J
  have eV := norm_mulVec_of_rows hη Ebd
  have kV := norm_mulVec_of_rows hκ Kbd
  have rV : ‖K *ᵥ R‖ ≤ ε / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => by simpa [Real.norm_eq_abs] using hstart i)
  let f (x : ι → ℝ) : ι → ℝ := E *ᵥ x - K *ᵥ R - K *ᵥ (Q x x)
  have hQ (x y : ι → ℝ) (hx : ‖x‖ ≤ ε) (hy : ‖y‖ ≤ ε) :
      ‖Q x x - Q y y‖ ≤ (2 * ε * γ) * ‖x-y‖ := by
    rw [Qdiff]
    calc
      _ ≤ ‖Q x (x - y)‖ + ‖Q (x - y) y‖ := norm_add_le ..
      _ ≤ (‖x‖ * ‖x-y‖)*γ + (‖x-y‖ * ‖y‖)*γ := add_le_add (Qnorm ..) (Qnorm ..)
      _ ≤ (ε * ‖x-y‖)*γ + (‖x-y‖ * ε)*γ := by gcongr
      _ = _ := by ring
  have hLip (x y : ι → ℝ) (hx : ‖x‖ ≤ ε) (hy : ‖y‖ ≤ ε) :
      ‖f x - f y‖ ≤ (1/2:ℝ) * ‖x-y‖ := by
    have eqn : f x - f y = E *ᵥ (x-y) - K *ᵥ (Q x x - Q y y) := by
      simp only [f, Matrix.mulVec_sub]; abel
    rw [eqn]
    calc
      _ ≤ ‖E *ᵥ (x-y)‖ + ‖K *ᵥ (Q x x - Q y y)‖ := norm_sub_le ..
      _ ≤ η * ‖x-y‖ + κ * ‖Q x x - Q y y‖ := add_le_add (eV _) (kV _)
      _ ≤ η * ‖x-y‖ + κ * ((2 * ε * γ) * ‖x-y‖) := by gcongr; exact hQ x y hx hy
      _ = (η + 2 * κ * ε * γ) * ‖x-y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcon (norm_nonneg _)
  have hQ00 : Q 0 0 = 0 := norm_eq_zero.mp (le_antisymm (by simpa using Qnorm 0 0) (norm_nonneg _))
  have f0 : ‖f 0‖ ≤ ε/2 := by
    simpa [f, hQ00] using rV
  let S : Set (ι → ℝ) := Metric.closedBall 0 ε
  have memS (x : ι → ℝ) : x ∈ S ↔ ‖x‖ ≤ ε := by simp [S, Metric.mem_closedBall]
  have hmap : Set.MapsTo f S S := by
    intro x hx; apply (memS _).2
    have hx' := (memS _).mp hx
    have hr := hLip x 0 hx' (by simpa using hε.le)
    simp only [sub_zero] at hr
    linarith [norm_le_norm_sub_add (f x) (f 0)]
  have hc : ContractingWith (1/2 : ℝ≥0) (hmap.restrict f S S) := by
    constructor
    · norm_num
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (f x.val) (f y.val) ≤ ((1/2:ℝ≥0):ℝ) * dist x.val y.val
    simpa [dist_eq_norm] using hLip x.val y.val ((memS _).mp x.property) ((memS _).mp y.property)
  obtain ⟨v,hv,hfv,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmap hc
    (x := 0) ((memS _).2 (by simpa using hε.le)) (edist_ne_top _ _)
  have fixeq : E *ᵥ v - K *ᵥ R - K *ᵥ (Q v v) = v := hfv
  have hKv : K *ᵥ (R + J *ᵥ v + Q v v) = 0 := by
    simp only [E, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at fixeq
    rw [Matrix.mulVec_add, Matrix.mulVec_add]
    calc
      _ = v - (v - K *ᵥ (J *ᵥ v) - K *ᵥ R - K *ᵥ Q v v) := by abel
      _ = 0 := by rw [fixeq, sub_self] 
  have small : η < 1 := by nlinarith [mul_nonneg (mul_nonneg hκ hε.le) hγ]
  have hmono : Function.Injective (K*J).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro z hz
    have h := eV z
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hz, sub_zero] at h
    exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))
  have hsur := LinearMap.injective_iff_surjective.mp hmono
  rw [Matrix.mulVecLin_mul] at hsur
  change Function.Surjective (K.mulVecLin ∘ J.mulVecLin) at hsur
  have hkinj : Function.Injective K.mulVecLin := LinearMap.injective_iff_surjective.mpr hsur.of_comp
  refine ⟨v, fun i => ?_, ?_⟩
  · exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) ((memS _).mp hv)
  · apply hkinj
    simpa [Matrix.mulVecLin_apply] using hKv


/-- A row is a squared elliptical norm of two linear forms minus four. -/
def residual {S : Type*} [CommRing S] (A B : Matrix ι ι S) (c : ι → S) : ι → S :=
  fun i => ((A *ᵥ c) i)^2 + 3 * ((B *ᵥ c) i)^2 - 4

/-- Its derivative, row by row. -/
def jac {S : Type*} [CommRing S] (A B : Matrix ι ι S) (c : ι → S) : Matrix ι ι S :=
  fun i j => 2 * (A *ᵥ c) i * A i j + 6 * (B *ᵥ c) i * B i j

theorem jac_action {S : Type*} [CommRing S] (A B : Matrix ι ι S) (c v : ι → S) (i : ι) :
    (jac A B c *ᵥ v) i = 2 * (A *ᵥ c) i * (A *ᵥ v) i + 6 * (B *ᵥ c) i * (B *ᵥ v) i := by
  simp only [jac, Matrix.mulVec, dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- Exact existence certificate using an approximate inverse, requiring only matrix products and
ℓ1 row bounds. All the hypotheses are rational if `A,B,c,K` and the scalar bounds are rational. -/
theorem square_root (A B K : Matrix ι ι ℝ) (c : ι → ℝ) (ε κ η α β : ℝ)
    (hε : 0 < ε) (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : ∀ i, ∑ j, |A i j| ≤ α) (hB : ∀ i, ∑ j, |B i j| ≤ β)
    (hK : ∀ i, ∑ j, |K i j| ≤ κ)
    (hE : ∀ i, ∑ j, |(1 - K * jac A B c) i j| ≤ η)
    (hr : ∀ i, |(K *ᵥ residual A B c) i| ≤ ε/2)
    (hsmall : η + 2 * κ * ε * (α^2 + 3*β^2) ≤ 1/2) :
    ∃ x : ι → ℝ, (∀ i, |x i - c i| ≤ ε) ∧ ∀ i, ((A *ᵥ x) i)^2 + 3*((B *ᵥ x) i)^2 = 4 := by
  let Q (x y : ι → ℝ) (i : ι) := (A *ᵥ x) i * (A *ᵥ y) i + 3 * (B *ᵥ x) i * (B *ᵥ y) i
  have hAn (x : ι → ℝ) (i : ι) : |(A *ᵥ x) i| ≤ α * ‖x‖ :=
    (norm_le_pi_norm (A *ᵥ x) i).trans (norm_mulVec_of_rows hα hA x)
  have hBn (x : ι → ℝ) (i : ι) : |(B *ᵥ x) i| ≤ β * ‖x‖ :=
    (norm_le_pi_norm (B *ᵥ x) i).trans (norm_mulVec_of_rows hβ hB x)
  have Qnorm (x y : ι → ℝ) : ‖Q x y‖ ≤ ‖x‖ * ‖y‖ * (α^2 + 3 * β^2) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr; intro i
    dsimp only [Q]; rw [Real.norm_eq_abs]
    calc
      _ ≤ |(A *ᵥ x) i * (A *ᵥ y) i| + |3 * (B *ᵥ x) i * (B *ᵥ y) i| := abs_add_le ..
      _ ≤ (α * ‖x‖) * (α * ‖y‖) + 3 * (β * ‖x‖) * (β * ‖y‖) := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]; gcongr <;> first | apply hAn | apply hBn
      _ = _ := by ring
  have Qdiff (x y : ι → ℝ) : Q x x - Q y y = Q x (x-y) + Q (x-y) y := by
    ext i; simp only [Q, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]; ring
  obtain ⟨v,hv,heq⟩ := root Q (α^2+3*β^2) (by positivity) Qnorm Qdiff ε κ η hε hκ hη hK hE hr hsmall
  refine ⟨c+v, fun i => by simpa using hv i, fun i => ?_⟩
  have eqi := congrFun heq i
  simp only [residual, Pi.add_apply, Pi.zero_apply, jac_action, Q] at eqi
  simp only [Matrix.mulVec_add, Pi.add_apply]
  nlinarith only [eqi]

end ApproxRoot
