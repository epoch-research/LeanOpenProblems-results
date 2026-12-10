import FormalConjecturesUtil

/-! # Centered Laplace exponent for a sparse gated Bernoulli graph

After fixing a bipartition and applying the finite-product bound, the exponent is
`∑ i, p i * (exp (inner i) - 1)` with `inner i = ∑ j, q j * (exp (m*t*w i j)-1)/m`.
We exploit the small maximum expected degree and isolate the rare large weights;
a small fixed tilt suffices on the remaining, bounded weights. The tilt is signed.
-/

open Finset Filter
open scoped Topology

namespace Erdos66.GatedExponent

private lemma abs_exp_rough {x A : ℝ} (h : |x| ≤ A) :
    |Real.exp x - 1| ≤ Real.exp A - 1 := by
  apply abs_le.mpr
  exact ⟨by linarith [(abs_le.mp h).1, Real.add_one_le_exp x, Real.add_one_le_exp A],
    by linarith [Real.exp_le_exp.mpr (abs_le.mp h).2]⟩

private lemma exp_le_tan {x A : ℝ} (h : |x| ≤ A) :
    Real.exp x - 1 ≤ x + (Real.exp A - 1) * |x| := by
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at ht
  calc
    _ ≤ x + (Real.exp x - 1)*x := by linarith only [ht]
    _ ≤ x + |Real.exp x - 1| * |x| := by rw [← abs_mul]; exact add_le_add_right (le_abs_self _) _
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (abs_exp_rough h) (abs_nonneg x))

private lemma abs_exp_scale {x A : ℝ} (h : |x| ≤ A) :
    |Real.exp x - 1| ≤ |x| * Real.exp A := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hA := Real.one_le_exp (le_trans (abs_nonneg x) h)
    have h1 : |x| ≤ |x| *Real.exp A := by simpa using mul_le_mul_of_nonneg_left hA (abs_nonneg x)
    linarith [(abs_le.mp (show |x| ≤ |x| from le_rfl)).1, Real.add_one_le_exp x]
  · linarith [exp_le_tan h, le_abs_self x]

/-- Jensen-inflated exponential of one edge, with its constant part removed. -/
noncomputable def tilt (m t x : ℝ) := (Real.exp (m*t*x) - 1) / m

/-- The edge error after subtracting its linear term, also accounting for the
second exponentiation in the left-vertex Bernoulli MGF. -/
theorem tilt_with_outer {m t x G γ : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hxG : x ≤ G)
    (hγ : 0 ≤ γ) :
    tilt m t x + (Real.exp γ - 1) * |tilt m t x| ≤
      t*x + |t| *x*(Real.exp (γ + m* |t| *G)-1) := by
  have hr : |m*t*x| = m* |t| *x := by simp [abs_mul, abs_of_pos hm, abs_of_nonneg hx]
  have hd : |m*t*x| ≤ m* |t| *G := hr ▸ mul_le_mul_of_nonneg_left hxG (by positivity)
  have ht : tilt m t x ≤ t*x + |t| *x*(Real.exp (m* |t| *G)-1) := by
    unfold tilt
    apply (div_le_iff₀ hm).mpr
    have he := exp_le_tan hd
    rw [hr] at he
    linarith
  have ha : |tilt m t x| ≤ |t| *x*Real.exp (m* |t| *G) := by
    simp only [tilt, abs_div, abs_of_pos hm]
    apply (div_le_iff₀ hm).mpr
    have he := abs_exp_scale hd
    rw [hr] at he
    linarith
  have hnon := sub_nonneg.mpr (Real.one_le_exp hγ)
  calc
    _ ≤ (t*x + |t| *x*(Real.exp (m* |t| *G)-1)) +
        (Real.exp γ-1) * (|t| *x*Real.exp (m* |t| *G)) := add_le_add ht (mul_le_mul_of_nonneg_left ha hnon)
    _ = _ := by rw [Real.exp_add]; ring

open scoped Classical in
/-- Row numerators of the rare-edge mean; pay for a large weight only once. -/
noncomputable def heavy {V : Type*} (J : Finset V) (q w : V → ℝ) (G : ℝ) :=
  ∑ j ∈ J, if G < w j then q j*w j else 0

noncomputable def inner {V : Type*} (J : Finset V) (q w : V → ℝ) (m t : ℝ) :=
  ∑ j ∈ J, q j * tilt m t (w j)

noncomputable def mass {V : Type*} (J : Finset V) (q w : V → ℝ) :=
  ∑ j ∈ J, q j*w j

/-- A direct star bound from the sum of marginal probabilities of the nonzero
neighbors. Thus no cost is charged for the formally present zero-weight edges. -/
theorem inner_abs_le {V : Type*} (J : Finset V) (q w : V → ℝ) {m t K d : ℝ}
    (hm : 0 < m) (hq : ∀ j ∈ J, 0 ≤ q j) (hw : ∀ j ∈ J, 0 ≤ w j ∧ w j ≤ K)
    (hdeg : (∑ j ∈ J, if w j ≠ 0 then q j else 0) ≤ d) :
    |inner J q w m t| ≤ d * Real.exp (m* |t| *K) / m := by
  classical
  unfold inner
  calc
    _ ≤ ∑ j ∈ J, |q j * tilt m t (w j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ J, (if w j ≠ 0 then q j else 0) * (Real.exp (m* |t| *K)/m) := by
      apply sum_le_sum
      intro j hj
      by_cases hz : w j = 0
      · simp [hz, tilt]
      · simp only [hz, ne_eq, not_false_eq_true, if_true, abs_mul, abs_of_nonneg (hq j hj)]
        apply mul_le_mul_of_nonneg_left _ (hq j hj)
        rw [tilt, abs_div, abs_of_pos hm]
        apply div_le_div_of_nonneg_right _ hm.le
        apply le_trans (abs_exp_rough ?_) (by linarith)
        simpa only [abs_mul, abs_of_pos hm, abs_of_nonneg (hw j hj).1] using
          mul_le_mul_of_nonneg_left (hw j hj).2 (show 0 ≤ m* |t| by positivity)
    _ ≤ _ := by rw [← sum_mul, mul_div_assoc]; gcongr

/-- The centered error for one row. The full expected mass is multiplied only
by a light-weight correction, and the heavy-weight exponential by the heavy mass. -/
theorem inner_exp_le {V : Type*} (J : Finset V) (q w : V → ℝ) {m t G K γ : ℝ}
    (hm : 0 < m) (hG : 0 ≤ G) (hγ : 0 ≤ γ) (hq : ∀ j ∈ J, 0 ≤ q j)
    (hw : ∀ j ∈ J, 0 ≤ w j ∧ w j ≤ K) (hi : |inner J q w m t| ≤ γ) :
    Real.exp (inner J q w m t)-1 ≤
      t * mass J q w + |t| * ((Real.exp (γ + m* |t| *G) - 1)*mass J q w +
        Real.exp (γ + m* |t| *K)*heavy J q w G) := by
  classical
  have hE := sub_nonneg.mpr (Real.one_le_exp hγ)
  let A := Real.exp (γ + m* |t| *G)-1
  let B := Real.exp (γ + m* |t| *K)
  have hA : 0 ≤ A := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hsingle (j) (hj : j ∈ J) :
      tilt m t (w j) + (Real.exp γ - 1)* |tilt m t (w j)| ≤
        t*w j + |t| *w j*(A + if G < w j then B else 0) := by
    by_cases hg : G < w j
    · rw [if_pos hg]
      exact (tilt_with_outer hm (hw j hj).1 (hw j hj).2 hγ).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (by dsimp [A, B] at *; linarith) (mul_nonneg (abs_nonneg t) (hw j hj).1)) _)
    · simpa [hg, A] using (tilt_with_outer (t := t) hm (hw j hj).1 (le_of_not_gt hg) hγ)
  calc
    _ ≤ inner J q w m t + (Real.exp γ-1)* |inner J q w m t| := exp_le_tan hi
    _ ≤ inner J q w m t + (Real.exp γ-1) * ∑ j ∈ J, |q j * tilt m t (w j)| := by
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hE
    _ = ∑ j ∈ J, q j * (tilt m t (w j) + (Real.exp γ-1)* |tilt m t (w j)|) := by
      rw [inner, Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro j hj; rw [abs_mul, abs_of_nonneg (hq j hj)]; ring
    _ ≤ ∑ j ∈ J, q j * (t*w j + |t| *w j*(A + if G < w j then B else 0)) :=
      sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hsingle _ hj) (hq j hj)
    _ = _ := by
      simp only [mass, heavy, mul_add, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib]
      apply sum_congr rfl; intro j hj; by_cases hg : G < w j <;> simp [hg, A, B] <;> ring

/-- Scalar part of the sparse Bernoulli upper bound after bipartition pruning
and two factorizations; accepts varying neighborhoods at every left vertex. -/
theorem exponent_le {U V : Type*} (I : Finset U) (J : U → Finset V) (p : U → ℝ)
    (q w : U → V → ℝ) {m t G K γ : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (hγ : 0 ≤ γ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hq : ∀ i ∈ I, ∀ j ∈ J i, 0 ≤ q i j)
    (hw : ∀ i ∈ I, ∀ j ∈ J i, 0 ≤ w i j ∧ w i j ≤ K)
    (hi : ∀ i ∈ I, |inner (J i) (q i) (w i) m t| ≤ γ) :
    (∑ i ∈ I, p i*(Real.exp (inner (J i) (q i) (w i) m t)-1)) ≤
      t * (∑ i ∈ I, p i * mass (J i) (q i) (w i)) + |t| *
        ((Real.exp (γ + m* |t| *G)-1) * (∑ i ∈ I, p i * mass (J i) (q i) (w i)) +
          Real.exp (γ + m* |t| *K) * ∑ i ∈ I, p i * heavy (J i) (q i) (w i) G) := by
  calc
    _ ≤ ∑ i ∈ I, p i*(t * mass (J i) (q i) (w i) + |t| *
        ((Real.exp (γ + m* |t| *G)-1) * mass (J i) (q i) (w i) +
        Real.exp (γ + m* |t| *K) * heavy (J i) (q i) (w i) G)) :=
      sum_le_sum fun i h ↦ mul_le_mul_of_nonneg_left (inner_exp_le _ _ _ hm hG hγ (hq i h) (hw i h) (hi i h)) (hp i h)
    _ = _ := by
      simp only [mul_add, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring

/-- Concrete small positive tilt, left-row radius, and allowable normalized
heavy exponential mean. All three depend only on the *light* parameters and
on the accuracy, not on the maximum growing weight. -/
theorem choose_tilt {m G C ε : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∃ r : ℝ, 0 < r ∧ ∃ h : ℝ, 0 < h ∧
    ∀ {L γ t K z u : ℝ}, 0 ≤ L → 0 ≤ K → 0 ≤ γ → γ ≤ r → |t| ≤ T → z ≤ C*L →
      0 ≤ u → Real.exp (m*T*K)*u ≤ h*L →
      (Real.exp (γ + m* |t| *G)-1)*z + Real.exp (γ + m* |t| *K)*u ≤ ε*L := by
  let a := ε/(2*(C+1))
  have ha : 0 < a := by dsimp [a]; positivity
  let r := Real.log (1+a)/2
  have hr : 0 < r := half_pos (Real.log_pos (by linarith))
  let T := r/(m*G+1)
  have hd : 0 < m*G+1 := by positivity
  have hT : 0 < T := div_pos hr hd
  let h := ε/(2*Real.exp r)
  refine ⟨T,hT,r,hr,h,by dsimp [h]; positivity, ?_⟩
  intro L γ t K z u hL hK hγ hγr ht hz hu hu'
  have hTmul := div_mul_cancel₀ r hd.ne'
  have hlt : γ + m* |t| *G ≤ Real.log (1+a) := by
    have aux := mul_le_mul_of_nonneg_right ht (mul_nonneg hm.le hG)
    change T*(m*G+1) = r at hTmul
    have hrEq : 2*r = Real.log (1+a) := by dsimp [r]; ring
    linarith
  have hLE := Real.exp_le_exp.mpr hlt
  rw [Real.exp_log (by linarith : 0 < 1+a)] at hLE
  have hz1 : (Real.exp (γ + m* |t| *G)-1)*z ≤ a*(C*L) :=
    (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr (Real.one_le_exp (by positivity)))).trans
      (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC hL))
  have hr' : Real.exp (γ + m* |t| *K) ≤ Real.exp r * Real.exp (m*T*K) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; gcongr
  have hu1 : Real.exp (γ + m* |t| *K)*u ≤ Real.exp r*(h*L) :=
    (mul_le_mul_of_nonneg_right hr' hu).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu' (Real.exp_pos _).le)
  have heq : Real.exp r*h = ε/2 := by dsimp [h]; field_simp
  have hac : a*C ≤ ε/2 := by
    have hden : 0 < 2*(C+1) := by positivity
    have eqn := div_mul_cancel₀ ε hden.ne'
    change a*(2*(C+1)) = ε at eqn
    linarith
  calc
    _ ≤ a*(C*L) + Real.exp r*(h*L) := add_le_add hz1 hu1
    _ = (a*C + Real.exp r*h)*L := by ring
    _ ≤ ε*L := mul_le_mul_of_nonneg_right (by linarith) hL

/-- A sublinear growing cap cannot outweigh an exponential coarse sparsity
reserve. This estimate is used for the left-row exponent. -/
theorem sparse_exp_vanish {w K d : ℕ → ℝ} {g : ℝ} (hg : 0 < g)
    (hw : Tendsto w atTop atTop) (hK : Tendsto (fun k ↦ K k / w k) atTop (𝓝 0))
    (hd : ∀ᶠ k in atTop, 0 ≤ d k ∧ d k ≤ Real.exp (-g*w k)) (A : ℝ) :
    Tendsto (fun k ↦ d k * Real.exp (A*K k)) atTop (𝓝 0) := by
  have hs := (show Tendsto (fun k ↦ A*(K k / w k)) atTop (𝓝 0) by simpa using hK.const_mul A)
  have htop := Tendsto.const_mul_atTop_of_neg (show -g/2 < 0 by linarith) hw
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp htop)
  · filter_upwards [hd] with k hk; exact mul_nonneg hk.1 (Real.exp_pos _).le
  · filter_upwards [hd, hw.eventually_gt_atTop 0, hs.eventually_lt_const (half_pos hg)] with k hk hkw hkq
    rw [← mul_div_assoc] at hkq
    calc
      _ ≤ Real.exp (-g*w k) * Real.exp (A*K k) := mul_le_mul_of_nonneg_right hk.2 (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(div_lt_iff₀ hkw).mp hkq])

/-- Uniform asymptotic parameter extraction over *all* actual row and cut
means. `d` bounds the expected degree, `H` is the pre-tilt heavy-mean
majorant and `K` is the maximal edge weight. -/
theorem eventually_tilt {L K d H : ℕ → ℝ} {m G C ε : ℝ} (hm : 0 < m) (hG : 0 ≤ G)
    (hC : 0 ≤ C) (hε : 0 < ε) (hL : ∀ᶠ k in atTop, 0 < L k ∧ 0 ≤ K k)
    (hd : ∀ A > (0 : ℝ), Tendsto (fun k ↦ d k * Real.exp (A*K k)) atTop (𝓝 0))
    (hH : ∀ A > (0 : ℝ), Tendsto (fun k ↦ (Real.exp (A*K k)*H k) / L k) atTop (𝓝 0)) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ k in atTop, ∀ {γ t z u : ℝ}, 0 ≤ γ →
      γ ≤ d k * Real.exp (m*T*K k) / m → |t| ≤ T → z ≤ C * L k → 0 ≤ u → u ≤ H k →
      (Real.exp (γ + m* |t| *G)-1)*z + Real.exp (γ + m* |t| *K k)*u ≤ ε * L k := by
  obtain ⟨T,hT,r,hr,h,hh,b⟩ := choose_tilt hm hG hC hε
  have hg : Tendsto (fun k ↦ d k * Real.exp (m*T*K k) / m) atTop (𝓝 0) := by
    simpa using (hd (m*T) (mul_pos hm hT)).div_const m
  refine ⟨T, hT, ?_⟩
  filter_upwards [hL, hg.eventually_lt_const hr, (hH (m*T) (mul_pos hm hT)).eventually_lt_const hh]
    with k hk hkr hkh
  intro γ t z u hγ γu ht hz hu hu'
  exact b hk.1.le hk.2 hγ (γu.trans hkr.le) ht hz hu ((mul_le_mul_of_nonneg_left hu'
    (Real.exp_pos _).le).trans ((div_lt_iff₀ hk.1).mp hkh).le)

end Erdos66.GatedExponent
