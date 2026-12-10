import Submission.CapLock
import Submission.CapEnergy
import Submission.CapClip

/-!
# Finite estimates for capped cleanup

`Ready` records the output of isolation followed by pruning.  Its budget is on
`D + failCount`, not merely on the number of endpoint pairs failing a test.
The estimates below keep the unordered-edge loss, the degree deficit and the
ordered arc and wedge counts in their respective normalizations.
-/

noncomputable section
namespace E713.CapClean
open Finset

open scoped Classical in
/-- A prepared spanning graph. Both error bounds use the original order `n`. -/
structure Ready {n : ℕ} (H G : SimpleGraph (Fin n)) (K : ℕ) (A κ t : ℝ) : Prop where
  le_host : G ≤ H
  degree_le : ∀ v, (G.degree v : ℝ) ≤ A * Real.sqrt n
  threshold_lo : 100 ≤ K
  threshold_hi : (K : ℝ) ≤ κ * Real.sqrt n
  locked : CapLock.Locked G K
  caps : CapEnergy.Caps G (CapLock.capacity G K)
  passOK : CapEnergy.PassOK G (CapLock.capacity G K) (CapLock.Pass G K)
  loss : (H.edgeFinset.card : ℝ) - G.edgeFinset.card ≤ t * CapClip.rate n
  errors : CapEnergy.D G + CapEnergy.failCount G (CapLock.Pass G K) ≤ t * (n : ℝ)^2

open scoped Classical in
/-- The same prepared graph has small variance, few nongeneric wedges and a
near-optimal retained edge count. -/
structure CleanAt {n : ℕ} (H G : SimpleGraph (Fin n)) (K : ℕ) (A κ ε : ℝ) : Prop
    extends Ready H G K A κ ε where
  variance_le : CapEnergy.variance G (Real.sqrt (8*(n : ℝ))) ≤ ε * (n : ℝ)^2
  nongeneric_le : CapEnergy.nongenericCount G (CapLock.capacity G K) (CapLock.Pass G K) ≤ ε * (n : ℝ)^2
  near : (Real.sqrt 8 - ε) * CapClip.rate n ≤ 2*(G.edgeFinset.card : ℝ)

open scoped Classical in
/-- Equality of the ordered-wedge statistic used by locking and the real
statistic used by the energy proof. In particular, this is not a count of
unordered pairs. -/
theorem cast_fail {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : ℕ) :
    CapEnergy.failCount G (CapLock.Pass G K) = (CapLock.failCount G K : ℝ) := by
  rw [CapLock.failCount, CapLock.wedgeSet_card_by_center]
  simp only [CapEnergy.failCount, CapEnergy.wedgeSum, CapEnergy.flag, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  apply sum_congr rfl; intro v _; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro w _
  by_cases hp : CapLock.Pass G K v x w <;> simp [hp]

/-- The finite square/arc budget in a locked residual. -/
theorem fail_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {K : ℕ} (hk : 31 ≤ K) (hl : CapLock.Locked G K) :
    CapEnergy.D G + CapEnergy.failCount G (CapLock.Pass G K) ≤
      15*CapEnergy.D G + 315740*(K : ℝ)*CapEnergy.D G + CapLock.richWedgeMass G (CapLock.Rich G) := by
  rw [cast_fail]
  have hf : (CapLock.failCount G K : ℝ) ≤ 14*CapEnergy.D G +
      315740*(K : ℝ)*CapEnergy.D G + CapLock.richWedgeMass G (CapLock.Rich G) := by
    unfold CapEnergy.D
    exact_mod_cast CapLock.failCount_le G hk hl
  linarith only [hf]

/-- A real directed-degree-sum bound at an arbitrary cap. -/
theorem D_le_cap {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℝ} (hd : ∀ v, (G.degree v : ℝ) ≤ d) : CapEnergy.D G ≤ Fintype.card V * d := by
  simpa [CapEnergy.D] using sum_le_sum (s := univ) (fun v _ => hd v)

/-- A real second-moment bound at an arbitrary cap. -/
theorem energy_le_cap {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℝ} (hd : ∀ v, (G.degree v : ℝ) ≤ d) : CapEnergy.energy G ≤ Fintype.card V * d^2 := by
  simpa [CapEnergy.energy] using sum_le_sum (s := univ)
    (fun v _ => pow_le_pow_left₀ (Nat.cast_nonneg (G.degree v)) (hd v) 2)

variable {n K : ℕ} {H G : SimpleGraph (Fin n)} {A κ t ε q : ℝ}

theorem Ready.mono (r : Ready H G K A κ t) (ht : t ≤ ε) : Ready H G K A κ ε :=
  { r with loss := r.loss.trans (mul_le_mul_of_nonneg_right ht (CapClip.rate_nonneg _)),
           errors := r.errors.trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) }

open scoped Classical in
/-- Budget for the weighted reciprocal sum, with the diagonal term charged. -/
theorem Ready.W_budget (r : Ready H G K A κ t) :
    CapEnergy.W G (CapLock.capacity G K) ≤ (n : ℝ)^2 + t*(n : ℝ)^2 := by
  have hw := CapEnergy.W_le_of_pass G _ _ r.caps r.passOK
  rw [Fintype.card_fin] at hw
  linarith only [hw,r.errors]

open scoped Classical in
/-- Energy cleanup estimate in exactly CapClip's normalization. -/
theorem Ready.energy_budget (r : Ready H G K A κ t) :
    CapClip.secondMoment G + (2*(G.edgeFinset.card : ℝ))^2 / n ≤ (16+16*t)*(n : ℝ)^2 := by
  have he := CapEnergy.energy_le G (CapLock.capacity G K) r.caps
  rw [Fintype.card_fin, CapEnergy.D_eq_twice_edges] at he
  change CapEnergy.energy G + _ ≤ _
  linarith only [he,r.W_budget]

private lemma root8_sq : (Real.sqrt 8)^2 = 8 := Real.sq_sqrt (by norm_num)
private lemma root8_lo : 1 ≤ Real.sqrt 8 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
private lemma root8_hi : Real.sqrt 8 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

private lemma rate_sq (n : ℕ) : (CapClip.rate n)^2 = (n : ℝ)^3 := by
  rw [CapClip.rate, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring

private lemma target_mul_rate (n : ℕ) : Real.sqrt (8*(n : ℝ))*CapClip.rate n = Real.sqrt 8*(n : ℝ)^2 := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8),CapClip.rate]
  calc
    _ = Real.sqrt 8 * n * (Real.sqrt n)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring

private lemma target_degree (n : ℕ) : (n : ℝ)*Real.sqrt (8*(n : ℝ)) = Real.sqrt 8 * CapClip.rate n := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8), CapClip.rate]; ring

theorem Ready.order_pos (r : Ready H G K A κ t) : 0 < n := by
  by_contra! hn
  have he := Nat.eq_zero_of_le_zero hn
  have ht := r.threshold_hi
  rw [he] at ht
  simp only [Nat.cast_zero,Real.sqrt_zero,mul_zero] at ht
  have hK : (100 : ℝ) ≤ K := by exact_mod_cast r.threshold_lo
  linarith

open scoped Classical in
/-- Sharp leading degree-sum ceiling, with a linear error on the original
host, including the loss of both orientations of each removed edge. -/
theorem Ready.upper (r : Ready H G K A κ t) (ht : 0 ≤ t) :
    2*(H.edgeFinset.card : ℝ) ≤ (Real.sqrt 8 + 5*t)*CapClip.rate n := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr r.order_pos
  have hd := CapEnergy.density_le G (CapLock.capacity G K) r.caps
  rw [Fintype.card_fin] at hd
  have hd' := (div_le_iff₀ hn).mp hd
  have hsq : (CapEnergy.D G)^2 ≤ (Real.sqrt 8*(1+t)*CapClip.rate n)^2 := calc
    _ ≤ 8*CapEnergy.W G (CapLock.capacity G K)*n := hd'
    _ ≤ 8*((n : ℝ)^2+t*(n : ℝ)^2)*n := by gcongr; exact r.W_budget
    _ ≤ _ := by
      rw [mul_pow,mul_pow,root8_sq,rate_sq]
      nlinarith only [mul_nonneg (mul_nonneg ht (add_nonneg (by norm_num : (0:ℝ)≤1) ht))
        (pow_nonneg hn.le 3)]
  have he := (sq_le_sq₀ (show 0 ≤ CapEnergy.D G from sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith only [ht])) (CapClip.rate_nonneg _))).mp hsq
  rw [CapEnergy.D_eq_twice_edges] at he
  nlinarith only [he, r.loss, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right root8_hi ht)
    (CapClip.rate_nonneg n)]

/-- Uniform coefficient for the nongeneric-wedge count at a fixed cap `A`. -/
def stabilityCost (A : ℝ) : ℝ := 300 + 1008*A*(3+8*A)

lemma stabilityCost_ge {A : ℝ} (hA : 0 ≤ A) : 300 ≤ stabilityCost A := by
  unfold stabilityCost; exact le_add_of_nonneg_right (by positivity)

open scoped Classical in
/-- Explicit finite error bounds at near equality. `q²` is the error on the
original degree sum, the lost unordered edges, and the reciprocal budget.
Drift and wedge errors are of order `q`; no rate of convergence is assumed. -/
structure StabilityBounds {n : ℕ} (G : SimpleGraph (Fin n)) (K : ℕ) (A q : ℝ) : Prop where
  retained : (Real.sqrt 8 - 3*q^2) * CapClip.rate n ≤ 2*(G.edgeFinset.card : ℝ)
  variance : CapEnergy.variance G (Real.sqrt (8*(n : ℝ))) ≤ 52*q^2*(n : ℝ)^2
  root_variance : Real.sqrt (CapEnergy.variance G (Real.sqrt (8*(n : ℝ)))) ≤ 8*q*n
  drift : CapEnergy.drift G (Real.sqrt (8*(n : ℝ))) ≤ 8*A*q*(n : ℝ)^2
  bad_arcs : Real.sqrt n * CapEnergy.badArcCount G (CapLock.capacity G K) ≤
    504*(3+8*A)*q*(n : ℝ)^2
  bad_pass : CapEnergy.badPassCount G (CapLock.Pass G K) ≤ (224+504*A*(3+8*A))*q*(n : ℝ)^2
  nongeneric : CapEnergy.nongenericCount G (CapLock.capacity G K) (CapLock.Pass G K) ≤
    stabilityCost A*q*(n : ℝ)^2

open scoped Classical in
/-- Finite stability with the degree-weighted drift eliminated by Cauchy
and the two square-root estimates. -/
theorem Ready.normalized_stability (r : Ready H G K A κ (q^2)) (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (hnear : (Real.sqrt 8 - q^2) * CapClip.rate n ≤ 2*(H.edgeFinset.card : ℝ)) :
    StabilityBounds G K A q := by
  let m := Real.sqrt (8*(n : ℝ))
  let a := CapLock.capacity G K
  let p := CapLock.Pass G K
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hm2 : m^2 = 8*(Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; exact Real.sq_sqrt (by positivity)
  have hnq : q^2 * (n : ℝ)^2 ≤ q * (n : ℝ)^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hq (sub_nonneg.mpr hq1)]) (sq_nonneg _)
  have he : (Real.sqrt 8 - 3*q^2)*CapClip.rate n ≤ 2*(G.edgeFinset.card : ℝ) := by
    linarith only [hnear,r.loss]
  have hd : (Fintype.card (Fin n) : ℝ)*m - CapEnergy.D G ≤ 3*q^2*CapClip.rate n := by
    rw [Fintype.card_fin, CapEnergy.D_eq_twice_edges]; dsimp only [m]; rw [target_degree]
    linarith only [he]
  have herr : m*(3*q^2*CapClip.rate n) ≤ 9*q^2*(n : ℝ)^2 := calc
    _ = 3*q^2*(Real.sqrt 8*(n : ℝ)^2) := by rw [← target_mul_rate]; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right root8_hi (mul_nonneg (sq_nonneg q) (sq_nonneg (n:ℝ)))]
  obtain ⟨hv, hb, hpass, hng⟩ := CapEnergy.finite_stability G a p r.caps r.passOK hm0 hm2 hd r.degree_le
  have hv' : CapEnergy.variance G m ≤ 52*q^2*(n : ℝ)^2 := by linarith only [hv,r.errors,herr]
  have hvr : Real.sqrt (CapEnergy.variance G m) ≤ 8*q*n := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [hv', mul_nonneg (sq_nonneg q) (sq_nonneg (n:ℝ))]
  have her : Real.sqrt (CapEnergy.energy G) ≤ A*n := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h := energy_le_cap G r.degree_le
    rw [Fintype.card_fin, mul_pow, Real.sq_sqrt hn] at h
    linarith only [h]
  have hdrift : CapEnergy.drift G m ≤ 8*A*q*(n : ℝ)^2 := calc
    _ ≤ _ := CapEnergy.drift_le G m
    _ ≤ (A*n)*(8*q*n) := mul_le_mul her hvr (Real.sqrt_nonneg _) (mul_nonneg hA hn)
    _ = _ := by ring
  have hbad0 : 0 ≤ CapEnergy.badArcCount G a := by
    unfold CapEnergy.badArcCount CapEnergy.arcSum
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => CapEnergy.flag_nonneg _))
  have hhm : Real.sqrt n ≤ m := by
    dsimp only [m]; rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
    simpa using mul_le_mul_of_nonneg_right root8_lo (Real.sqrt_nonneg (n:ℝ))
  have hb' : Real.sqrt n * CapEnergy.badArcCount G a ≤ 504*(3+8*A)*q*(n : ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hhm hbad0, hb, r.errors, herr, hdrift, hnq,
      mul_nonneg (sq_nonneg q) (sq_nonneg (n:ℝ))]
  have hw : CapEnergy.failCount G p ≤ q^2*(n : ℝ)^2 := by
    have hD : 0 ≤ CapEnergy.D G := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith only [r.errors,hD]
  have hAb := mul_le_mul_of_nonneg_left hb' hA
  refine ⟨he,hv',hvr,hdrift,hb',?_,?_⟩
  · linarith only [hpass,hAb,r.errors,herr,hnq,mul_nonneg (sq_nonneg q) (sq_nonneg (n:ℝ))]
  · unfold stabilityCost
    linarith only [hng,hAb,hw,r.errors,herr,hnq,mul_nonneg hq (sq_nonneg (n:ℝ)),
      mul_nonneg (sq_nonneg q) (sq_nonneg (n:ℝ))]

end E713.CapClean
