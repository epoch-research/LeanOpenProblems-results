import Submission.Wire713.Mid.DenseChart
import Submission.Wire713.Mid.SeedToChart

/-! # Uniform power-of-two obstruction at midpoint orders

If all pair codegrees are at most one, a graph avoiding the two-tail incidence pattern
cannot attain the asymptotically maximal edge density near twice a power of four.
-/

open SimpleGraph
namespace Mid713

private noncomputable abbrev tol : ℝ := 1 / 10^50

private theorem chart_size_ineq {n k p m : ℝ} (hk : k^2 = n)
    (hk' : 10^102 ≤ k) (hm0 : 0 ≤ m) (hm : m ≤ (1+2*tol)*k)
    (hp : n ≤ p + 4 + 2*k + 3*((1+tol)*k) + 3*tol*n) :
    ((10:ℝ)^40-1)*m*m ≤ 10^40*p := by
  have hn : 0 ≤ n := hk ▸ sq_nonneg _
  have hkL : 0 ≤ k := by linarith only [hk']
  have htkn : k ≤ tol*n := by
    rw [← hk, pow_two]
    calc k = 1*k := by ring
         _ ≤ (tol*k)*k := by
            gcongr
            dsimp [tol]
            linarith only [hk']
         _ = _ := by ring
  have ht : 0 < tol := by norm_num [tol]
  have hp' : (1-12*tol)*n ≤ p := by
    have htk : tol*k ≤ k := mul_le_of_le_one_left hkL (by norm_num [tol])
    have h4 : 4 ≤ k := by linarith only [hk']
    linarith only [hp, h4, htkn, htk]
  have hq : m^2 ≤ (1+2*tol)^2*n := by
    rw [← hk, ← mul_pow]; gcongr
  calc
    _ = (10^40-1)*(m^2) := by ring
    _ ≤ (10^40-1)*((1+2*tol)^2*n) := by gcongr
    _ ≤ 10^40*((1-12*tol)*n) := by
      rw [← mul_assoc, ← mul_assoc]; apply mul_le_mul_of_nonneg_right _ hn
      norm_num [tol]
    _ ≤ _ := by gcongr

/-- Explicit approximate location of the order of any graph with near-design density. -/
theorem sqrt_near_power_of_dense {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 10^204 ≤ Fintype.card V)
    (hc : ∀ ⦃x y : V⦄, x ≠ y → Fintype.card (G.commonNeighbors x y) ≤ 1)
    (hf : F.Free G)
    (he : (1/2 - 1/10^102 : ℝ) * (Fintype.card V : ℝ)^(3/2:ℝ) ≤ (G.edgeFinset.card:ℝ)) :
    ∃ a : ℕ, (4/5 : ℝ)*Real.sqrt (Fintype.card V) ≤ 2^a ∧
      (2:ℝ)^a ≤ (63/50:ℝ)*Real.sqrt (Fintype.card V) := by
  classical
  let n := (Fintype.card V : ℝ)
  let k := Real.sqrt n
  have hn' : 10^204 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hkk : k^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hk : 10^102 ≤ k := Real.le_sqrt_of_sq_le (by calc
    ((10:ℝ)^102)^2 = 10^204 := by ring
    _ ≤ n := hn')
  obtain ⟨l,x,y,z,seed⟩ := planeSeed_explicit G tol (by norm_num [tol]) (by norm_num [tol])
    (show 100 ≤ tol^2*k by dsimp [tol]; linarith only [hk]) hc (by convert he using 1; norm_num [tol])
  obtain ⟨R,C,D,P,⟨A⟩,hR,hC,hD,hcnt⟩ := chart_of_planeSeed G hc seed
  let m := ⌈(1+tol)*k⌉₊
  have hmk : (1+tol)*k ≤ (m:ℝ) := Nat.le_ceil _
  have hmx : (m:ℝ) ≤ (1+2*tol)*k := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (1+tol)*k by dsimp [tol,k]; positivity)
    change (m:ℝ) < (1+tol)*k+1 at this
    dsimp [tol] at this ⊢
    linarith only [this, hk]
  have hp : (10^40-1)*m*m ≤ 10^40*P.card := by
    have hnP : n ≤ (P.card : ℝ) + 4 + G.degree l + G.degree x + G.degree y + G.degree z +
        (planeMissing G x).card + (planeMissing G y).card + (planeMissing G z).card := by
      dsimp [n]; exact_mod_cast hcnt
    have hp' := chart_size_ineq (p := (P.card : ℝ)) hkk hk (Nat.cast_nonneg m) hmx (by
      linarith only [hnP, seed.good_x.degree_upper, seed.good_y.degree_upper,
        seed.good_z.degree_upper, seed.degree_center, seed.good_x.missing_le,
        seed.good_y.missing_le, seed.good_z.missing_le])
    norm_num1 at hp' ⊢
    exact_mod_cast hp'
  have hm : 0 < m := Nat.ceil_pos.mpr (show 0 < (1+tol)*k by
    have : 0 < k := by linarith only [hk]
    dsimp [tol]; positivity)
  have hRm : R.card ≤ m := hR.trans (by exact_mod_cast seed.good_x.degree_upper.trans hmk)
  have hCm : C.card ≤ m := hC.trans (by exact_mod_cast seed.good_y.degree_upper.trans hmk)
  have hDm : D.card ≤ m := hD.trans (by exact_mod_cast seed.good_z.degree_upper.trans hmk)
  obtain ⟨a,ha,ha'⟩ := power_near_of_dense_chart A hf hm hRm hCm hDm hp
  refine ⟨a, ?_,?_⟩
  · have h : 4*(m:ℝ) ≤ 5*2^a := by exact_mod_cast ha
    change 4/5*k ≤ (2:ℝ)^a
    dsimp [tol] at hmk
    linarith only [hmk,h,hk]
  · have h : 4*(2:ℝ)^a ≤ 5*m := by exact_mod_cast ha'
    change (2:ℝ)^a ≤ 63/50*k
    dsimp [tol] at hmx
    linarith only [hmx,h,hk]

universe u

/-- Uniform exclusion, even allowing a five-percent order perturbation. -/
theorem midpoint_gap : ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ),
    N ≤ Fintype.card V → 19*4^j ≤ 10*Fintype.card V → 10*Fintype.card V ≤ 21*4^j →
    (∀ ⦃x y : V⦄, x ≠ y → Fintype.card (G.commonNeighbors x y) ≤ 1) →
    F.Free G → (G.edgeFinset.card : ℝ) < (1/2-δ) * (Fintype.card V : ℝ)^(3/2:ℝ) := by
  refine ⟨1/10^102, by positivity, 10^204, ?_⟩
  intro V _ G _ j hn hlo hhi hc hf
  by_contra! he
  obtain ⟨a, hlow, hhigh⟩ := sqrt_near_power_of_dense G hn hc hf he
  let d : ℝ := 2^j
  have hd : 0 < d := by dsimp [d]; positivity
  have hdp : d^2 = 4^j := by dsimp [d]; rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hl : 19*d^2 ≤ 10*(Fintype.card V : ℝ) := by rw [hdp]; exact_mod_cast hlo
  have hh : 10*(Fintype.card V:ℝ) ≤ 21*d^2 := by rw [hdp]; exact_mod_cast hhi
  let k := Real.sqrt (Fintype.card V : ℝ)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hks : k^2 = (Fintype.card V:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hklo : 5/4*d < k := by
    apply lt_of_pow_lt_pow_left₀ 2 hk
    linarith only [hl, hks, sq_pos_of_pos hd]
  have hkhi : k < (3/2)*d := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    linarith only [hh, hks, sq_pos_of_pos hd]
  by_cases hj : a ≤ j
  · have hj' : (2:ℝ)^a ≤ d := pow_le_pow_right₀ (by norm_num) hj
    change (4/5)*k ≤ (2:ℝ)^a at hlow
    linarith
  · have hj' : (2:ℝ)^(j+1) ≤ 2^a := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hj'
    change d*2 ≤ (2:ℝ)^a at hj'
    change (2:ℝ)^a ≤ 63/50*k at hhigh
    linarith

end Mid713
