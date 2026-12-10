import Submission.E138.ModPathPrice
import Submission.E138.ModPathWrap

/-! # Modular paths for the candidate construction

`eventually_setup` selects **one** modular chart for each sufficiently large
`k`. `Setup.injective_fitting` handles all fitting positive steps, and
`Setup.short_return` rectifies any exception to `NoShort` into an original-
time signed lift and a word in the polynomial family `wrapWords m k`.
For the coarse interface rewrite `coarseWord_eq_cellWord`. -/

open Filter

namespace E138.ModPath

/-- Numerical facts for one shared modular chart. -/
structure Setup {m : ℕ} (q : Fin m → ℕ) (k : ℕ) (A γ s : ℝ) : Prop
    extends Periods q (Real.exp (γ*k)) ⌈Real.exp (A*k)⌉₊ where
  two_le_k : 2 ≤ k
  k_lt : ∀ j, k < q j
  rectifier_lt : ∀ j, rectifier k < q j
  two_le_sides : 2 ≤ sides s k
  speed_price : (rectifier k:ℝ)/(sides s k:ℝ) ≤ Real.exp (-(s*k))
  travel_price : (k:ℝ)*Real.exp (-(s*k)) < 1

theorem eventually_setup {m : ℕ} (hm : 0 < m) {A γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s)
    (hA : A ≤ m*γ) : ∀ᶠ k : ℕ in atTop, ∃ q : Fin m → ℕ, Setup q k A γ s := by
  filter_upwards [eventually_periods hm hγ hA, eventually_motion_bounds hs, eventually_ge_atTop (2:ℕ)]
    with k ⟨q, hq, hk, hK, _⟩ ⟨hM, hv, ht⟩ hk2
  exact ⟨q, hq, hk2, hk, hK, hM, hv, ht⟩

theorem Rates.eventually_setup {A b f θ γ : ℝ} {m : ℕ} (r : Rates A b f θ γ m) :
    ∀ᶠ k : ℕ in atTop, ∃ q : Fin m → ℕ, Setup q k A γ (θ*γ) :=
  ModPath.eventually_setup r.dim_pos r.gamma_pos (mul_pos r.theta_pos r.gamma_pos)
    (by linarith only [r.dim_lower])

@[simp] theorem digit_natCast (q K y : ℕ) : digit q K y = ((K*y%q:ℕ):ℤ) := by simp [digit]

variable {m k : ℕ} {q : Fin m → ℕ} {A γ s : ℝ}

theorem Setup.unit (p : Setup q k A γ s) (j : Fin m) : IsUnit (rectifier k : ZMod (q j)) :=
  isUnit_rectifier (p.prime j) ((Nat.sqrt_le_self k).trans_lt (p.k_lt j))

theorem Setup.coprimeK (p : Setup q k A γ s) (j : Fin m) : IsCoprime (q j:ℤ) (rectifier k:ℤ) :=
  (coprime_rectifier (p.prime j) ((Nat.sqrt_le_self k).trans_lt (p.k_lt j))).isCoprime

theorem Setup.injective_fitting (p : Setup q k A γ s) {x d : ℕ} (hd : 0 < d)
    (hfit : ∀ i : Fin k, x+i.val*d < ⌈Real.exp (A*k)⌉₊) :
    Function.Injective (fun i : Fin k => site q (rectifier k) (x+(i.val:ℤ)*d)) :=
  site_injective_ap p.toPeriods.coprime p.coprimeK p.product_gt.le hd hfit

theorem Setup.not_prod_dvd_step (p : Setup q k A γ s) {x d : ℕ} (hd : 0 < d)
    (hfit : ∀ i : Fin k, x+i.val*d < ⌈Real.exp (A*k)⌉₊) : ¬ (∏ j, q j) ∣ d := by
  have hk := p.two_le_k
  have h := hfit ⟨1, by omega⟩
  simp only [one_mul] at h
  exact Nat.not_dvd_of_pos_of_lt hd ((Nat.le_add_left _ _).trans_lt (h.trans p.product_gt))

/-- Coarse exception → fine lift, travel, and full ordered wrap word. No
fitting hypothesis is needed for this branch of the modular motion argument. -/
theorem Setup.short_return (p : Setup q k A γ s) {x d : ℤ}
    (hret : ¬ NoShort k.sqrt (coarseWord q k (sides s k) x d)) :
    ∃ e : Fin m → ℤ, IsLift q ((rectifier k:ℤ)*d) e ∧ SpeedLE q e (Real.exp (-(s*k))) ∧
      (∀ j, (k:ℤ)*|e j| < (q j:ℤ)) ∧ ∃ w ∈ wrapWords m k, ∀ (i : Fin k) j,
        site q (rectifier k) (x+(i.val:ℤ)*d) j = site q (rectifier k) x j + (i.val:ℤ)*e j - w i j * q j := by
  have hq (j : Fin m) := (p.prime j).pos
  obtain ⟨e, he, hv⟩ := exists_lift_of_not_noShort hq (sides_pos s k) hret
  have hv' := hv.mono p.speed_price
  have ht := short_travel hq hv' p.travel_price
  exact ⟨e, he, hv', ht, exists_mem_wrapWords hq he ht⟩

/-- Normalized fine point; equality at a prescribed site is independent of
any AP used to present that site. -/
noncomputable def point (q : Fin m → ℕ) (K y : ℤ) : Fin m → ℝ := fun j => (site q K y j:ℝ)/q j

theorem point_eq_fract (q : Fin m → ℕ) (K y : ℤ) (j : Fin m) :
    point q K y j = Int.fract (((K*y:ℤ):ℝ)/q j) := Int.fract_div_intCast_eq_div_intCast_mod.symm

theorem point_mem_Ico (q : Fin m → ℕ) (K y : ℤ) (j : Fin m) : point q K y j ∈ Set.Ico 0 1 := by
  rw [point_eq_fract]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Distinct canonical integer vectors give separation at least `1/Q` in
some normalized coordinate whenever `Q` dominates the periods. -/
theorem point_separation {K x y : ℤ} {Q : ℕ} (hq : ∀ j, 0 < q j) (hQ : ∀ j, q j ≤ Q)
    (hne : site q K x ≠ site q K y) : ∃ j, (1:ℝ)/Q ≤ |point q K x j - point q K y j| := by
  obtain ⟨j, hj⟩ := not_forall.mp (fun h => hne (funext h))
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hj)
  have hone : (1:ℤ) ≤ |site q K x j - site q K y j| := by omega
  refine ⟨j, ?_⟩
  unfold point
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (q j) : (0:ℝ) ≤ q j)]
  exact (one_div_le_one_div_of_le (by exact_mod_cast hq j) (by exact_mod_cast hQ j)).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hone) (Nat.cast_nonneg _))


/-- A natural denominator bound, including for downstream lemmas which are
not indexed by a last coordinate. -/
def maxPeriod (q : Fin m → ℕ) : ℕ := Finset.univ.sup q

theorem le_maxPeriod (q : Fin m → ℕ) (j : Fin m) : q j ≤ maxPeriod q :=
  Finset.le_sup (f := q) (Finset.mem_univ j)

theorem Setup.maxPeriod_upper (p : Setup q k A γ s) :
    (maxPeriod q:ℝ) ≤ 2^(m+1)*Real.exp (γ*k) := by
  let B : ℝ := 2^(m+1)*Real.exp (γ*k)
  have h : maxPeriod q ≤ ⌊B⌋₊ := Finset.sup_le fun j _ => Nat.le_floor (p.upper j)
  exact (show (maxPeriod q:ℝ) ≤ (⌊B⌋₊:ℝ) by exact_mod_cast h).trans
    (Nat.floor_le (show 0 ≤ B by dsimp [B]; positivity))

theorem Setup.separated_fitting (p : Setup q k A γ s) {x d : ℕ} (hd : 0 < d)
    (hfit : ∀ i : Fin k, x+i.val*d < ⌈Real.exp (A*k)⌉₊) {i l : Fin k} (hne : i ≠ l) :
    ∃ j, (1:ℝ)/maxPeriod q ≤ |point q (rectifier k) (x+(i.val:ℤ)*d) j - point q (rectifier k) (x+(l.val:ℤ)*d) j| :=
  point_separation (fun j => (p.prime j).pos) (le_maxPeriod q) ((p.injective_fitting hd hfit).ne hne)

end E138.ModPath
