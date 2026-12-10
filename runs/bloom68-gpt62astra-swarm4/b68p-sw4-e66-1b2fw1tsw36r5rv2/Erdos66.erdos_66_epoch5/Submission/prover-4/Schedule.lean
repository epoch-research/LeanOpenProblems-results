import Submission.ScheduleBounds

/-! # A finite-quantifier parameter scheduler

Use `ladder_tiered` with `F = tableBudget cost` for an entirely tier-dependent
guard and an arbitrary (even nonmonotone) table of finite overheads. Alternatively
`ladder_nonempty` defaults to stage-padded guards. Both use actual prime products
when the local input requests primes. `ladder_ap` supplies the AP input directly.
-/

namespace Erdos66.Schedule
open Finset Filter

/-- A finite table of *real*, arbitrarily rapidly growing costs. Supremizing
also over smaller tiers means that no monotonicity assumptions are necessary. -/
noncomputable def tableBudget (cost : ℕ → ℕ → ℝ) (k : ℕ) : ℕ :=
  (range (k+2)).sup fun t ↦ (range (3*k^2+1)).sup fun m ↦ ⌈cost t m⌉₊

theorem tableBudget_spec {cost : ℕ → ℕ → ℝ} {k t m : ℕ} (ht : t ≤ k+1) (hm : m ≤ 3*k^2) :
    cost t m ≤ tableBudget cost k := by
  apply (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  exact (le_sup (f := fun i ↦ ⌈cost t i⌉₊) (s := range (3*k^2+1)) (mem_range.mpr (by omega))).trans
    (le_sup (f := fun u ↦ (range (3*k^2+1)).sup fun i ↦ ⌈cost u i⌉₊) (mem_range.mpr (by omega)))

theorem Windows.width_cap {F : ℕ → ℕ} {c : ℕ} (W : Windows F c) {j : ℕ}
    (hk : 8 ≤ W.k j) (hl : 8 ≤ Real.log (W.k j)) : W.m j ≤ 3*(W.k j)^2 := by
  have h := (W.width j hk hl).2
  exact_mod_cast (calc (W.m j:ℝ) ≤ 3*(W.k j:ℝ)*Real.log (W.k j) := h
                       _ ≤ 3*(W.k j:ℝ)*(W.k j:ℝ) := by gcongr; exact Real.log_le_self (by positivity)
                       _ = 3*(W.k j:ℝ)^2 := by ring)

/-- Direct consumer for e.g. `cost t m = C_t^m * exp (exp (...))`.
For a stage target `n` the bound is also `≤ log n / k j`. -/
theorem Ladder.table_cost {P : ℕ → ℕ → Prop} {a r : ℕ → ℕ} {c : ℕ} {cost : ℕ → ℕ → ℝ}
    {padded : Bool} (S : Ladder P a r (tableBudget cost) c padded) {i j n : ℕ} (hi : i ≤ j+c) (hn : S.B j ≤ n)
    (hk : 8 ≤ S.k j) (hl : 8 ≤ Real.log (S.k j)) : cost (S.k i) (S.W.m j) ≤ Real.log n / S.k j := by
  have h := tableBudget_spec (cost := cost) (S.W.span j i (by omega)) (S.W.width_cap hk hl)
  apply (h.trans (S.cost_le j)).trans
  exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast S.B_pos j) (by exact_mod_cast hn)) (Nat.cast_nonneg _)

/-- Compatible raw parameters in one tier. Taking `K=2^a`, `d=h^2` makes
`K^(-1/4)`, `h/K` (bad tags), and `K/d` (palette entropy) small *at once*.
Choose `E` after maximizing the error prefactor over the adjacent-tier window. -/
theorem dyadic_tier (E : ℕ) : ∃ a h : ℕ, 4 ≤ h ∧ E^4 ≤ 2^a ∧ E*h ≤ 2^a ∧ E*2^a ≤ h^2 := by
  let z := E+1
  have hE : E ≤ 2^z := (Nat.le_succ E).trans (show z < 2^z from Nat.lt_two_pow_self).le
  have hh : (4:ℕ) ≤ 2^(3*z) := (show 2^2 ≤ 2^(3*z) from Nat.pow_le_pow_right (by decide) (by dsimp [z]; omega))
  refine ⟨4*z,2^(3*z),hh,?_,?_,?_⟩
  · simpa only [← pow_mul,mul_comm z 4] using Nat.pow_le_pow_left hE 4
  · calc
      _ ≤ 2^z*2^(3*z) := by gcongr
      _ = (2:ℕ)^(4*z) := by rw [← pow_add]; congr 1; omega
  · calc
      _ ≤ 2^z*2^(4*z) := by gcongr
      _ ≤ (2^(3*z):ℕ)^2 := by rw [← pow_add,← pow_mul]; apply Nat.pow_le_pow_right (by decide); omega

/-- A general predicate diagonalization, retaining every sliding-window guarantee. -/
theorem diagonal_windows (Q : ℕ → ℕ → Prop) (c : ℕ) (hQ : ∀ t, ∀ᶠ j in atTop, Q t j) :
    ∃ (T : ℕ → ℕ) (W : Windows T c), ∀ᶠ j in atTop, ∀ t ≤ W.k j+1, Q t j := by
  choose H hH using fun t ↦ eventually_atTop.1 (hQ t)
  let T := fun k ↦ (range (k+2)).sup H
  obtain ⟨W⟩ := windows_nonempty T c
  refine ⟨T,W,?_⟩
  filter_upwards [eventually_ge_atTop (T 1)] with j hj
  intro t ht
  exact hH t j ((le_sup (f := H) (s := range (W.k j+2)) (mem_range.mpr (by omega))).trans
    ((W.budget j).trans (max_le hj le_rfl)))

/-- Lookahead `d+2` suffices even across the *whole union* of the old and
new active windows and through the right endpoint of a lag-`d` stage. -/
theorem Windows.near_span {F : ℕ → ℕ} {c : ℕ} (W : Windows F c) {d i t j : ℕ}
    (hd : d+2 ≤ c) (hi : W.b (j-1) ≤ i) (ht : t ≤ j+d+1) : W.k t ≤ W.k i+1 :=
  W.span i t (by have := W.half (j-1); omega)

/-- Base guard for the variant with *no stage-index padding*. The extra reserve
is determined after the tier tag exponents, but before setting the external cost. -/
def tierReserve (a r : ℕ → ℕ) (k : ℕ) : ℕ := r k * 2^((range (k+3)).sup a)

theorem tierReserve_pos (a : ℕ → ℕ) {r : ℕ → ℕ} (hr : ∀ k, 0 < r k) (k : ℕ) :
    0 < tierReserve a r k := Nat.mul_pos (hr _) (pow_pos (by decide) _)

/-- Preferred constructor if a budget may depend on the actual guard size, not
just its bit length: `S.R j` is *definitionally* `tierReserve a r (S.k j)`.
The external cost function may therefore be formed using these guards. -/
theorem ladder_tiered (P : ℕ → ℕ → Prop) (a r F : ℕ → ℕ) (c : ℕ) (hr : ∀ k, 0 < r k)
    (hp : ∀ k, ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, P k p ∧ x ≤ p ∧ (p:ℝ) ≤ x^8) :
    Nonempty (Ladder P a (tierReserve a r) F c false) :=
  ladder_nonempty P a (tierReserve a r) F c (tierReserve_pos a hr) hp false

/-- Choose immutable raw sizes, tier guards, the slowly growing clock, and the
entire radix sequence in this order. `E` is the required local error denominator;
`cost t K h R m` is charged against `log n / tier` and can depend on the actual
chosen sizes. The local supplier sees only `t,K,h` and a real search scale. -/
theorem scheduled_parameters (E r : ℕ → ℕ) (hr : ∀ t, 0 < r t) (c : ℕ)
    (P : ℕ → ℕ → ℕ → ℕ → Prop) (cost : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ)
    (local_pick : ∀ t K h, 4 ≤ h → ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, P t K h p ∧ x ≤ p ∧ (p:ℝ) ≤ x^8) :
    ∃ a h : ℕ → ℕ, (∀ t, 4 ≤ h t ∧ (E t)^4 ≤ 2^(a t) ∧
      E t * h t ≤ 2^(a t) ∧ E t * 2^(a t) ≤ (h t)^2) ∧
      Nonempty (Ladder (fun t p ↦ P t (2^(a t)) (h t) p) a (tierReserve a r)
        (tableBudget fun t m ↦ cost t (2^(a t)) (h t) (tierReserve a r t) m) c false) := by
  choose a h hs using fun t ↦ dyadic_tier (E t)
  exact ⟨a,h,hs,ladder_tiered _ _ _ _ _ hr (fun t ↦ local_pick t _ _ (hs t).1)⟩

namespace Ladder
variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {padded : Bool}

/-- A finite divisibility principle independent of the growth argument. Assign
tags `2f,2f+1` to the physical factor `f`, not just the tag at `2f`. -/
theorem U_dvd_of_pairs (S : Ladder P a r F c padded) (pairs : ∀ f, S.K (2*f)*S.K (2*f+1) ∣ S.M f)
    {j f : ℕ} (hj : j ≤ 2*f+1) : S.U j ∣ S.B f := by
  have hU (t : ℕ) : S.U (t+1) = S.U t * S.K (t+1) := prod_range_succ ..
  have h (t : ℕ) : S.U (2*t+1) ∣ S.B t := by
    induction t with
    | zero => simpa [U,prod_range_succ,S.initial] using pairs 0
    | succ t ih =>
      rw [show 2*(t+1)+1 = (2*t+1+1)+1 by omega,hU,hU,mul_assoc,S.next]
      exact mul_dvd_mul ih (by simpa only [show 2*(t+1) = 2*t+1+1 by omega] using pairs (t+1))
  exact (prod_dvd_prod_of_subset _ _ S.K (range_mono (Nat.succ_le_succ hj))).trans (h f)

/-- The *actual product* of all previous tags divides the previous bottom,
with immutable, tier-only guards. No multiplicative ambiguity at a promotion. -/
theorem tiered_U_dvd_previous (S : Ladder P a (tierReserve a r) F c false) (j : ℕ) :
    S.U j ∣ S.D (j-1) := by
  apply S.U_dvd_of_pairs _ (by have := S.W.half (j-1); omega)
  intro f
  have h₀ := S.W.span f (2*f) (by omega)
  have h₁ := S.W.step (2*f)
  have hpair (i : ℕ) (hi : S.W.k i ≤ S.W.k f+2) : S.K i ∣ S.p f * S.R f := by
    apply dvd_trans _ (dvd_mul_left .. : S.R f ∣ S.p f * S.R f)
    have hbit : a (S.W.k i) ≤ (range (S.W.k f+3)).sup a := le_sup (mem_range.mpr (by omega))
    exact (pow_dvd_pow 2 hbit).trans (dvd_mul_left ..)
  simpa only [M,sq] using mul_dvd_mul (hpair (2*f) (by omega)) (hpair (2*f+1) (by omega))

/-- A constant-size lag distorts logs by at most two with this explicit cutoff. -/
theorem lag_le_two (S : Ladder P a r F c padded) (j e : ℕ) (he : e ≤ c) (hk : 32*e ≤ S.k j) :
    S.L (j+e) ≤ 2*S.L j := by
  have hk' : 0 < (S.k j:ℝ) := by exact_mod_cast S.W.positive j
  have hke : 32*(e:ℝ) ≤ S.k j := by exact_mod_cast hk
  have hcap : 16*(e:ℝ)/(S.k j:ℝ) ≤ 1/2 := (div_le_iff₀ hk').2 (by linarith)
  have hb := (S.lag_band j e he).2
  have hm := mul_le_mul_of_nonneg_right hcap (S.L_pos (j+e)).le
  simp only [div_eq_mul_inv] at hm hb; linarith only [hm,hb]

/-- Remote stages meeting `a ≥ D_j`: if their end is at or beyond `D_j`, their
own bottom is still large on the logarithmic scale of the target. -/
theorem remote_bottom (S : Ladder P a r F c padded) {j t e n : ℕ} (he : e ≤ c) (ht : t ≤ j)
    (hk : 8 ≤ S.k t) (hl : 8 ≤ Real.log (S.k t)) (hc : 32*e ≤ S.k t)
    (hd : S.D j ≤ S.B (t+e)) (hn : 0 < n) (hn' : n ≤ S.B (j+e)) :
    Real.log n ≤ 4*(S.k j:ℝ)^192 * Real.log (S.D t) := by
  have hm := S.W.mono ht
  have hk' : (S.k t:ℝ) ≤ S.k j := by exact_mod_cast hm
  have hj := (S.bottom_sandwich j (hk.trans hm) (hl.trans (Real.log_le_log (by exact_mod_cast S.W.positive t) hk'))).2
  have h₁ : Real.log (S.D j) ≤ S.L (t+e) := Real.log_le_log (by exact_mod_cast S.B_pos _) (by exact_mod_cast hd)
  have h₂ := (S.bottom_sandwich t hk hl).2
  have hpos : 0 ≤ (S.k j:ℝ)^96 := pow_nonneg (Nat.cast_nonneg _) _
  calc
    Real.log n ≤ S.L (j+e) := Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hn')
    _ ≤ 2*S.L j := S.lag_le_two j e he (hc.trans hm)
    _ ≤ 2*((S.k j:ℝ)^96*(2*S.L t)) :=
      mul_le_mul_of_nonneg_left (hj.trans (mul_le_mul_of_nonneg_left (h₁.trans (S.lag_le_two t e he hc)) hpos)) (by norm_num)
    _ ≤ 2*((S.k j:ℝ)^96*(2*((S.k j:ℝ)^96*Real.log (S.D t)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h₂.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' _) (S.L_pos _).le))
        (by norm_num)) hpos) (by norm_num)
    _ = _ := by ring

/-- Prefix divisibility, as opposed to monotonicity of the numerical sizes. -/
theorem B_dvd_B (S : Ladder P a r F c padded) {i j : ℕ} (h : i ≤ j) : S.B i ∣ S.B j := by
  rw [S.product_formula i,S.product_formula j]
  exact prod_dvd_prod_of_subset _ _ _ (range_mono (Nat.succ_le_succ h))

theorem tiered_U_dvd_near (S : Ladder P a (tierReserve a r) F c false) {j t : ℕ} (h : j-1 ≤ t) :
    S.U j ∣ S.D t := (S.tiered_U_dvd_previous j).trans (S.B_dvd_B (S.W.bottom_mono h))

/-- The lag leaves room even *after* paying for any single raw digit. -/
theorem digit_slack (S : Ladder P a r F c padded) {i j d n : ℕ} (hi : i ≤ j) (hd : 32 ≤ d)
    (hc : d ≤ c) (hk : 2*d+1 ≤ S.k j) (hl : 8 ≤ Real.log (S.k j)) (hn : S.B (j+d) ≤ n) :
    Real.log (S.M i) + 8/(S.k j:ℝ)*Real.log n ≤ Real.log ((n:ℝ)/S.B j) := by
  have hk0 : 0 < (S.k j:ℝ) := by exact_mod_cast S.W.positive j
  have hn' : S.B j ≤ n := (S.B_strict.monotone (Nat.le_add_right ..)).trans hn
  have hlog : S.L j ≤ Real.log n := Real.log_le_log (by exact_mod_cast S.B_pos j) (by exact_mod_cast hn')
  have hm := (S.max_factor_log hi (by omega) hl).trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  have hgap := S.lag_gap j d n hc hk hn
  have hcoef : (32:ℝ)/(S.k j:ℝ) ≤ d/(S.k j:ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hd) hk0.le
  have ha := (mul_le_mul_of_nonneg_right hcoef (Real.log_natCast_nonneg n)).trans hgap
  simp only [div_eq_mul_inv] at hm ha ⊢; linarith

end Ladder
end Erdos66.Schedule
