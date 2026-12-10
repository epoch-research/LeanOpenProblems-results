import Submission.Proof.Packet126Fit

/-! # Finite dyadic budget and fixed-order asymptotic margins

The bank-size (PNT) input is isolated: `density` controls `2Q/#primes`.
A power bound on one denominator gives a *constant* bound on its divisor
receipts, rather than an unwanted extra `log Q`. The order `j` and all
power margins below are fixed before the scale `L` tends to infinity.
-/
namespace Erdos970.Research.Packet126
open Finset LinePack125 Filter Real
open scoped Topology
noncomputable section

theorem prime_base_receipts {Y U j a : ℕ} (hY : 1 < Y) (hjY : 2*j ≤ Y) (hU : U ≤ Y^a) :
    Nat.log Y (2*j*U^(2*j-1)) ≤ 1 + a*(2*j-1) := by
  apply (Nat.log_mono_right (Nat.mul_le_mul hjY (Nat.pow_le_pow_left hU (2*j-1)))).trans
  rw [← pow_mul, ← pow_succ', Nat.log_pow hY]; omega

/-- Dyadic (12), no asymptotics: the diagonal term and exactly one log.
`density` is the sole prime-density input and `a` bounds the size of a
*single denominator* in powers of the lower endpoint. -/
theorem dyad_budget {r k j Y U a : ℕ} {Q : Finset ℕ} {C : ℝ}
    (hY : 1 < Y) (hjY : 2*j ≤ Y) (hU : U ≤ Y^a)
    (density : (2*Y : ℝ)/Q.card ≤ C*log (2*Y : ℝ)) :
    momentBudget r k j Y U (2*Y) (1/(Q.card : ℝ)) ≤
      2*(j : ℝ)^(2*j*r) * Y/(k : ℝ)^(r*j) + C*log (2*Y : ℝ)*(1+a*(2*j-1) : ℕ) := by
  have D := prime_base_receipts hY hjY hU
  calc _ = 2*(j : ℝ)^(2*j*r)*Y/(k : ℝ)^(r*j) + (2*Y : ℝ)/Q.card * Nat.log Y (2*j*U^(2*j-1)) := by
             unfold momentBudget; push_cast; ring
       _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right density (Nat.cast_nonneg _)) _ |>.trans
         (add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast D)
           ((div_nonneg (by positivity) (by positivity)).trans density)) _)

/-- Literal uniform-prime-bank (12), on all trial symbols even for a
spurious separated record. -/
theorem Record.uniform_moment {r k G V j Y a m : ℕ} {Q : Finset ℕ} (hQ : Q.Nonempty)
    (prime : ∀ q ∈ Q, q.Prime) (hY : 1 < Y) (low : ∀ q ∈ Q, Y ≤ q)
    (upper : ∀ q ∈ Q, q ≤ 2*Y) (hjY : 2*j ≤ Y) (hU : V^r ≤ Y^a) {c₀ : ℝ}
    (density : (2*Y : ℝ)/Q.card ≤ c₀*log (2*Y : ℝ)) (hk : 0 < k)
    (R : Record r k G V) (hR : R ∈ catalogue r k G V) (C : Rule r G V) (h : ℤ)
    (hh : ∀ q ∈ Q, (h : ZMod q) ≠ 0) (hc : ∀ b q, q ∈ Q → ∀ u, ‖C b q u‖ ≤ 1) :
    (∑ q ∈ Q, alphabetMoment (R.score C m h) (2*j) q) / Q.card ≤
      2*(j : ℝ)^(2*j*r)*Y/(k : ℝ)^(r*j) + c₀*log (2*Y : ℝ)*(1+a*(2*j-1) : ℕ) := by
  have hm := R.moment (m := m) (j := j) hR C (Bank.uniform_window hQ prime hY low) upper hk hh hc
  have hb := dyad_budget (r := r) (k := k) hY hjY hU density
  apply le_trans _ hb
  simpa [Bank.uniform, one_div, ← mul_sum, div_eq_inv_mul] using hm

/-- (10), with the fixed number of slots, polynomial grid and alphabet,
and `k ≤ √L`. The bound holds uniformly for *all* such group dimensions. -/
theorem catalogue_sublinear (r a b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ k G V : ℕ, 0 < G → 0 < V → (k : ℝ) ≤ sqrt L →
      (G : ℝ) ≤ L^a → (V : ℝ) ≤ L^b → Real.log (catalogue r k G V).card ≤ ε*L := by
  let D : ℝ := a + 2 * r * b + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have small := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound (div_pos hε hD)
  filter_upwards [small,eventually_ge_atTop (1:ℝ)] with L h hL
  intro k G V hG hV hk hGa hVb
  have h0 := zero_lt_one.trans_le hL
  have hlog := log_nonneg hL
  have one := one_le_sqrt.mpr hL
  have lg : log G ≤ a*log L := (log_le_log (by positivity) hGa).trans_eq (log_pow L a)
  have lv : log V ≤ b*log L := (log_le_log (by positivity) hVb).trans_eq (log_pow L b)
  have lh : log L ≤ (ε/D)*sqrt L := by
    simpa only [← sqrt_eq_rpow, Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg hlog] using h
  calc _ ≤ _ := catalogue_log r k G V hG hV
       _ ≤ (a : ℝ)*log L + 2*r*sqrt L*(b*log L) := add_le_add lg
         (mul_le_mul (mul_le_mul_of_nonneg_left hk (by positivity)) lv (log_natCast_nonneg V) (by positivity))
       _ ≤ D*sqrt L*log L := by
         dsimp [D]; nlinarith [mul_le_mul_of_nonneg_right one (mul_nonneg (Nat.cast_nonneg a) hlog),
           mul_nonneg (sqrt_nonneg L) hlog]
       _ ≤ D*sqrt L*((ε/D)*sqrt L) := mul_le_mul_of_nonneg_left lh (by positivity)
       _ = _ := by field_simp; nlinarith [sq_sqrt h0.le]

/-- Absorb the fixed-order diagonal with the honest floor `⌊√L⌋`. -/
theorem eventually_diagonal {r j : ℕ} {e : ℝ} (margin : e < (r*j : ℕ)/2) :
    ∀ᶠ L : ℝ in atTop, ∀ Q : ℕ, (Q : ℝ) ≤ L^e → (Q : ℝ) / (⌊sqrt L⌋₊ : ℝ)^(r*j) ≤ 1 := by
  let n := r*j
  have gap : 0 < (n : ℝ)/2 - e := sub_pos.mpr margin
  filter_upwards [(tendsto_rpow_atTop gap).eventually_ge_atTop ((2:ℝ)^n), eventually_ge_atTop (4:ℝ)] with L hl hL
  intro Q hQ
  have h0 : 0 < L := by linarith
  have hs : 2 ≤ sqrt L := (Real.le_sqrt (by norm_num) h0.le).mpr (by nlinarith)
  have hf := Nat.lt_floor_add_one (sqrt L)
  have hk : sqrt L ≤ 2*(⌊sqrt L⌋₊ : ℝ) := by linarith
  have hk0 : (0:ℝ) < ⌊sqrt L⌋₊ := by linarith
  apply (div_le_one (pow_pos hk0 _)).mpr
  change (2:ℝ)^n ≤ L^((n:ℝ)/2-e) at hl
  have big : (2:ℝ)^n * L^e ≤ (sqrt L)^n := calc
    _ ≤ L^((n:ℝ)/2-e)*L^e := mul_le_mul_of_nonneg_right hl (rpow_nonneg h0.le _)
    _ = L^((n:ℝ)/2) := by rw [← rpow_add h0]; ring_nf
    _ = _ := by rw [sqrt_eq_rpow, ← rpow_natCast (L^(1/2:ℝ)) n, ← rpow_mul h0.le]; congr 1; ring
  have hh := pow_le_pow_left₀ (sqrt_nonneg _) hk n
  rw [mul_pow] at hh
  exact hQ.trans ((mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2^n)).mp (big.trans hh))

/-- Birthday loss is smaller than `L^(-b)` at the square-root sampling scale. -/
theorem eventually_collision (r : ℕ) {b α : ℝ} (margin : b+1 < α) :
    ∀ᶠ L : ℝ in atTop, ∀ k d : ℕ, (k:ℝ) ≤ sqrt L → L^α ≤ d →
      (r*k : ℝ)^2/d ≤ L^(-b) := by
  have gap := sub_pos.mpr margin
  filter_upwards [(tendsto_rpow_atTop gap).eventually_ge_atTop ((r:ℝ)^2), eventually_gt_atTop (0:ℝ)] with L hl hL
  intro k d hk hd
  change (r:ℝ)^2 ≤ L^(α-(b+1)) at hl
  have dpos := (rpow_pos_of_pos hL α).trans_le hd
  apply (div_le_iff₀ dpos).mpr
  calc ((r:ℝ)*k)^2 ≤ ((r:ℝ)*sqrt L)^2 := by gcongr
       _ = (r:ℝ)^2*L := by rw [mul_pow, sq_sqrt hL.le]
       _ ≤ L^(α-(b+1))*L := mul_le_mul_of_nonneg_right hl hL.le
       _ = L^(-b)*L^α := by rw [← rpow_add_one hL.ne', ← rpow_add hL]; congr 1; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hd (rpow_nonneg hL.le _)

/-- Once the dyadic moment is bounded by a constant plus a logarithm, the
strict width margin beats the count of erased *lists*, with the `S+1`
from Markov and no loss from the floor. -/
theorem eventually_erase (j : ℕ) {b a C D : ℝ} (margin : b*(2*j+1) < a) :
    ∀ᶠ L : ℝ in atTop, C+D*log L ≤ L^(-b) * ((⌊L^a⌋₊+1 : ℕ) * (L^(-b))^(2*j)) := by
  let g := a - b*(2*j+1)
  have hg : 0 < g := sub_pos.mpr margin
  have h1 := (tendsto_rpow_atTop hg).const_div_atTop C
  have h2 := (isLittleO_log_rpow_atTop hg).tendsto_div_nhds_zero.const_mul D
  have hh : Tendsto (fun L : ℝ => (C + D*log L)/L^g) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h1.add h2
  filter_upwards [hh.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_gt_atTop (0:ℝ)] with L hl hL
  have cost : C+D*log L ≤ L^g := (div_le_one (rpow_pos_of_pos hL _)).mp hl
  calc _ ≤ _ := cost
       _ = L^(-b) * (L^a * (L^(-b))^(2*j)) := by
         rw [← rpow_natCast (L^(-b)) (2*j), ← rpow_mul hL.le, ← rpow_add hL, ← rpow_add hL]
         congr 1; dsimp [g]; push_cast; ring
       _ ≤ _ := by gcongr; exact_mod_cast (Nat.lt_floor_add_one (L^a)).le

end
end Erdos970.Research.Packet126
