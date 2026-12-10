import Submission.Proof.W31.Compact
import Submission.Proof.W31.Ordinary

/-! # Cost of the unmodified part of a root lower-sieve polynomial

Uniformly over any subset of the original passed support, the *sum* of its
signed row discrepancies plus the entire root main is bounded from below.
Only the original support is used for this cost; nonordinary replacement terms
are never charged absolute row errors.
-/

namespace Pass31
open Finset Real Filter

/-- Accumulating signed errors in just the unmodified monomials. -/
theorem abs_untouched_error {s : State} {U : Finset (List ℕ)} (hU : U ⊆ s.paths)
    {K : ℝ} (hK : 0 ≤ K) (r : List ℕ → ℝ) (hr : ∀ ps ∈ U, |r ps| ≤ K) :
    |∑ ps ∈ U, (-1:ℝ)^ps.length * r ps| ≤ (s.paths.card:ℝ)*K := by
  calc
    _ ≤ ∑ ps ∈ U, |(-1:ℝ)^ps.length * r ps| := abs_sum_le_sum_abs ..
    _ ≤ ∑ ps ∈ U, K := sum_le_sum fun ps hps => by simpa using hr ps hps
    _ = (U.card:ℝ)*K := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hU)) hK

/-- The entire root main pays only **once** for all untouched monomials.
There is no bound required on the number, or remainders, of the *new* support.
`ρ` is the normalization of rows, `K` their all-step coarse error. -/
theorem ordinary_root_reserve {ρ K : ℝ} (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    ∃ C > (0:ℝ), ∃ E₀ : ℝ, ∀ s : State, s.Good → E₀ ≤ s.E →
      ∀ U : Finset (List ℕ), U ⊆ s.paths → ∀ T : ℕ → ℝ,
        (∀ ps ∈ U, |T ps.prod - ρ*(s.E / ps.prod)| ≤ K) →
        -(C*s.E*(1+log s.ell)/s.ell^2) ≤ ρ*s.E*ordinaryMain s +
          ∑ ps ∈ U, (-1:ℝ)^ps.length * (T ps.prod - ρ*(s.E / ps.prod)) := by
  obtain ⟨K₁,hK₁,lower⟩ := ordinaryMain_lower
  obtain ⟨K₂,hK₂,E₀,h₀,card⟩ := ordinary_path_support_bound
  refine ⟨1 + ρ*K₁ + K*K₂, by positivity, max E₀ (exp 1), ?_⟩
  intro s hs hE U hU T hT
  have hE₀ := (le_max_left ..).trans hE
  have hpos := zero_lt_one.trans_le (h₀.trans hE₀)
  have hL : 1 ≤ s.ell := (le_log_iff_exp_le hpos).mpr ((le_max_right ..).trans hE)
  let B := s.E/s.ell^2
  have hB : 0 ≤ B := div_nonneg hpos.le (sq_nonneg _)
  have h₁ : ρ * -(K₁ * (1+log s.ell)) * B ≤ ρ*s.E*ordinaryMain s := by
    convert_to ρ*s.E * -(K₁*(1+log s.ell)/s.ell^2) ≤ _ using 1 <;> try (dsimp [B]; ring)
    exact mul_le_mul_of_nonneg_left (lower s hs hL) (mul_nonneg hρ hpos.le)
  have h₂ := abs_untouched_error hU hK _ hT
  have hc : (s.paths.card:ℝ)*K ≤ K*K₂*B := by
    calc _ ≤ (K₂*s.E/s.ell^2)*K := mul_le_mul_of_nonneg_right (card s hs hE₀) hK
         _ = _ := by dsimp [B]; ring
  have hscale : 0 ≤ K*K₂*(B*log s.ell) := mul_nonneg (mul_nonneg hK hK₂.le) (mul_nonneg hB (log_nonneg hL))
  calc
    _ = -(1 + ρ*K₁ + K*K₂) * B * (1+log s.ell) := by dsimp [B]; ring
    _ ≤ ρ * -(K₁ * (1+log s.ell)) * B - K*K₂*B := by
      nlinarith only [hscale, hB, mul_nonneg hB (log_nonneg hL)]
    _ ≤ _ := by linarith only [h₁, (abs_le.mp (h₂.trans hc)).1]

/-- Specialization to the actual natural-length lower root with exclusive
cutoff `⌈√X⌉₊`, no caller `Good` assumption (also valid at sqrt ties). -/
theorem eventually_square_root_reserve {ρ K : ℝ} (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    ∃ C > (0:ℝ), ∀ᶠ x : ℕ in atTop, let X : ℝ := x; let s : State := ⟨X,⌈√X⌉₊,false⟩
      ∀ U : Finset (List ℕ), U ⊆ s.paths → ∀ T : ℕ → ℝ,
        (∀ ps ∈ U, |T ps.prod - ρ*(X/ps.prod)| ≤ K) →
        -(C*X*(1+log (log X))/(log X)^2) ≤ ρ*X*ordinaryMain s +
          ∑ ps ∈ U, (-1:ℝ)^ps.length * (T ps.prod - ρ*(X/ps.prod)) := by
  obtain ⟨C,hC,E₀,run⟩ := ordinary_root_reserve hρ hK
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ), tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually_ge_atTop E₀] with x hx h₀
  let s : State := ⟨x,⌈√(x:ℝ)⌉₊,false⟩
  have hs : s.Good := by
    constructor
    · change 2 ≤ ⌈√(x:ℝ)⌉₊
      rw [show 2 = 1 + 1 by decide, Nat.succ_le_iff, Nat.lt_ceil]
      simp only [Nat.cast_one]
      rw [Real.lt_sqrt (by norm_num), one_pow]
      exact_mod_cast (by omega : 1 < x)
    · change (⌈√(x:ℝ)⌉₊:ℝ) ≤ x
      apply Nat.cast_le.mpr (Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,?_⟩))
      have hl : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
      nlinarith only [mul_nonneg (Nat.cast_nonneg x : (0:ℝ) ≤ x) (sub_nonneg.mpr hl)]
  exact run s hs h₀

/-- Exact recombination of the two replacement components. We keep all masses real,
with an arbitrary numeric coefficient `w p q d` on each new cofactor term. The
only analytic loss is on the root and its untouched subset. -/
theorem reserve_recombine {X ρ S loss m : ℝ} (U : Finset (List ℕ)) (P Q : Finset ℕ)
    (J : ℕ → ℕ → Finset ℕ) (w : ℕ → ℕ → ℕ → ℝ) (u : ℕ → ℕ → ℝ) (T : ℕ → ℝ)
    (hreserve : -loss ≤ ρ*X*m + ∑ ps ∈ U, (-1:ℝ)^ps.length*(T ps.prod-ρ*(X/ps.prod)))
    (hsplit : m = (∑ ps ∈ U, (-1:ℝ)^ps.length/ps.prod) +
      ∑ p ∈ P, ∑ q ∈ Q, (1/((p:ℝ)*q))*u p q)
    (hrow : (∑ ps ∈ U, (-1:ℝ)^ps.length * T ps.prod) +
      (∑ p ∈ P, ∑ q ∈ Q, ∑ d ∈ J p q, w p q d * T (d*p*q)) ≤ S) :
    (-loss + ∑ p ∈ P, ∑ q ∈ Q, ρ*X/((p:ℝ)*q)*((∑ d ∈ J p q, w p q d / d)-u p q)) +
      (∑ p ∈ P, ∑ q ∈ Q, ∑ d ∈ J p q, w p q d * (T (d*p*q) - ρ*(X/(d*p*q:ℕ)))) ≤ S := by
  let b (p q : ℕ) : ℝ := ρ*X/((p:ℝ)*q)
  let muU := ∑ ps ∈ U, (-1:ℝ)^ps.length/ps.prod
  let old := ∑ p ∈ P, ∑ q ∈ Q, b p q*u p q
  let new := ∑ p ∈ P, ∑ q ∈ Q, b p q*(∑ d ∈ J p q, w p q d / d)
  have hsplit' : ρ*X*m = ρ*X*muU + old := by
    rw [hsplit,mul_add]; congr 1
    simp only [old,b,mul_sum,div_eq_mul_inv,one_mul,mul_assoc]
  have hu : (∑ ps ∈ U, (-1:ℝ)^ps.length*(T ps.prod-ρ*(X/ps.prod))) =
      (∑ ps ∈ U, (-1:ℝ)^ps.length * T ps.prod) - ρ*X*muU := by
    dsimp [muU]; simp_rw [mul_sub, sum_sub_distrib, mul_sum]
    congr 1; exact sum_congr rfl fun ps _ => by ring
  have hn : (∑ p ∈ P, ∑ q ∈ Q, ∑ d ∈ J p q, w p q d * (T (d*p*q) - ρ*(X/(d*p*q:ℕ)))) =
      (∑ p ∈ P, ∑ q ∈ Q, ∑ d ∈ J p q, w p q d * T (d*p*q)) - new := by
    dsimp [new,b]; simp_rw [mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun d _ => by
      simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]; ring
  have hg : (∑ p ∈ P, ∑ q ∈ Q, ρ*X/((p:ℝ)*q)*((∑ d ∈ J p q, w p q d / d)-u p q)) = new-old := by
    simp only [new,old,b,mul_sub,sum_sub_distrib]
  rw [hg,hn]; rw [hu,hsplit'] at hreserve
  linarith only [hrow,hreserve]

end Pass31
