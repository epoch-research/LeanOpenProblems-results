import Submission.PacketGrowth7

/-! # Integral cutoffs and coefficient choices for the robust endpoint relation

`eventual_packet_growth_nat` takes exactly the integer inequality in
`Erdos713.PacketCore.endpoint_degree_bound` and outputs the endpoint lower
bound used by three-sample DRC. The cutoff parameter `z` can be chosen after
the blocker budget `h` has been fixed. -/

open Finset Filter
open scoped BigOperators
namespace Erdos713.PacketGrowth

/-- The cutoff after `h` is known. Its error `3 h z` costs at most `Δ` per target. -/
def cutoff (h Δ : ℕ) := Δ/(6*h+1)
/-- Constant ratio between maximum degree and post-cutoff codegrees. -/
def cutoffRatio (h : ℕ) := 2*(6*h+1)
/-- Usable total partner bound, including an extra slot for the diagonal. -/
def partnerCap (h s : ℕ) := (cutoffRatio h)^s * (s-1) + 1

theorem cutoff_bounds {h s Δ : ℕ} (hΔ : 2*s*(6*h+1) ≤ Δ) :
    s ≤ cutoff h Δ ∧ Δ ≤ cutoffRatio h * (cutoff h Δ + 1 - s) ∧
      3*h*(cutoff h Δ) ≤ Δ := by
  have hm : 0 < 6*h+1 := by omega
  have hs : 2*s ≤ cutoff h Δ := (Nat.le_div_iff_mul_le hm).mpr hΔ
  refine ⟨by omega,?_,?_⟩
  · have hz : cutoff h Δ+1 ≤ 2*(cutoff h Δ+1-s) := by omega
    calc
      Δ ≤ (6*h+1)*(cutoff h Δ+1) := (Nat.lt_mul_div_succ Δ hm).le
      _ ≤ (6*h+1)*(2*(cutoff h Δ+1-s)) := Nat.mul_le_mul_left _ hz
      _ = _ := by simp [cutoffRatio]; ring
  · exact (Nat.mul_le_mul_right _ (by omega : 3*h ≤ 6*h+1)).trans (Nat.mul_div_le Δ _)

/-- Strongest public numeric lemma for the rich-graph step. `K` is any partner
bound for the two neighbor relations, including their diagonal at every root.
The companion `cutoff_bounds` produces exactly the hypothesis of
`Erdos713.HeavyKST.card_partners_le` with ratio `cutoffRatio h`. -/
theorem eventual_packet_growth_nat {p A C B : ℝ} (hp₁ : 1/2 ≤ p) (hp₂ : p < 1)
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B)
    (hcritical : p = 1/2 → 8*C ≤ A^3) (h s : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ d Δ : ℕ,
      A*(n:ℝ)^p ≤ (d:ℝ) → d ≤ Δ → (Δ:ℝ) ≤ C*(n:ℝ)^p →
      (s ≤ cutoff h Δ ∧ Δ ≤ cutoffRatio h * (cutoff h Δ + 1 - s) ∧ 3*h*cutoff h Δ ≤ Δ) ∧
      ∀ g P K N : ℕ, (P:ℝ) ≤ B*(Δ:ℝ)^(p+1) → K ≤ partnerCap h s → N ≤ n →
        d^3 ≤ g*P+N*(3*h*cutoff h Δ + Δ)+2*K*Δ^2 → κ*(n:ℝ)^(3/4:ℝ) ≤ (g:ℝ) := by
  let J := partnerCap h s
  obtain ⟨κ,hκ,hκ'⟩ := eventual_packet_growth (q:=2) (J:=2*(J:ℝ)) hp₁ hp₂ hA hC hB
    (by positivity) (by norm_num) (fun e ↦ by convert! hcritical e using 1; ring)
  have hp : 0 < p := by linarith
  have hbig : ∀ᶠ n : ℕ in atTop, ((2*s*(6*h+1):ℕ):ℝ) ≤ A*(n:ℝ)^p := by
    simpa using eventually_rpow_scale_le (a:=0) (b:=p) (K:=((2*s*(6*h+1):ℕ):ℝ)) hp hA
  refine ⟨κ,hκ,?_⟩
  filter_upwards [hκ',hbig] with n hn hlim
  intro d Δ hd hdΔ hΔ
  have hsize : 2*s*(6*h+1) ≤ Δ := by exact_mod_cast (hlim.trans (hd.trans (Nat.cast_le.mpr hdΔ)))
  obtain I := cutoff_bounds hsize
  refine ⟨I,fun g P K N hP hK hN hF ↦ ?_⟩
  apply hn (d:ℝ) (Δ:ℝ) (P:ℝ) (g:ℝ) hd (Nat.cast_nonneg _) hΔ (Nat.cast_nonneg _) hP (Nat.cast_nonneg _)
  have hNF : N*(3*h*cutoff h Δ+Δ) ≤ 2*n*Δ := calc
    _ ≤ n*(Δ+Δ) := Nat.mul_le_mul hN (Nat.add_le_add_right I.2.2 _)
    _ = _ := by ring
  have hKF : 2*K*Δ^2 ≤ 2*J*(Δ^2+Δ*P) := by
    gcongr
    exact Nat.le_add_right ..
  exact_mod_cast hF.trans (Nat.add_le_add (Nat.add_le_add_left hNF _) hKF)

/-- Given a binary benchmark `2c ≥ sqrt b`, all sufficiently large `b` have
the coefficient room needed at the critical exponent, uniformly in `c`. -/
theorem eventually_binary_critical {A C : ℝ} (hA : 0 < A) :
    ∀ᶠ b : ℕ in atTop, ∀ c : ℝ, 0 ≤ c → Real.sqrt (b:ℝ) ≤ 2*c → 8*(C*c) ≤ (A*c)^3 := by
  let L := ⌈32*C/A^3⌉₊
  filter_upwards [eventually_ge_atTop L] with b hb
  intro c hc hlow
  have hcut : 32*C/A^3 ≤ (b:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hb)
  have hcut' := (div_le_iff₀ (pow_pos hA 3)).mp hcut
  have hsq : (b:ℝ) ≤ 4*c^2 := by
    nlinarith [sq_nonneg (Real.sqrt (b:ℝ)-2*c),
      mul_nonneg (by linarith : 0 ≤ 2*c-Real.sqrt (b:ℝ))
        (by positivity : 0 ≤ 2*c+Real.sqrt (b:ℝ)), Real.sq_sqrt (Nat.cast_nonneg b)]
  have hcoeff : 8*C ≤ A^3*c^2 := by nlinarith [mul_le_mul_of_nonneg_right hsq (pow_nonneg hA.le 3)]
  nlinarith [mul_le_mul_of_nonneg_right hcoeff hc]

/-- Rounding a prescribed degree cutoff loses at most a factor two as the host
order tends to infinity. -/
theorem eventually_round_scale {A p : ℝ} (hA : 0 < A) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop,
      (A/2)*(n:ℝ)^p ≤ (⌊A*(n:ℝ)^p⌋₊ : ℝ) ∧
      (⌈A*(n:ℝ)^p⌉₊ : ℝ) ≤ (2*A)*(n:ℝ)^p := by
  have hlim : ∀ᶠ n : ℕ in atTop, 2 ≤ A*(n:ℝ)^p := by
    simpa using eventually_rpow_scale_le (K:=2) hp hA
  filter_upwards [hlim] with n hn
  have hlow := Nat.lt_floor_add_one (A*(n:ℝ)^p)
  have hupp := Nat.ceil_lt_add_one (show 0 ≤ A*(n:ℝ)^p by positivity)
  constructor <;> linarith

/-- Uniform cardinality-to-mass aggregation immediately before 3-sample DRC. -/
theorem relation_mass_le {X Y : Type*} [Fintype X] [Fintype Y] (N : X → Finset Y)
    {n : ℕ} {lam κ : ℝ} (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hX : lam*(n:ℝ) ≤ (Fintype.card X:ℝ))
    (hN : ∀ x, κ*(n:ℝ)^(3/4:ℝ) ≤ ((N x).card:ℝ)) :
    lam*κ*(n:ℝ)^(7/4:ℝ) ≤ (∑ x : X, (N x).card : ℕ) := by
  by_cases hz : n=0
  · simp [hz,Real.zero_rpow (by norm_num : (7/4:ℝ) ≠ 0)]; positivity
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  calc
    _ = (lam*(n:ℝ))*(κ*(n:ℝ)^(3/4:ℝ)) := by
      rw [show (7/4:ℝ)=1+3/4 by norm_num, Real.rpow_add hp, Real.rpow_one]; ring
    _ ≤ (Fintype.card X:ℝ) * (κ*(n:ℝ)^(3/4:ℝ)) := by gcongr
    _ = ∑ _ : X, κ*(n:ℝ)^(3/4:ℝ) := by simp
    _ ≤ _ := by push_cast; exact Finset.sum_le_sum fun x _ ↦ hN x

end Erdos713.PacketGrowth
