import Submission.Proof.Work.RootCap
import Submission.Proof.Work.GridUpper

/-! # The bare split-quadric assertion implies the original distance exponent

The only hypothesis in the main implication is the swarm's precise geometric claim,
with the genuine canonical subspaces, no placeholder families or cap/scale assumptions.
-/

noncomputable section
namespace Erdos1083.RootConclusion
open RootProfile RootLift RootInterpolate PolarClaims5 RootEnergy Filter
open scoped EuclideanGeometry

/-- Under a subcritical palette bound the integer ceiling of `n^(2/d)`, multiplied by a
fixed dimension-dependent constant, prices the whole physical square. -/
theorem incidence_of_split {d L : ℕ} {δ ε : ℝ} (hd : 2 ≤ d) (hL : 1 ≤ L) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) (H : SplitClaim RealCanon d 0 0 L ε) :
    ∃ C : ℝ, 0 < C ∧ IncidenceBound (ℝ^d) d δ ε C := by
  obtain ⟨C, hC, H⟩ := H
  let c : ℕ := 2*(4*d+5)
  let u : ℝ := 2*(d : ℝ)-1+ε
  have hc : 1 ≤ c := by dsimp [c]; omega
  have hu : 0 ≤ u := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    dsimp [u]; linarith
  refine ⟨C * ((c:ℝ)^u * 2^u), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rintro P hP hs
  let r : ℕ := ⌈rootScale d n⌉₊
  have hrR : rootScale d n ≤ (r:ℝ) := Nat.le_ceil _
  have hrpos : 1 ≤ rootScale d n := Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by positivity)
  have hr : 1 ≤ r := by exact_mod_cast (hrpos.trans hrR)
  have hsr : distinctDistances P ≤ r := by
    have h := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
      (show 2/(d:ℝ)-δ ≤ 2/(d:ℝ) by linarith)
    exact_mod_cast hs.trans (h.trans hrR)
  have hr0 : (0:ℝ) ≤ rootScale d n := zero_le_one.trans hrpos
  have hceilSize : n ^ 2 ≤ r ^ d := by
    have h := pow_le_pow_left₀ hr0 hrR d
    rw [rootScale_pow (by omega)] at h
    exact_mod_cast h
  have hkeep : r ≤ c*r := by simpa using Nat.mul_le_mul_right r hc
  have hsize : P.card ^ 2 ≤ (c*r)^d := hP ▸ hceilSize.trans (Nat.pow_le_pow_left hkeep d)
  have hbudget : 2*(budget P + 1) ≤ c*r := by
    calc
      _ ≤ 2*((4*d+4)*r+r) := by dsimp only [budget]; gcongr
      _ = c*r := by dsimp only [c]; ring
  have hg := RootCap.good P hsize hbudget
  have h := H (V d) (Q d) (finrank_V d) (sigPos_Q d) (sigNeg_Q d) (c*r) (hr.trans hkeep)
    (X P) (X P) hg hg
  change ((ordinary (B d) d 0 0 (c*r) L (X P) (X P)).card : ℝ) ≤ _ at h
  rw [RootCap.ordinary_card P hd (hr.trans hkeep) hL hsize] at h
  have huet : (((d-0+(d-0)-1 : ℕ):ℝ)+ε) = u := by
    rw [Nat.sub_zero, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    dsimp only [u]; ring
  rw [price, huet, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg r)] at h
  have hreal := mul_le_mul_of_nonneg_left (ceil_rootScale_rpow_le (d := d) hn hu) (Real.rpow_nonneg (Nat.cast_nonneg c) u)
  exact h.trans ((mul_le_mul_of_nonneg_left hreal hC.le).trans_eq (by dsimp only [u]; ring))

/-- Fixed-dimensional original little-o formula. Only the precise true bare/bare
geometric bound at this `d`, for arbitrary positive losses, is used. -/
theorem exponent_of_split {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (H : ∀ ε : ℝ, 0 < ε → SplitClaim RealCanon d 0 0 L ε) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / d - o n) := by
  apply (grid_upper_reduces_to_lower (by omega : 0 < d)).2
  intro δ hδ
  apply eventually_le_distinctDistances_of_oracle (by omega : 0 < d) hδ
  exact fun ε hε => incidence_of_split hd hL hδ.le hε.le (H ε hε)

/-- Exact original conjecture from the single intended family of geometric claims.
This theorem is a reduction and does not assert the hypotheses. -/
theorem conjecture_of_split (H : ∀ d : ℕ, 3 ≤ d → ∀ ε : ℝ, 0 < ε → SplitClaim RealCanon d 0 0 4 ε) :
    ∀ d : ℕ, 3 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) :=
  fun d hd ↦ exponent_of_split (by omega) (by decide) (H d hd)

end Erdos1083.RootConclusion
