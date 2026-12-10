import Submission.Proof.EZ23
import Submission.Proof.RichLink30

/-! Extracting reciprocal-prime mass from a shelf with bounded omitted Euler product. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Euler23
open Finset Real
open Filter (atTop eventually_ge_atTop)
open scoped Classical
noncomputable section

/-- The primes in the half-open interval `(Y ^ l, Y ^ a]`. -/
def shelf (Y l a : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊Y ^ a⌋₊).filter (fun p => Y ^ l < (p : ℝ))

private theorem primesLE_upper : ∃ C > (0 : ℝ), ∀ n : ℕ, 0 < n →
    Z n.primesLE ≤ C * (1 + 2 * log n) := by
  obtain ⟨C, hC, hprod⟩ := Masked23.product_drift_bound
  refine ⟨C, hC, ?_⟩
  intro n hn
  have hp : ∀ p ∈ n.primesLE, p.Prime := fun _ ↦ Nat.prime_of_mem_primesLE
  rw [Z_eq_ratio hp]
  exact (hprod n.primesLE hp).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (Masked23.prime_drift n n.primesLE hn (Subset.rfl)) 1) hC.le)

private theorem shelf_factor {Y l a : ℝ} (hY : 1 ≤ Y) (hla : l ≤ a) :
    Z ⌊Y ^ l⌋₊.primesLE * Z (shelf Y l a) = Z ⌊Y ^ a⌋₊.primesLE := by
  have hsub := Nat.primesLE_mono (Nat.floor_le_floor (rpow_le_rpow_of_exponent_le hY hla))
  have hdiff : shelf Y l a = ⌊Y ^ a⌋₊.primesLE \ ⌊Y ^ l⌋₊.primesLE := by
    ext p
    simp only [shelf, mem_filter, mem_sdiff]
    apply and_congr_right
    intro hp
    simp only [Nat.mem_primesLE, Nat.prime_of_mem_primesLE hp, and_true,
      Nat.le_floor_iff (rpow_nonneg (zero_le_one.trans hY) l), not_le]
  rw [hdiff, ← Z_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub]

private theorem Z_le_exp_sum {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    Z P ≤ exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) := by
  rw [Z_eq_ratio hp, mul_sum, exp_sum]
  apply prod_le_prod
  · intro p hm
    exact div_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr (by exact_mod_cast (hp p hm).one_le))
  · intro p hm
    have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hm).two_le
    have h₀ : (0 : ℝ) < p := by linarith
    have h₁ : 0 < (p : ℝ) - 1 := by linarith
    refine le_trans ?_ (add_one_le_exp _)
    rw [← div_eq_mul_inv (2 : ℝ) (p : ℝ), div_add_one h₀.ne', div_le_div_iff₀ h₁ h₀]
    nlinarith only [h₂]

/-- Shrink `l` so that the quotient of the two initial Euler products is eventually at least `D`. -/
private theorem large_shelf {a : ℝ} (ha : 0 < a) (D : ℝ) (hD : 0 < D)
    (hlo : ∀ Q : ℕ, log (Q + 1 : ℝ) ≤ Z Q.primesLE) :
    ∃ l : ℝ, 0 < l ∧ l < a ∧ ∀ᶠ Y : ℝ in atTop, D ≤ Z (shelf Y l a) := by
  obtain ⟨C, hC, hU⟩ := primesLE_upper
  let l := a / (1 + 3 * C * D)
  have hd : 1 < 1 + 3 * C * D := lt_add_of_pos_right _ (by positivity)
  have hl : 0 < l := div_pos ha (zero_lt_one.trans hd)
  have hla : l < a := div_lt_self ha hd
  have hcoeff : 3 * C * D * l ≤ a := by
    have he : l * (1 + 3 * C * D) = a := div_mul_cancel₀ _ (zero_lt_one.trans hd).ne'
    linarith only [he, hl]
  refine ⟨l, hl, hla, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop (1 / l)]
    with Y hY hlog
  have hY₀ := zero_lt_one.trans_le hY
  have htime : 1 ≤ l * log Y := (div_le_iff₀' hl).mp hlog
  let n := ⌊Y ^ l⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr (one_le_rpow hY hl.le)
  have hlogn : log n ≤ l * log Y := calc
    log n ≤ log (Y ^ l) := log_le_log (by exact_mod_cast hn) (Nat.floor_le (rpow_nonneg hY₀.le _))
    _ = l * log Y := log_rpow hY₀ l
  have hsmall : Z n.primesLE ≤ C * (3 * (l * log Y)) :=
    (hU n hn).trans (mul_le_mul_of_nonneg_left (by linarith only [htime, hlogn]) hC.le)
  apply le_of_mul_le_mul_left (a := Z n.primesLE) _ (Z_pos fun _ ↦ Nat.prime_of_mem_primesLE)
  calc
    Z n.primesLE * D ≤ C * (3 * (l * log Y)) * D := mul_le_mul_of_nonneg_right hsmall hD.le
    _ = (3 * C * D * l) * log Y := by ring
    _ ≤ a * log Y := mul_le_mul_of_nonneg_right hcoeff (log_nonneg hY)
    _ = log (Y ^ a) := (log_rpow hY₀ a).symm
    _ ≤ log (⌊Y ^ a⌋₊ + 1 : ℝ) := log_le_log (rpow_pos_of_pos hY₀ _) (Nat.lt_floor_add_one _).le
    _ ≤ Z ⌊Y ^ a⌋₊.primesLE := hlo _
    _ = Z n.primesLE * Z (shelf Y l a) := (shelf_factor hY hla.le).symm

/-- A bounded product on the omitted primes leaves reciprocal mass at least one. -/
theorem extract {a : ℝ} (K : ℝ) (ha : 0 < a)
    (hlo : ∀ Q : ℕ, Real.log (Q + 1 : ℝ) ≤ Z Q.primesLE) :
    ∃ l : ℝ, 0 < l ∧ l < a ∧ ∀ᶠ Y : ℝ in atTop, ∀ S : Finset ℕ,
      Z (shelf Y l a \ S) ≤ K → 1 ≤ ∑ p ∈ shelf Y l a ∩ S, (p : ℝ)⁻¹ := by
  let B := 1 + max K 0
  have hB : 0 < B := by dsimp [B]; linarith only [le_max_right K 0]
  have hKB : K ≤ B := by dsimp [B]; linarith only [le_max_left K 0]
  obtain ⟨l, hl, hla, hlarge⟩ := large_shelf ha (B * exp 2) (mul_pos hB (exp_pos _)) hlo
  refine ⟨l, hl, hla, ?_⟩
  filter_upwards [hlarge] with Y hY
  intro S hS
  let T := shelf Y l a
  have hp : ∀ p ∈ T ∩ S, p.Prime := fun _ h ↦
    Nat.prime_of_mem_primesLE (mem_filter.mp (mem_inter.mp h).1).1
  have he : exp 2 ≤ Z (T ∩ S) := by
    apply le_of_mul_le_mul_left _ hB
    calc
      B * exp 2 ≤ Z T := hY
      _ = Z (T \ S) * Z (T ∩ S) := by rw [← Z_union (disjoint_sdiff_inter T S), sdiff_union_inter]
      _ ≤ B * Z (T ∩ S) := mul_le_mul_of_nonneg_right (hS.trans hKB) (Z_pos hp).le
  change 1 ≤ ∑ p ∈ T ∩ S, (p : ℝ)⁻¹
  linarith only [exp_le_exp.mp (he.trans (Z_le_exp_sum hp))]

end
end Erdos970.Euler23
