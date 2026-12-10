import Submission.Proof66.Research.SlopeData
import Submission.Proof66.Research.Squareclass
/-! # Cast bounds and the squareclass interface for cleared slopes -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
namespace Erdos66.SlopeData
variable {ι : Type*} [Fintype ι]

def castThreshold (d : ι → ℕ) (η : ℕ) (s : ι → Bool) :=
  2 + mass d η + ∑ i, (c d η s i + 2 * d i)

structure CastFacts (K : Type*) [Field K] (d : ι → ℕ) (η : ℕ) (s : ι → Bool) : Prop where
  two_ne_zero : (2 : K) ≠ 0
  eta_ne_zero : (η : K) ≠ 0
  mass_ne_zero : (mass d η : K) ≠ 0
  d_ne_zero (i : ι) : (d i : K) ≠ 0
  c_ne_zero (i : ι) : (c d η s i : K) ≠ 0
  dSum_ne_zero (i j : ι) : (d i : K) + (d j : K) ≠ 0
  cast_d_injective : Function.Injective fun i ↦ (d i : K)

theorem castFacts_of_lt_char (K : Type*) [Field K] {ℓ : ℕ} [CharP K ℓ]
    {d : ι → ℕ} {η : ℕ} {s : ι → Bool} (hd : ∀ i, 0 < d i) (hη : 0 < η)
    (hinj : Function.Injective d) (hℓ : castThreshold d η s < ℓ) : CastFacts K d η s := by
  have h₀ {n : ℕ} (hp : 0 < n) (hl : n < ℓ) : (n : K) ≠ 0 :=
    fun h ↦ Nat.not_dvd_of_pos_of_lt hp hl ((CharP.cast_eq_zero_iff K ℓ n).mp h)
  let W := ∑ i, (c d η s i + 2 * d i)
  change 2 + mass d η + W < ℓ at hℓ
  have hW (i : ι) : c d η s i + 2 * d i ≤ W := Finset.single_le_sum (f := fun j ↦ c d η s j + 2 * d j) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hprod : 0 < ∏ i, d i := Finset.prod_pos fun i _ ↦ hd i
  have hm : 0 < mass d η := mul_pos hη hprod
  have hηm : η ≤ mass d η := Nat.le_mul_of_pos_right η hprod
  have hdi (i : ι) : d i < ℓ := by have := hW i; omega
  refine ⟨h₀ (n := 2) (by decide) (by omega), h₀ hη (by omega), h₀ hm (by omega),
    fun i ↦ h₀ (hd i) (hdi i), ?_, ?_, ?_⟩
  · intro i
    apply h₀ _ (by have := hW i; omega)
    dsimp [c]; split <;> positivity [hd i]
  · intro i j
    rw [← Nat.cast_add]
    exact h₀ (add_pos (hd i) (hd j)) (by have := hW i; have := hW j; omega)
  · intro i j h
    exact hinj (CharP.natCast_injOn_Iio K ℓ (hdi i) (hdi j) h)

omit [Fintype ι] in
theorem prod_c_nonsquare_of_private_primes (d ℓ : ι → ℕ) (η : ℕ) (s : ι → Bool)
    (hp : ∀ i, (ℓ i).Prime) (hone : ∀ i, ℓ i ∣ d i) (hnot : ∀ i, ¬ℓ i ^ 2 ∣ d i)
    (hother : ∀ i j, i ≠ j → ¬ℓ i ∣ d j) (hη : ∀ i, ¬ℓ i ∣ η)
    {S : Finset ι} (hS : S.Nonempty) : ¬IsSquare (∏ i ∈ S, (c d η s i : ℚ)) := by
  have h := Erdos66.Squareclass.prod_nonsquare_of_private_primes d ℓ η hp hone hnot hother hη
    (fun i ↦ (s i).toNat) hS
  convert! h using 2
  apply Finset.prod_congr rfl
  intro i hi
  cases he : s i <;> simp [c, he]

end Erdos66.SlopeData
