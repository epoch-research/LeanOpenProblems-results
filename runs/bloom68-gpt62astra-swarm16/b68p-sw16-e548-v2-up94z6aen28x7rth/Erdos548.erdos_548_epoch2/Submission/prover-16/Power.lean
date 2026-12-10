import FormalConjecturesUtil

/-! # Power series for host vertex words. -/
noncomputable section
open scoped Classical MvPowerSeries.WithPiTopology BigOperators
open Finset MvPowerSeries SimpleGraph

namespace Series548
variable {V : Type*} [Fintype V]

abbrev PS (V : Type*) := MvPowerSeries V ℕ

def letters (s : Finset V) : PS V := ∑ v ∈ s, MvPowerSeries.X v

def words (s : Finset V) : PS V := ∑' i : ℕ, letters s ^ i

abbrev allWords (V : Type*) [Fintype V] : PS V := words (univ : Finset V)

abbrev skips (G : SimpleGraph V) (v : V) : PS V := words ((G.neighborFinset v)ᶜ)
abbrev nexts (G : SimpleGraph V) (v : V) : PS V := letters (G.neighborFinset v)

theorem words_eq (s : Finset V) : words s = 1 + letters s * words s := by
  have h : Summable (fun i : ℕ ↦ letters s ^ i) :=
    MvPowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp [letters])
  simpa [words, pow_succ', Summable.tsum_mul_left _ h] using tsum_eq_zero_add' (f := fun i : ℕ ↦ letters s ^ i) (by
    simpa only [pow_succ'] using Summable.mul_left (letters s) h)

theorem words_step (G : SimpleGraph V) (v : V) :
    allWords V * skips G v * nexts G v + skips G v = allWords V := by
  let S := G.neighborFinset v
  let P := allWords V
  let R := skips G v
  have hs : letters S + letters Sᶜ = letters univ := sum_add_sum_compl ..
  have hp : P = 1 + (letters S + letters Sᶜ) * P := hs ▸ words_eq _
  have hr : R = 1 + letters Sᶜ * R := words_eq _
  have eq1 : P * R = R + P * R * letters S + P * R * letters Sᶜ := by
    nth_rw 1 [hp]; ring
  have eq2 : P * R = P + P * R * letters Sᶜ := by
    nth_rw 1 [hr]; ring
  ext m
  have he := congrArg (coeff m) (eq1.symm.trans eq2)
  simp only [map_add] at he ⊢
  change (coeff m) (P * R * letters S) + (coeff m) R = (coeff m) P
  omega

/-- Exponent vector of a squarefree monomial. -/
def mask (s : Finset V) : V →₀ ℕ := ∑ v ∈ s, Finsupp.single v 1

@[simp] theorem mask_apply (s : Finset V) (v : V) : mask s v = if v ∈ s then 1 else 0 := by
  simp [mask, Finset.sum_apply, Finsupp.single_apply]

@[simp] theorem mask_eq_zero_iff (s : Finset V) : mask s = 0 ↔ s = ∅ := by
  constructor
  · intro he
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro v hv
    have h := congrArg (fun m : V →₀ ℕ ↦ m v) he
    simp [hv] at h
  · rintro rfl; simp [mask]

abbrev square (s : Finset V) := coeff (R := ℕ) (mask s)

theorem sq_X_mul (s : Finset V) (v : V) (F : PS V) :
    square s (X v * F) = if v∈s then square (s.erase v) F else 0 := by
  rw [square, X, coeff_monomial_mul (R := ℕ) _ _ F 1]
  simp only [Finsupp.single_le_iff, mask_apply]
  by_cases hv : v ∈ s
  · have h : mask s - Finsupp.single v 1 = mask (s.erase v) := by
      ext w
      by_cases hw : v = w <;> simp_all [Finsupp.tsub_apply, Finsupp.single_apply, eq_comm (a:=w)]
    simp [hv, h]
  · simp [hv]

theorem sq_letters_mul (s : Finset V) (F : PS V) :
    square s (letters univ * F) = ∑ v ∈ s, square (s.erase v) F := by
  simp only [letters, sum_mul, map_sum, sq_X_mul]
  rw [Finset.sum_ite_mem]
  simp

@[simp] theorem square_one (s : Finset V) : square s 1 = if s=∅ then 1 else 0 := by
  simp [square, MvPowerSeries.coeff_one]

theorem square_words (s : Finset V) : square s (allWords V) = s.card.factorial := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have he := congrArg (square s) (words_eq (univ : Finset V))
    change square s (allWords V) = _ at he
    rw [he, map_add, square_one, sq_letters_mul]
    by_cases h0 : s = ∅
    · simp [h0]
    rw [if_neg h0, Nat.zero_add]
    have hs : ∑ v ∈ s, square (s.erase v) (allWords V) = ∑ _v ∈ s, (s.card-1).factorial := by
      refine sum_congr rfl fun v hv ↦ ?_
      rw [ih _ (erase_ssubset hv), card_erase_of_mem hv]
    rw [hs, sum_const, nsmul_eq_mul]
    have hp : 0 < s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
    exact (Nat.mul_factorial_pred (by omega : s.card ≠ 0)).symm.symm

theorem square_words_sq (s : Finset V) : square s ((allWords V)^2) = (s.card+1).factorial := by
  let P := allWords V
  have he : P^2 = P + letters univ * P^2 := by
    rw [pow_two]
    nth_rw 1 [show P=1+letters univ*P from words_eq _]; ring
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [show (allWords V)^2=P^2 from rfl, he, map_add, sq_letters_mul, show P=allWords V from rfl,
      square_words]
    have hsum : ∑ v ∈ s, square (s.erase v) ((allWords V)^2) = ∑ _v ∈ s, s.card.factorial := by
      refine sum_congr rfl fun v hv ↦ ?_
      rw [ih _ (erase_ssubset hv), card_erase_of_mem hv, Nat.sub_add_cancel (card_pos.mpr ⟨_,hv⟩)]
    rw [hsum, sum_const, nsmul_eq_mul, Nat.factorial_succ]
    simp only [Nat.cast_id]
    ring

end Series548
