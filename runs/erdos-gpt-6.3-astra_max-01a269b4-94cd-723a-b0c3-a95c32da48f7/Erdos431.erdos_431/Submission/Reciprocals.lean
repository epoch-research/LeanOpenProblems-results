import Submission.Descent
import Mathlib.Algebra.Field.ZMod

/-! Nondegeneracy of the reciprocal equation on a proper cube of primes. -/
namespace Erdos431.Cube
open Finset
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B] {N P : ℕ}

def numerator (p : B → ℕ) (e : B → ℤ) : ℤ :=
  ∑ i, e i * ((∏ j ∈ univ.erase i, p j : ℕ) : ℤ)

private theorem numerator_ne_zero [Nonempty B] (p : B → ℕ) (e : B → ℤ)
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (he : ∀ i, e i = 1 ∨ e i = -1) :
    numerator p e ≠ 0 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty B›
  have : Fact (p i).Prime := ⟨hp i⟩
  suffices h : (numerator p e : ZMod (p i)) ≠ 0 by exact fun h0 ↦ h (by rw [h0,Int.cast_zero])
  unfold numerator
  rw [Int.cast_sum,sum_eq_single i]
  · rw [Int.cast_mul,Int.cast_natCast,Nat.cast_prod]
    refine mul_ne_zero ?_ (prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    · rcases he i with h|h <;> simp [h]
    · rw [Ne, ZMod.natCast_eq_zero_iff,(Nat.prime_dvd_prime_iff_eq (hp _) (hp _))]
      exact fun heq ↦ (mem_erase.mp hj).1 (hi heq.symm)
  · intro j _ hji
    rw [Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr
      (dvd_prod_of_mem p (mem_erase.mpr ⟨Ne.symm hji,mem_univ i⟩)),mul_zero]
  · simp

private theorem numerator_bound (p : B → ℕ) (e : B → ℤ) (hP : 0 < P)
    (hp : ∀ i, p i ≤ P) (he : ∀ i, e i = 1 ∨ e i = -1) :
    (numerator p e).natAbs ≤ Fintype.card B * P ^ Fintype.card B := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  conv_rhs => rw [← card_univ, ← Nat.nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Int.natAbs_mul,Int.natAbs_natCast,show (e i).natAbs = 1 by
    rcases he i with h|h <;> simp [h],one_mul]
  apply (prod_le_prod' (s := univ.erase i) (g := fun _ ↦ P) (fun j _ ↦ hp j)).trans
  rw [prod_const]; exact Nat.pow_le_pow_right hP card_erase_le

theorem fraction_ne_zero [Nonempty B] [Fact N.Prime] (p : B → ℕ) (e : B → ℤ)
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (he : ∀ i, e i = 1 ∨ e i = -1)
    (hP : 0 < P) (hU : ∀ i, p i ≤ P) (hN : Fintype.card B * P ^ Fintype.card B < N)
    (hPN : P < N) : (∑ i, (e i : ZMod N) / (p i : ZMod N)) ≠ 0 := by
  have heq : (∑ i, (e i : ZMod N) / (p i : ZMod N)) * (∏ i, (p i : ZMod N)) = (numerator p e : ZMod N) := by
    simp only [sum_mul,numerator,Int.cast_sum,Int.cast_prod,Int.cast_mul,Int.cast_natCast, Nat.cast_prod]
    refine sum_congr rfl fun i _ ↦ ?_
    have hn : (p i : ZMod N) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun hd ↦ ((hU i).trans_lt hPN).not_ge (Nat.le_of_dvd (hp i).pos hd)
    rw [← mul_prod_erase _ (fun j ↦ (p j : ZMod N)) (mem_univ i), ← mul_assoc,
      div_mul_cancel₀ _ hn]
  intro h0
  rw [h0,zero_mul,eq_comm,ZMod.intCast_zmod_eq_zero_iff_dvd,← Int.natAbs_dvd_natAbs,
    Int.natAbs_natCast] at heq
  exact ((numerator_bound p e hP hU he).trans_lt hN).not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr (numerator_ne_zero p e hp hi he)) heq)

theorem reciprocal_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] [Fact N.Prime]
    (p : Vertex ι → ℕ) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hP : 0 < P) (hU : ∀ i, p i ≤ P) (hN : 2^Fintype.card ι * P ^ (2^Fintype.card ι) < N)
    (hPN : P < N) : reciprocal (fun i ↦ (p i : ZMod N)) ≠ 0 := by
  let e (i : Vertex ι) := if (walsh univ i : ZMod N) = 1 then (1:ℤ) else -1
  have he (i : Vertex ι) : e i = 1 ∨ e i = -1 := by unfold e; split <;> simp
  have hc (i : Vertex ι) : (e i : ZMod N) = walsh univ i := by
    unfold e; split
    · rename_i hi; simp [hi]
    · rename_i hi; simp [(walsh_sign univ i).resolve_left hi]
  have hn := fraction_ne_zero (N := N) p e hp hi he hP hU (by simpa [Vertex] using hN) hPN
  simpa only [hc,reciprocal] using hn
end
end Erdos431.Cube
