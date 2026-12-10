import FormalConjecturesUtil

/-! Convert an integer tuple without ternary relations to a sum-distinct finset of naturals. -/

namespace E1
open Finset

theorem finset_of_signed {n N : ℕ} (v : Fin n → ℤ)
    (hv : ∀ d : Fin n → ℤ, (∀ i, |d i| ≤ 1) →
      (∑ i, d i * v i) = 0 → ∀ i, d i = 0)
    (ub : ∀ i, |v i| ≤ N) :
    ∃ A : Finset ℕ, A.card = n ∧ A ⊆ Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  let f (i : Fin n) : ℕ := (v i).natAbs
  have hnz (i : Fin n) : v i ≠ 0 := by
    intro hz
    have := hv (fun j => if j=i then 1 else 0)
      (fun j => by split <;> norm_num) (by simp [ite_mul, hz]) i
    simp at this
  have hsign (i : Fin n) : (v i).sign ≠ 0 := by
    have h := Int.abs_sign_of_ne_zero (hnz i)
    intro hz; simp [hz] at h
  have hfS : Function.Injective (fun S : Finset (Fin n) => S.sum f) := by
    intro S T hst
    let c (i : Fin n) : ℤ := (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0)
    have hc (i : Fin n) : |c i| ≤ 1 := by simp only [c]; split_ifs <;> norm_num
    have he : ∑ i, c i * (v i).sign * v i = 0 := by
      simp only [Int.sign_mul_self_eq_abs, ← Int.natCast_natAbs, c, sub_mul,
        ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_mem, univ_inter, ← Nat.cast_sum]
      change (↑(S.sum f) : ℤ) - ↑(T.sum f) = 0
      exact sub_eq_zero.mpr (congrArg _ hst)
    have hh := hv (fun i => c i * (v i).sign)
      (fun i => by rw [abs_mul, Int.abs_sign_of_ne_zero (hnz i), mul_one]; exact hc i) he
    ext i
    have hzero : c i = 0 := (mul_eq_zero.mp (hh i)).resolve_right (hsign i)
    dsimp [c] at hzero; split_ifs at hzero <;> simp_all
  have hf : Function.Injective f := by
    intro i j hij
    apply Finset.singleton_injective
    apply hfS
    simpa using hij
  let A := univ.image f
  refine ⟨A, by simp [A, card_image_of_injective _ hf], ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    have nz : 0 < f i := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hnz i))
    have hle := ub i
    rw [← Int.natCast_natAbs] at hle
    exact mem_Icc.mpr ⟨nz, by exact_mod_cast hle⟩
  · let back (S : Finset ℕ) := univ.filter (fun i : Fin n => f i ∈ S)
    have him (S : Finset ℕ) (hS : S⊆A) : (back S).image f = S := by
      ext x; simp only [back, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        obtain ⟨i, -, eq⟩ := mem_image.mp (hS hx)
        exact ⟨i, eq ▸ hx, eq⟩
    have hsum (S : Finset ℕ) (hS : S⊆A) : (back S).sum f = S.sum id := by
      calc
        _ = ((back S).image f).sum id := by rw [sum_image hf.injOn]; rfl
        _ = _ := by rw [him S hS]
    rintro ⟨S,hS⟩ ⟨T,hT⟩ eq
    replace hS := mem_powerset.mp hS
    replace hT := mem_powerset.mp hT
    change S.sum id = T.sum id at eq
    have hback : back S = back T := hfS ((hsum S hS).trans (eq.trans (hsum T hT).symm))
    apply Subtype.ext
    exact (him S hS).symm.trans ((congrArg (Finset.image f) hback).trans (him T hT))

end E1
