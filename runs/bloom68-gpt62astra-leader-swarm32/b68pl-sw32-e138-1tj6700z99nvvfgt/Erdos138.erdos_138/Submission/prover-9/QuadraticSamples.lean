import FormalConjecturesUtil

/-! # Fiber bounds for sampled quadratics in quantized boxes -/

namespace Erdos138.Quantized

/-- Each value of a genuine quadratic occurs at most twice on distinct samples
in any integral domain. `u` need only be injective on the selected index set. -/
theorem quad_fiber_card_le_two {ι R : Type*} [DecidableEq R] [CommRing R] [IsDomain R]
    {u : ι → R} (s : Finset ι) (hu : Set.InjOn u s) (A B C : R) (hC : C ≠ 0) (z : R) :
    (s.filter (fun i ↦ A + B * u i + C * (u i)^2 = z)).card ≤ 2 := by
  classical
  let f := s.filter (fun i ↦ A + B * u i + C * (u i)^2 = z)
  let p : Polynomial R := Polynomial.C C * Polynomial.X^2 + Polynomial.C B * Polynomial.X + Polynomial.C (A-z)
  have hnd : p.natDegree = 2 := Polynomial.natDegree_quadratic hC
  have hp : p ≠ 0 := fun h ↦ by simp [h] at hnd
  have hf : (f.image u).val ⊆ p.roots := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have he := (Finset.mem_filter.mp hi).2
    rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    simp [p]
    linear_combination he
  have hle := Polynomial.card_le_degree_of_subset_roots hf
  rwa [hnd, Finset.card_image_of_injOn (hu.mono (Finset.filter_subset _ _))] at hle

/-- Thus each subset sees at least half as many distinct scalar (possibly modular)
addresses as time samples. -/
theorem card_le_two_mul_quadImage {ι R : Type*} [DecidableEq R] [CommRing R] [IsDomain R]
    {u : ι → R} (s : Finset ι) (hu : Set.InjOn u s) (A B C : R) (hC : C ≠ 0) :
    s.card ≤ 2 * (s.image (fun i ↦ A + B * u i + C * (u i)^2)).card :=
  s.card_le_mul_card_image 2 fun z _ ↦ quad_fiber_card_le_two s hu A B C hC z

/-- A `Fin k` counter is injective after reduction modulo any prime at least `k`. -/
theorem fin_cast_zmod_injective {p k : ℕ} [Fact p.Prime] (hkp : k ≤ p) :
    Function.Injective (fun i : Fin k ↦ ((i : ℕ) : ZMod p)) := by
  intro i j hij
  apply Fin.ext
  apply congrArg ZMod.val at hij
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hkp), Nat.mod_eq_of_lt (j.isLt.trans_le hkp)] using hij

/-- Integer quadratic profiles in a modular row, uniformly on every subset. -/
theorem quad_mod_fiber_le {p k : ℕ} [Fact p.Prime] (hkp : k ≤ p) (s : Finset (Fin k))
    (A B C : ℤ) (hC : (C : ZMod p) ≠ 0) (z : ZMod p) :
    (s.filter (fun i ↦ ((A + B * i.val + C * (i.val : ℤ)^2 : ℤ) : ZMod p) = z)).card ≤ 2 := by
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow] using
    quad_fiber_card_le_two s (fin_cast_zmod_injective hkp).injOn (A : ZMod p) B C hC z

/-- Integer quadratic profiles in an ordinary row. -/
theorem quad_int_fiber_le {k : ℕ} (s : Finset (Fin k)) (A B C : ℤ) (hC : C ≠ 0) (z : ℤ) :
    (s.filter (fun i ↦ A + B * i.val + C * (i.val : ℤ)^2 = z)).card ≤ 2 :=
  quad_fiber_card_le_two s ((Int.ofNat_injective.comp Fin.val_injective).injOn) A B C hC z

end Erdos138.Quantized
