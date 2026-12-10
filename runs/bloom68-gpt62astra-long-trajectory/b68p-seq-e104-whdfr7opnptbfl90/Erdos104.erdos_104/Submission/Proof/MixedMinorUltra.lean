import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

/-! # A field of sequences with varying coefficient fields

The quotient by eventual zero along the cofinite ultrafilter extension is a
field. All pointwise transfer statements below use the actual quotient map.
-/
namespace MixedMinor.Ultra
noncomputable section
open Filter
abbrev U := (hyperfilter ℕ).toFilter
variable (F : ℕ → Type*) [∀ n, Field (F n)]
abbrev Seq := ∀ n, F n

def vanishing : Ideal (Seq F) where
  carrier := {x | ∀ᶠ n in U, x n = 0}
  add_mem' {x y} hx hy := by filter_upwards [hx,hy] with n hn hn'; exact show x n + y n = 0 by rw [hn,hn',zero_add]
  zero_mem' := Eventually.of_forall fun _ ↦ rfl
  smul_mem' x y hy := by filter_upwards [hy] with n hn; exact show x n*y n = 0 by rw [hn,mul_zero]

instance : (vanishing F).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h ↦ ?_,fun J x hJ hx hxJ ↦ ?_⟩
  · obtain ⟨n,hn⟩ := (show ∀ᶠ n in U, (1 : F n) = 0 from h).exists
    exact one_ne_zero hn
  · have hne : ∀ᶠ n in U, x n ≠ 0 := Ultrafilter.eventually_not.mpr hx
    have h' : 1 - x⁻¹*x ∈ vanishing F := hne.mono fun n hn ↦ show 1 - (x n)⁻¹*x n = 0 by simp [hn]
    simpa using J.add_mem (hJ h') (J.mul_mem_left x⁻¹ hxJ)

abbrev Limit := Seq F ⧸ vanishing F
noncomputable instance : Field (Limit F) := Ideal.Quotient.field _
abbrev val : Seq F →+* Limit F := Ideal.Quotient.mk _

@[simp] theorem eq_zero (x : Seq F) : val F x = 0 ↔ ∀ᶠ n in U, x n = 0 := Ideal.Quotient.eq_zero_iff_mem

theorem eq_iff (x y : Seq F) : val F x = val F y ↔ ∀ᶠ n in U, x n = y n := by
  rw [← sub_eq_zero,← map_sub,eq_zero]; exact eventually_congr (Eventually.of_forall fun _ ↦ sub_eq_zero)

theorem val_ne_zero {x : Seq F} (h : ∀ n, x n ≠ 0) : val F x ≠ 0 :=
  fun hz ↦ let ⟨n,hn⟩ := ((eq_zero F x).mp hz).exists; h n hn

instance [∀ n, CharZero (F n)] : CharZero (Limit F) where
  cast_injective a b h := by
    have he : val F (a : Seq F) = val F (b : Seq F) := by simpa only [map_natCast] using h
    obtain ⟨n,hn⟩ := ((eq_iff F _ _).mp he).exists
    exact Nat.cast_injective (R := F n) hn

theorem val_inv (x : Seq F) : val F x⁻¹ = (val F x)⁻¹ := by
  by_cases h : val F x = 0
  · rw [h,inv_zero,eq_zero]; exact ((eq_zero F _).mp h).mono fun n hn ↦ show (x n)⁻¹ = 0 by simp [hn]
  · rw [← one_div (val F x)]; apply (eq_div_iff h).mpr
    rw [← map_mul,← (val F).map_one,eq_iff]
    exact (Ultrafilter.eventually_not.mpr (mt (eq_zero F _).mpr h)).mono fun n hn ↦ inv_mul_cancel₀ hn

theorem val_div (x y : Seq F) : val F (x/y) = val F x / val F y := by rw [div_eq_mul_inv,map_mul,val_inv,div_eq_mul_inv]

theorem surj : Function.Surjective (val F) := Ideal.Quotient.mk_surjective

end
end MixedMinor.Ultra
