import Submission.Proof.ClipCount31
import Submission.Proof.Restrict30

/-! Exact finite endpoint conversions. No estimates or asymptotic input. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.ClipCount31
open Finset Restrict30
noncomputable section

/-- The fiscal unit with representative `t`, including negative representatives and modulus one. -/
def fiscalUnit {Q t : ℤ} (hQ : 0 ≤ Q) (ht : IsCoprime t Q) : (ZMod Q.toNat)ˣ :=
  ZMod.unitOfIsCoprime t (by simpa only [Int.toNat_of_nonneg hQ] using ht)

lemma natCast_modEq_fiscalUnit {Q t : ℤ} (hQ : 0 ≤ Q) (ht : IsCoprime t Q) (n : ℕ) :
    (n : ℤ) ≡ t [ZMOD Q] ↔ (n : ZMod Q.toNat) = fiscalUnit hQ ht := by
  simpa only [Int.cast_natCast, Int.toNat_of_nonneg hQ, fiscalUnit, ZMod.coe_unitOfIsCoprime]
    using (ZMod.intCast_eq_intCast_iff (n : ℤ) t Q.toNat).symm

lemma filter_Ioc_eq_ap_image {l r Q t : ℤ} (hl : 0 ≤ l) (hQ : 0 ≤ Q) (ht : IsCoprime t Q) :
    ((Ioc l r).filter fun m => m ≡ t [ZMOD Q]) =
      (ap l.toNat r.toNat (fiscalUnit hQ ht)).image (fun n : ℕ => (n : ℤ)) := by
  classical
  ext m
  simp only [ap, mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨hlm, hmr⟩, hm⟩
    have hm' : (m.toNat : ℤ) = m := by omega
    exact ⟨m.toNat, ⟨⟨by omega, by omega⟩, (natCast_modEq_fiscalUnit hQ ht _).mp (hm' ▸ hm)⟩, hm'⟩
  · rintro ⟨n, ⟨⟨hln, hnr⟩, hn⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, (natCast_modEq_fiscalUnit hQ ht _).mpr hn⟩

lemma sum_Ioc_eq_ap {l r Q t : ℤ} (hl : 0 ≤ l) (hQ : 0 ≤ Q) (ht : IsCoprime t Q) (f : ℕ → ℝ) :
    (∑ m ∈ Ioc l r with m ≡ t [ZMOD Q], f m.toNat) =
      ∑ n ∈ ap l.toNat r.toNat (fiscalUnit hQ ht), f n := by
  rw [filter_Ioc_eq_ap_image hl hQ ht, sum_image]
  · simp
  · intro a _ b _ h; change (a : ℤ) = (b : ℤ) at h; exact_mod_cast h

/-- Exact closed interval, as a single fiscal cell with basepoint one smaller. -/
lemma sum_Icc_eq_ap_pred {l r Q t : ℤ} (hl : 0 < l) (hQ : 0 ≤ Q) (ht : IsCoprime t Q) (f : ℕ → ℝ) :
    (∑ m ∈ Icc l r with m ≡ t [ZMOD Q], f m.toNat) =
      ∑ n ∈ ap (l-1).toNat r.toNat (fiscalUnit hQ ht), f n := by
  have he : Icc l r = Ioc (l-1) r := by ext m; simp only [mem_Icc, mem_Ioc]; omega
  rw [he]; exact sum_Ioc_eq_ap (by omega) hQ ht f

/-- Keep the original basepoint and width, retaining the left endpoint iff it is in the class. -/
lemma sum_Icc_eq_left_add_ap {l r Q t : ℤ} (hl : 0 ≤ l) (hlr : l ≤ r) (hQ : 0 ≤ Q)
    (ht : IsCoprime t Q) (f : ℕ → ℝ) :
    (∑ m ∈ Icc l r with m ≡ t [ZMOD Q], f m.toNat) =
      (if l ≡ t [ZMOD Q] then f l.toNat else 0) +
      ∑ n ∈ ap l.toNat r.toNat (fiscalUnit hQ ht), f n := by
  rw [← sum_Ioc_eq_ap hl hQ ht f, sum_filter, sum_filter, Icc_eq_cons_Ioc hlr, sum_cons]

end
end Erdos970.ClipCount31
