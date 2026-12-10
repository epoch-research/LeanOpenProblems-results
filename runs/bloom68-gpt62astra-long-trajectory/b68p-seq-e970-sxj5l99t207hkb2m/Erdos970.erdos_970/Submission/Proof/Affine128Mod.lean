import Mathlib

/-! # The true denominator modulus and its legal classes on the signed owner index -/
namespace Erdos970.Research.Affine128
open Finset
noncomputable section

def rad (b : ℕ) := ∏ p∈b.primeFactors,p
def modulus (b : ℕ) := b*rad b

theorem rad_pos (b : ℕ) : 0<rad b := prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem rad_factors (b : ℕ) : (rad b).primeFactors = b.primeFactors := Nat.primeFactors_prod fun _ => Nat.prime_of_mem_primeFactors

theorem modulus_phi {b : ℕ} (hb : 0<b) : (modulus b).totient = b*(rad b).totient := by
  have factors : (modulus b).primeFactors = (rad b).primeFactors := by simp [modulus,Nat.primeFactors_mul hb.ne' (rad_pos b).ne',rad_factors]
  apply Nat.cast_injective (R:=ℚ)
  rw [Nat.totient_eq_mul_prod_factors,Nat.cast_mul,Nat.totient_eq_mul_prod_factors,factors]; simp [modulus,mul_assoc]

theorem coprime_modulus {b m : ℕ} (hm : m.Coprime b) : m.Coprime (modulus b) := hm.mul_right
  (Nat.Coprime.prod_right fun _ hp => hm.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp))

def denClasses (b : ℕ) (c : ℤ) : Finset (ZMod (modulus b)) :=
  ((range (rad b)).filter (fun r => (rad b).Coprime r)).image (fun r : ℕ => (b:ZMod (modulus b))*r+c)

private theorem den_inj {b : ℕ} (hb : 0<b) (c : ℤ) {r s : ℕ} (hr : r<rad b) (hs : s<rad b)
    (h : (b:ZMod (modulus b))*r+c=(b:ZMod (modulus b))*s+c) : r=s := by
  have hh := add_right_cancel h
  rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff] at hh
  exact (Nat.ModEq.mul_left_cancel' hb.ne' hh).eq_of_lt_of_lt hr hs

theorem card_denClasses {b : ℕ} (hb : 0<b) (c : ℤ) : (denClasses b c).card=(rad b).totient := by
  rw [denClasses,card_image_of_injOn, Nat.totient_eq_card_coprime]
  exact fun r hr s hs => den_inj hb c (mem_range.mp (mem_filter.mp hr).1) (mem_range.mp (mem_filter.mp hs).1)

theorem int_unit_of_coprime {a : ℤ} {n : ℕ} (h : a.natAbs.Coprime n) : IsUnit (a : ZMod n) := by
  cases a with
  | ofNat m => simpa using (ZMod.isUnit_iff_coprime m n).mpr h
  | negSucc m => simpa using ((ZMod.isUnit_iff_coprime (m+1) n).mpr h).neg

theorem denClasses_units {b : ℕ} {c : ℤ} (hc : c.natAbs.Coprime b) {v : ZMod (modulus b)} (hv : v ∈ denClasses b c) : IsUnit v := by
  obtain ⟨r,_,rfl⟩ := mem_image.mp hv
  have h : (((b:ℤ)*r+c).natAbs).Coprime b := by
    apply Nat.coprime_of_dvd; intro q hq hd hb
    have hq' : (q:ℤ) ∣ (b:ℤ)*r+c := Int.natCast_dvd.mpr hd
    have d : (q:ℤ) ∣ c := (dvd_add_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hb) (r:ℤ))).mp hq'
    exact hq.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (Int.natCast_dvd.mp d)) hb
  simpa using int_unit_of_coprime (coprime_modulus h)

/-- The index modulo `rad b` is legal exactly when it is a unit. This map
is well-defined on classes even though `b` is not inverted modulo `b*rad b`. -/
theorem denClass_of_index {b : ℕ} (c t : ℤ) (h : t.natAbs.Coprime (rad b)) : (b:ZMod (modulus b))*t+c ∈ denClasses b c := by
  let : NeZero (rad b) := ⟨(rad_pos b).ne'⟩
  let r := (t:ZMod (rad b)).val
  have hi := int_unit_of_coprime h
  have cp : r.Coprime (rad b) := by simpa [r] using ZMod.val_coe_unit_coprime hi.unit
  refine mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),cp.symm⟩,?_⟩
  congr 1
  have eqn : ((r:ℕ):ZMod (rad b))=(t:ZMod (rad b)) := ZMod.natCast_zmod_val _
  rw [← Int.cast_natCast,ZMod.intCast_eq_intCast_iff] at eqn
  have e := eqn.mul_left' (c := (b:ℤ))
  change _ ≡ _ [ZMOD _] at e
  rw [← Nat.cast_mul] at e
  unfold modulus
  exact_mod_cast (ZMod.intCast_eq_intCast_iff ..).mpr e

end
end Erdos970.Research.Affine128
