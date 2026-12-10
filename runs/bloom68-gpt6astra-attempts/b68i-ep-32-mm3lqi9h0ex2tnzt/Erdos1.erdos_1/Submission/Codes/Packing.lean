import Submission.Codes.Words

/-! Scalar root translation and the perfect cyclic packing of the detecting tags. -/

set_option autoImplicit false

namespace Erdos1Counterexample
namespace Codes

/-- The auxiliary integer subset sum. -/
def value : {l : ℕ} → Word l → ℤ
  | 0, b => bitVal b
  | l+1, (x,y,b) =>
    2 * (cap l : ℤ) * value x + 2 * ((cap l : ℤ) - root l) * value y +
      (root (l+1) : ℤ) * bitVal b

/-- The integer-linear functional on tags. -/
def tagValue : {l : ℕ} → Tag l → ℤ
  | 0, _ => 0
  | l+1, (q,h,k) => (root l : ℤ)^2 * q +
    2 * (cap l : ℤ) * tagValue h + 2 * ((cap l : ℤ) - root l) * tagValue k

theorem value_tag {l : ℕ} (w : Word l) :
    value w = (root l : ℤ) * size w + tagValue (tag w) := by
  induction l with
  | zero => simp [value, size, tagValue]
  | succ l ih =>
    rcases w with ⟨x,y,b⟩
    simp only [value, size, tag, tagValue, ih, root_succ_int]
    ring

def residue {l : ℕ} (w : Word l) : ZMod (root l) := (value w : ZMod (root l))

theorem residue_eq_of_tag {l : ℕ} {x y : Word l} (h : tag x = tag y) :
    residue x = residue y := by
  simp [residue, value_tag, h]

/-- Audited root-addition rule.  When the second child carries, the first child
is deliberately left unchanged. -/
theorem root_step {l : ℕ} (w : Word l) :
    ∃ w' : Word l, value w' = value w + root l ∨
      value w' = value w + root l - cap l := by
  induction l with
  | zero =>
    cases w with
    | false => exact ⟨true, Or.inl rfl⟩
    | true => exact ⟨false, Or.inr rfl⟩
  | succ l ih =>
    rcases w with ⟨x,y,b⟩
    cases b with
    | false =>
      refine ⟨(x,y,true), Or.inl ?_⟩
      simp [value]
    | true =>
      obtain ⟨y', hy | hy⟩ := ih y
      · obtain ⟨x', hx | hx⟩ := ih x
        · refine ⟨(x',y',false), Or.inl ?_⟩
          simp only [value, bitVal_false, bitVal_true, hx, hy, root_succ_int]
          ring
        · refine ⟨(x',y',false), Or.inr ?_⟩
          simp only [value, bitVal_false, bitVal_true, hx, hy, root_succ_int,
            cap_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
      · refine ⟨(x,y',false), Or.inr ?_⟩
        simp only [value, bitVal_false, bitVal_true, hy, root_succ_int,
          cap_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- A finite root-translation system with coprime step meets every root residue.
The maximum in an occupied residue forces the subtract-`U` alternative. -/
theorem finite_residue_coverage {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℤ) (r U : ℕ) (hr : 0 < r) (hcop : U.Coprime r)
    (hstep : ∀ x, ∃ y, f y = f x + r ∨ f y = f x + r - U) :
    Function.Surjective (fun x => (f x : ZMod r)) := by
  classical
  let : NeZero r := ⟨ne_of_gt hr⟩
  have step (z : ZMod r) (hz : ∃ x, (f x : ZMod r) = z) :
      ∃ x, (f x : ZMod r) = z - (U : ZMod r) := by
    let s := Finset.univ.filter (fun x => (f x : ZMod r) = z)
    obtain ⟨x,hx⟩ := hz
    have hne : s.Nonempty := ⟨x, by simp [s, hx]⟩
    obtain ⟨v,hv,hmax⟩ := s.exists_max_image f hne
    have hvz : (f v : ZMod r) = z := (Finset.mem_filter.mp hv).2
    obtain ⟨v',h | h⟩ := hstep v
    · have hv'z : (f v' : ZMod r) = z := by simp [h, hvz]
      have hm := hmax v' (by simp [s, hv'z])
      have hr' : (0 : ℤ) < r := by exact_mod_cast hr
      omega
    · exact ⟨v', by simp [h, hvz]⟩
  let x₀ : α := Classical.choice inferInstance
  let z₀ : ZMod r := (f x₀ : ZMod r)
  have iter (n : ℕ) : ∃ x, (f x : ZMod r) = z₀ - (n : ZMod r) * U := by
    induction n with
    | zero => exact ⟨x₀, by simp [z₀]⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := step _ ih
      refine ⟨x, hx.trans ?_⟩
      push_cast
      ring
  intro z
  obtain ⟨x,hx⟩ := iter (((z₀ - z) * (U : ZMod r)⁻¹).val)
  refine ⟨x, hx.trans ?_⟩
  rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (U : ZMod r),
    ZMod.coe_mul_inv_eq_one U hcop, mul_one, sub_sub_cancel]

theorem residue_surjective (l : ℕ) : Function.Surjective (@residue l) :=
  finite_residue_coverage value (root l) (cap l) (root_bounds l).1
    (cap_coprime_root l) root_step

/-- The peaks, equivalently the tags, are a complete irredundant system of
residues modulo the root. -/
theorem peak_residue_bijective (l : ℕ) :
    Function.Bijective (fun p : Peak l => residue p.val) := by
  let : NeZero (root l) := ⟨ne_of_gt (root_bounds l).1⟩
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro z
    obtain ⟨w,hw⟩ := residue_surjective l z
    obtain ⟨p,hp⟩ := exists_peak w
    exact ⟨p, (residue_eq_of_tag hp).trans hw⟩
  · simp

/-- The balanced cyclic code, in recursive word coordinates. -/
theorem balanced_words {l : ℕ} {x y : Word l}
    (hs : size x = size y) (hr : residue x = residue y) : x = y := by
  obtain ⟨p,hp⟩ := exists_peak x
  obtain ⟨q,hq⟩ := exists_peak y
  have hpq : p = q := (peak_residue_bijective l).1
    ((residue_eq_of_tag hp).trans (hr.trans (residue_eq_of_tag hq).symm))
  apply tag_size_injective _ hs
  exact hp.symm.trans (hpq ▸ hq)

end Codes
end Erdos1Counterexample
