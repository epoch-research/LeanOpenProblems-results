import Submission.E66LayoutBase

/-!
# Counting partial physical binary windows

Count literal ordered pairs with a fixed sum and a fixed top quotient of the
first site. A code need only recover the indicated windows. Unmarked bits are
not subdivided, have no carry guesses, and cost exactly their binary volume.
-/

noncomputable section
namespace E66BitCylinder
open E66Layout Finset

variable {ι : Type*} {T : ℕ} {s : ι → Slot}

/-- Install only the native windows one actually uses, not a common refinement
of both layouts. Adjacent intervals and the empty family are allowed. -/
structure Placed (T : ℕ) (s : ι → Slot) : Prop where
  fits : ∀ i, (s i).stop ≤ T
  apart : ∀ i j, i ≠ j → (s i).stop ≤ (s j).start ∨ (s j).stop ≤ (s i).start

abbrev BitIndex (s : ι → Slot) := (i : ι) × Fin (s i).bits

/-- Physical bit position, not an existential injection into an external label space. -/
def Placed.pos (h : Placed T s) : BitIndex s ↪ Fin T where
  toFun := fun ⟨i,k⟩ ↦ ⟨k.val + (s i).start, by
    have := h.fits i; have := k.isLt; unfold Slot.stop at *; omega⟩
  inj' := by
    rintro ⟨i,k⟩ ⟨j,l⟩ he
    have eq : k.val + (s i).start = l.val + (s j).start := congrArg Fin.val he
    by_cases ij : i = j
    · subst j; congr 1; exact Fin.ext (by omega)
    · rcases h.apart i j ij with hle|hle <;>
        (have := k.isLt; have := l.isLt; unfold Slot.stop at hle; omega)

/-- Reading an installed binary window preserves each of its real bits. -/
theorem bit_value (u : Slot) (a : ℕ) (k : Fin u.bits) :
    (u.value a).testBit k.val = a.testBit (k.val + u.start) := by
  simp [Slot.value, Slot.radix, Nat.testBit_mod_two_pow, k.isLt, Nat.testBit_div_two_pow]

private def paint (h : Placed T s) (a : ℕ) (f : BitIndex s → Bool) (j : Fin T) : Bool :=
  open Classical in if hj : ∃ k, h.pos k = j then f hj.choose else a.testBit j.val

private theorem paint_on (h : Placed T s) (a : ℕ) (f : BitIndex s → Bool) (k : BitIndex s) :
    paint h a f (h.pos k) = f k := by
  classical
  have hv : ∃ v, h.pos v = h.pos k := ⟨k,rfl⟩
  rw [paint, dif_pos hv, h.pos.injective hv.choose_spec]

/-- The code may depend on the whole ordered pair. Its only obligation is to
recover the actual first site's digits at the disjoint windows. This multiplies
through by the whole window volume, so there is no division rounding at all. -/
theorem card_code [Fintype ι] (h : Placed T s) {n J : ℕ} {B : Type*} [Fintype B]
    (E : Finset (ℕ × ℕ)) (code : E → B)
    (total : ∀ x ∈ E, x.1 + x.2 = n) (block : ∀ x ∈ E, x.1 / 2^T = J)
    (read : ∀ x y : E, code x = code y → ∀ i, (s i).value x.val.1 = (s i).value y.val.1) :
    E.card * (∏ i, (s i).radix) ≤ Fintype.card B * 2^T := by
  classical
  let enc : E × (BitIndex s → Bool) → B × (Fin T → Bool) :=
    fun ⟨x,f⟩ ↦ (code x, paint h x.val.1 f)
  have hi : Function.Injective enc := by
    rintro ⟨x,f⟩ ⟨y,g⟩ he
    have hc : code x = code y := congrArg Prod.fst he
    have hp : paint h x.val.1 f = paint h y.val.1 g := congrArg Prod.snd he
    have hf : f = g := funext fun k ↦ by simpa only [paint_on] using congrFun hp (h.pos k)
    have ha : x.val.1 = y.val.1 := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases low : j < T
      · let z : Fin T := ⟨j,low⟩
        by_cases inside : ∃ k, h.pos k = z
        · obtain ⟨⟨i,k⟩,eq⟩ := inside
          have v : k.val + (s i).start = j := congrArg Fin.val eq
          rw [← v, ← bit_value, ← bit_value, read x y hc i]
        · simpa only [paint, dif_neg inside] using congrFun hp z
      · have eq := (block _ x.property).trans (block _ y.property).symm
        have hh := congrArg (fun a : ℕ ↦ a.testBit (j-T)) eq
        simpa only [Nat.testBit_div_two_pow, Nat.sub_add_cancel (Nat.le_of_not_gt low)] using hh
    have hb : x.val.2 = y.val.2 := by have := total _ x.property; have := total _ y.property; omega
    exact Prod.ext (Subtype.ext (Prod.ext ha hb)) hf
  have hc := Fintype.card_le_of_injective _ hi
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_bool,
    BitIndex, Fintype.card_sigma, Fintype.card_fin, Slot.radix, prod_pow_eq_pow_sum] using hc

end E66BitCylinder
