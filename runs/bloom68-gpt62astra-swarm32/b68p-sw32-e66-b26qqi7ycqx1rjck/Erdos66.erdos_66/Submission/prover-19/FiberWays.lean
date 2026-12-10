import Submission.DigitDP
import Submission.FiberDigits

/-! # Physical fiber-pair multiplicities are the integer digit-transfer weights -/

namespace Erdos66.Roll.Chart
open Finset DigitDP
noncomputable section
open scoped Classical
variable {κ : Type*} (c : Chart)

/-- Allowed whole slot digits with the specified key. -/
def fiberDigits (k : Key) (j : ℕ) : Finset (Fin (c.slot j).r) :=
  univ.filter fun x => c.fiberAllows k j x.val

/-- A finite lookup may be restricted to any key-pair family `κ`, e.g. two fixed stages. -/
def dpSlot (left right : κ → Key) (j : ℕ) : DigitDP.Slot κ where
  r := (c.slot j).r
  hr := (c.slot j).pos
  left k := c.fiberDigits (left k) j
  right k := c.fiberDigits (right k) j

/-- Consecutive physical DP slots in ascending order. -/
def dpSpan (left right : κ → Key) (lo : ℕ) : ℕ → List (DigitDP.Slot κ)
  | 0 => []
  | d+1 => c.dpSlot left right lo :: dpSpan left right (lo+1) d
termination_by d => d

theorem period_dpSpan_mul (left right : κ → Key) (lo d : ℕ) :
    c.place lo * period (c.dpSpan left right lo d) = c.place (lo+d) := by
  induction d generalizing lo with
  | zero => simp [dpSpan,period]
  | succ d ih =>
    simp only [dpSpan,period,dpSlot,← Nat.mul_assoc,← c.place_succ,ih]
    congr 1; omega

@[simp] theorem period_dpSpan_zero (left right : κ → Key) (d : ℕ) :
    period (c.dpSpan left right 0 d) = c.place d := by simpa using c.period_dpSpan_mul left right 0 d

private theorem values_dpcons (left right : κ → Key) (j : ℕ) (l : List (DigitDP.Slot κ))
    (side : Bool) (k : κ) : values (c.dpSlot left right j :: l) side k =
    glue (c.fiberDigits (if side then right k else left k) j) (values l side k) := by
  cases side <;> rfl

/-- Quotients accepted by the physical slots are exactly the points passing their separate
coordinate tests, including the terminal size test. -/
theorem mem_values_dpSpan (left right : κ → Key) (lo d a : ℕ) (k : κ) (side : Bool) :
    a / c.place lo ∈ values (c.dpSpan left right lo d) side k ↔
      a / c.place (lo+d) = 0 ∧ ∀ j, lo ≤ j → j < lo+d →
        c.fiberAllows (if side then right k else left k) j (c.digit a j) := by
  induction d generalizing lo with
  | zero =>
    simp only [dpSpan,values,mem_singleton,add_zero]
    exact ⟨fun h => ⟨h,fun j ha hb => False.elim (hb.not_ge ha)⟩, And.left⟩
  | succ d ih =>
    rw [dpSpan,values_dpcons,mem_glue_iff (c.slot lo).pos]
    simp only [fiberDigits,mem_filter,mem_univ,true_and, Nat.div_div_eq_div_mul, ← c.place_succ, ih]
    rw [show lo+(d+1) = (lo+1)+d by omega]
    constructor
    · rintro ⟨hL,h0,hI⟩
      refine ⟨h0,fun j hj hhi => ?_⟩
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact hL
      · exact hI _ hlt hhi
    · rintro ⟨h0,hAll⟩
      exact ⟨hAll lo (Nat.le_refl _) (by omega),h0,fun j hj hhi => hAll j (by omega) hhi⟩

/-- No geometric or label distribution hypotheses are needed: this statement is true of
any disjoint partial labeling and any realized support key. -/
theorem mem_values_iff_inFiber (left right : κ → Key) (d a : ℕ) (k : κ) (side : Bool)
    (hk : (if side then right k else left k).i < d) (hr : c.realized (if side then right k else left k)) :
    a ∈ values (c.dpSpan left right 0 d) side k ↔ c.inFiber (if side then right k else left k) a := by
  have H := c.mem_values_dpSpan left right 0 d a k side
  simp only [c.place_zero,Nat.div_one,zero_add,Nat.zero_le,forall_const] at H
  rw [H, Nat.div_eq_zero_iff_lt (c.place_pos d)]
  constructor
  · rintro ⟨ha,hA⟩
    exact (c.fiber_iff_box ha hk hr).mpr hA
  · intro ha
    have hs := c.stage_of_mem_fiber ha
    have ha' := c.lt_place_succ_stage a
    rw [hs] at ha'
    exact ⟨ha'.trans_le (c.strictMono_place.monotone hk), fun j _ => c.fiberAllows_of_mem ha j⟩

/-- Total ordered multiplicity of a given pair of physical keys. -/
def fullWeight (n : ℕ) (u v : Key) : ℕ :=
  ((antidiagonal n).filter fun ab => c.key ab.1 = some u ∧ c.key ab.2 = some v).card

private theorem dpWays_card (l : List (DigitDP.Slot κ)) (n : ℕ) (k : κ) (i o : Fin 2) :
    ways l n k i o = ((values l false k ×ˢ values l true k).filter fun ab =>
      ab.1+ab.2+i.val = n%(period l) + period l * o.val).card := by
  rw [card_filter,sum_product]; rfl

/-- Full physical integer row versus the DP kernel, with both external carries zero.
The two keys can come from different stages, and no admissible fiber points are lost. -/
theorem fullWeight_eq_ways (left right : κ → Key) {d n} (k : κ)
    (hn : n < c.place d) (hl : (left k).i < d) (hr : (right k).i < d)
    (hlr : c.realized (left k)) (hrr : c.realized (right k)) :
    c.fullWeight n (left k) (right k) = ways (c.dpSpan left right 0 d) n k 0 0 := by
  rw [fullWeight,dpWays_card]
  congr 1
  ext ab
  obtain ⟨a,b⟩ := ab
  have hL := c.mem_values_iff_inFiber left right d a k false hl hlr
  have hR := c.mem_values_iff_inFiber left right d b k true hr hrr
  simp only [Bool.false_eq_true,↓reduceIte] at hL hR
  simp only [mem_filter,mem_product,Finset.HasAntidiagonal.mem_antidiagonal,c.period_dpSpan_zero, Fin.val_zero,
    Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hn,hL,hR,inFiber]
  tauto

end
end Erdos66.Roll.Chart
