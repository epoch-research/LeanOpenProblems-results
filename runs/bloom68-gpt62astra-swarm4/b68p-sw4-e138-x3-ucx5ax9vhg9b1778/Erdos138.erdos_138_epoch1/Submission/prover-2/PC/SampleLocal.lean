import Mathlib

/-!
# Counting locally rich residue tables

A sampled table has one independent uniform symbol in `Fin b` at each residue.  The rare
Boolean shade is the symbol with value zero.  Each Boolean shade contains a designated
symbol, so it suffices to count occurrences of each designated symbol on the *distinct*
keys of a quadratic test.  All moment and cardinality estimates here are finite.
-/

namespace PC
open Finset

/-- The local two-shade condition on every quadratic trace of length `L`. -/
def LocalCondition (q L s : ℕ) (V : ZMod q → Bool) : Prop :=
  ∀ a d c : ZMod q, a ≠ 0 → ∀ shade : Bool,
    s ≤ (univ.filter fun r : Fin L => V (a * (r.val : ZMod q)^2 + d*r.val + c) = shade).card

/-- A one-symbol lower tail on a set of distinct keys. The factor `1 + 1/(2*b)` per
key pays for `2^(2*t)` while halving the weight on a hit costs at most `2^t` on the
exceptional tables. The total weight over the whole space is at most its cardinality. -/
private theorem sampleLocal_symbol {X : Type*} [Fintype X] [DecidableEq X] {b t : ℕ}
    (v : Fin b) (A : Finset X) (hA : 4*b*t ≤ A.card) :
    2^t * (univ.filter fun u : X → Fin b => (A.filter fun x => u x = v).card ≤ t).card ≤
      Fintype.card (X → Fin b) := by
  classical
  let z : ℚ := 1 + 1 / (2 * (b : ℚ))
  have hb : (0 : ℚ) < b := by exact_mod_cast Nat.zero_lt_of_lt v.isLt
  have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  let w (x : X) (j : Fin b) : ℚ :=
    if x ∈ A then z * (if j = v then (2 : ℚ)⁻¹ else 1) else 1
  have hw (x : X) (j : Fin b) : 0 ≤ w x j := by
    dsimp only [w]; split
    · apply mul_nonneg (zero_le_one.trans hz); split <;> norm_num
    · norm_num
  have hsum (x : X) : ∑ j, w x j ≤ b := by
    by_cases h : x ∈ A
    · have he (j : Fin b) : (if j = v then (2 : ℚ)⁻¹ else 1) =
          1 - (if j = v then (2 : ℚ)⁻¹ else 0) := by split <;> norm_num
      calc ∑ j, w x j = z * (b - (2 : ℚ)⁻¹) := by
             simp [w, h, ← mul_sum, he, sum_sub_distrib]
           _ ≤ b := by dsimp [z]; field_simp; linarith
    · simp [w, h]
  have hmom : (∑ u : X → Fin b, ∏ x, w x (u x)) ≤ (Fintype.card (X → Fin b) : ℚ) := calc
    _ = ∏ x, ∑ j, w x j := (Fintype.prod_sum w).symm
    _ ≤ ∏ _x : X, (b : ℚ) := prod_le_prod (fun x _ => sum_nonneg fun j _ => hw x j)
      (fun x _ => hsum x)
    _ = _ := by simp
  have hbase : (2 : ℚ) ≤ z^(2*b) := calc
    2 = 1 + ((2*b : ℕ) : ℚ) * (1 / (2*(b:ℚ))) := by push_cast; field_simp; ring
    _ ≤ z^(2*b) := one_add_mul_le_pow (by linarith [show (0:ℚ) ≤ 1/(2*(b:ℚ)) by positivity]) _
  have hgrowth : (2 : ℚ)^(t+t) ≤ z^A.card := calc
    _ ≤ (z^(2*b))^(t+t) := pow_le_pow_left₀ (by norm_num) hbase _
    _ = z^((2*b)*(t+t)) := (pow_mul ..).symm
    _ ≤ z^A.card := pow_le_pow_right₀ hz (by nlinarith only [hA])
  let Bad := univ.filter fun u : X → Fin b => (A.filter fun x => u x = v).card ≤ t
  have hlower (u : X → Fin b) (hu : u ∈ Bad) : (2 : ℚ)^t ≤ ∏ x, w x (u x) := by
    have hc := (mem_filter.mp hu).2
    calc (2 : ℚ)^t ≤ z^A.card / 2^(A.filter fun x => u x = v).card := by
           rw [le_div_iff₀ (by positivity), ← pow_add]
           exact (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hc t)).trans hgrowth
         _ = ∏ x, w x (u x) := by
           dsimp only [w]; rw [Fintype.prod_ite_mem, prod_mul_distrib]
           simp only [← prod_filter, prod_const, inv_pow, div_eq_mul_inv]
  have htail : (2 : ℚ)^t * Bad.card ≤ (Fintype.card (X → Fin b) : ℚ) := calc
    _ = ∑ _u ∈ Bad, (2 : ℚ)^t := by simp [mul_comm]
    _ ≤ ∑ u ∈ Bad, ∏ x, w x (u x) := sum_le_sum hlower
    _ ≤ ∑ u : X → Fin b, ∏ x, w x (u x) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun u _ _ => prod_nonneg fun x _ => hw x (u x))
    _ ≤ _ := hmom
  exact_mod_cast htail

/-- A trace has at least `L/2` distinct keys when its fibers have size at most two.
Count only a designated symbol for the requested shade on those keys; the original trace
has at least that many hits even though some keys may appear twice. -/
private theorem sampleLocal_trace {X : Type*} [Fintype X] [DecidableEq X] {b L s : ℕ}
    (hb : 2 ≤ b) (f : Fin L → X)
    (hmul : ∀ y, (univ.filter fun r => f r = y).card ≤ 2)
    (hs : s ≤ L / (8*b)) (shade : Bool) :
    2^(L / (8*b)) * (univ.filter fun u : X → Fin b =>
      (univ.filter fun r => decide ((u (f r)).val = 0) = shade).card < s).card ≤
      Fintype.card (X → Fin b) := by
  classical
  let A := univ.image f
  let t := L / (8*b)
  let v : Fin b := if shade then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hv : decide (v.val = 0) = shade := by cases shade <;> rfl
  have hkeys : L ≤ 2*A.card := by
    simpa [A] using card_le_mul_card_image (f := f) univ 2 (fun y _ => hmul y)
  have hAt : 4*b*t ≤ A.card := by
    have ht : t * (8*b) ≤ L := Nat.div_mul_le_self ..
    nlinarith only [ht, hkeys]
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (sampleLocal_symbol v A hAt)
  intro u hu
  have hc : (A.filter fun x => u x = v).card ≤
      (univ.filter fun r => decide ((u (f r)).val = 0) = shade).card := calc
    _ = ((univ.filter fun r => u (f r) = v).image f).card := by rw [show A = univ.image f from rfl, filter_image]
    _ ≤ (univ.filter fun r => u (f r) = v).card := card_image_le
    _ ≤ _ := by
      apply card_le_card
      intro r hr
      exact mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hr).2]; exact hv⟩
  exact mem_filter.mpr ⟨mem_univ _, (hc.trans (mem_filter.mp hu).2.le).trans hs⟩

open scoped Classical in
/-- At least half of all the `b^q` equally likely symbol tables are locally rich. The
multiplicity hypothesis follows over a prime field when `L ≤ q`; the sampler needs no
other arithmetic property of `q`. Both the quota and the budget use natural division. -/
theorem sampleLocal_half {q L s b : ℕ} [NeZero q] (hb : 2 ≤ b)
    (hmul : ∀ (a d c y : ZMod q), a ≠ 0 →
      (univ.filter fun r : Fin L => a * (r.val : ZMod q)^2 + d*r.val + c = y).card ≤ 2)
    (hs : s ≤ L / (8*b)) (hbudget : 4*q^3 ≤ 2^(L / (8*b))) :
    b^q ≤ 2 * (univ.filter fun u : ZMod q → Fin b =>
      LocalCondition q L s (fun x => decide ((u x).val = 0))).card := by
  classical
  let T := ZMod q → Fin b
  let I := ZMod q × ZMod q × ZMod q × Bool
  let t := L / (8*b)
  let f (e : I) (r : Fin L) : ZMod q := e.1 * (r.val : ZMod q)^2 + e.2.1*r.val + e.2.2.1
  let G (u : T) := LocalCondition q L s (fun x => decide ((u x).val = 0))
  let Bad := univ.filter fun u : T => ¬ G u
  let bad (e : I) : Finset T := if e.1 = 0 then ∅ else univ.filter fun u : T =>
    (univ.filter fun r : Fin L => decide ((u (f e r)).val = 0) = e.2.2.2).card < s
  have hsingle (e : I) : 2^t * (bad e).card ≤ b^q := by
    by_cases h : e.1 = 0
    · simp [bad, h]
    · simpa [bad, h, t] using sampleLocal_trace hb (f e) (fun y => hmul _ _ _ y h) hs e.2.2.2
  have hcover : Bad ⊆ univ.biUnion bad := by
    intro u hu
    by_contra hn
    apply (mem_filter.mp hu).2
    intro a d c ha shade
    by_contra! hsmall
    apply hn
    refine mem_biUnion.mpr ⟨(a, d, c, shade), mem_univ _, ?_⟩
    simpa only [bad, if_neg ha, mem_filter, mem_univ, true_and, f] using hsmall
  have hall : 2^t * Bad.card ≤ Fintype.card I * b^q := calc
    _ ≤ 2^t * (univ.biUnion bad).card := Nat.mul_le_mul_left _ (card_le_card hcover)
    _ ≤ 2^t * ∑ e, (bad e).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ e, 2^t * (bad e).card := mul_sum ..
    _ ≤ ∑ _e : I, b^q := sum_le_sum fun e _ => hsingle e
    _ = _ := by simp
  have hI : Fintype.card I = 2*q^3 := by simp [I]; ring
  have hq : 0 < q := NeZero.pos q
  have hhalf : 2*Bad.card ≤ b^q := by
    refine Nat.le_of_mul_le_mul_right (c := 2*q^3) ?_ (by positivity)
    calc 2*Bad.card*(2*q^3) = (4*q^3)*Bad.card := by ring
         _ ≤ 2^t*Bad.card := Nat.mul_le_mul_right _ hbudget
         _ ≤ (2*q^3) * b^q := hall.trans_eq (by rw [hI])
         _ = _ := Nat.mul_comm ..
  have hpart : (univ.filter G).card + Bad.card = b^q := by
    simpa only [Bad, T, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      card_filter_add_card_filter_not (s := univ) G
  change b^q ≤ 2*(univ.filter G).card
  omega

end PC
