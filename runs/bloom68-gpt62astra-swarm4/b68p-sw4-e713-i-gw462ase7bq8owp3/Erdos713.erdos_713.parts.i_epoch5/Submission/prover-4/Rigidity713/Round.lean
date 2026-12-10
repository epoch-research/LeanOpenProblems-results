import Submission.Rigidity713.Defs
import Submission.Rigidity713.RoundWords
import Submission.Rigidity713.RoundGroup

/-! # Dyadic rounding from near-design data

The relative words are rounded to a finite group. There is a separated copy of `S` in
the group, and each class uses many source–target incidences, no two classes using the
same incidence. These two counts bound the group order. Finally the relative involution
assumption forces that order to be a power of two.
-/

open Fintype Finset
open scoped Classical

namespace Rigidity713

variable {V : Type*} [Fintype V] {g : V → Equiv.Perm V} {S : Finset V} {e : ℕ}

namespace Rounding

private def wordAtlas (h : RoundData g S e) (hs : 1000*e < card V) (y : S) :
    Atlas (Pair S) V e where
  eval := word g
  gap := word_gap h hs
  unit := (y,y)
  unit_spec := by simp [word]
  invRep i := ⟨(i.2, i.1), by simp [word]⟩
  mulRep := word_mul h hs

private theorem incidence_arith {m n d : ℕ} (hs : 1000*d < m)
    (h : n * (m - 2*d) ≤ m*m) : n ≤ m + 10*d := by
  let r := m - 2*d
  have hr : 0 < r := by dsimp [r]; omega
  have hm : m = r + 2*d := by dsimp [r]; omega
  have hl : 2*d ≤ r := by dsimp [r]; omega
  have hp : m*m ≤ (m + 10*d)*r := by
    rw [hm]
    nlinarith [Nat.mul_le_mul_right d hl]
  by_contra! hn
  exact (not_lt_of_ge hp) ((Nat.mul_lt_mul_of_pos_right hn hr).trans_le h)

private theorem count_le_of_inj {W : Type*} [Fintype W] {P : V → Prop} {Q : W → Prop}
    (f : {a // P a} → {w // Q w}) (hf : Function.Injective f) : countP P ≤ countP Q := by
  simpa only [countP, Fintype.card_subtype] using Fintype.card_le_of_injective f hf

end Rounding

open Rounding

/-- In the small-error regime the cardinality of the index set is within the indicated
absolute errors of a power of two. -/
theorem round_power (h : RoundData g S e) (hs : 1000 * e < card V) :
    ∃ k : ℕ, card V ≤ 2^k + e ∧ 2^k ≤ card V + 10*e := by
  obtain ⟨y, hy, hbad⟩ := h.invol
  let b : S := ⟨y,hy⟩
  let A := wordAtlas h hs b
  -- Distinct separated centers give distinct classes at this fixed denominator.
  let label : ↥S → A.H := fun x => A.cls (x,b)
  have hinj : Function.Injective label := by
    intro x z heq
    apply Subtype.ext
    by_contra hne
    have hlo := h.sep x x.property z z.property hne
    have hd := A.near_of_cls_eq (i := (x,b)) (j := (z,b)) heq
    change Near (4*e) (g x * (g y)⁻¹) (g z * (g y)⁻¹) at hd
    have hu : ham (g x) (g z) ≤ 4*e := hd.cancel_right
    omega
  have lower : card V ≤ card A.H + e := by
    have hj := Fintype.card_le_of_injective label hinj
    rw [Fintype.card_coe] at hj
    have hS := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ] at hS
    have hb := h.fewBad
    omega
  -- A usable source a and its exact image p(a) together determine the class of p.
  have inc := incidence_bound (I := A.H) (fun q a => A.perm q a)
    (fun q a => Near (2*e) (A.perm q * g a) (g (A.perm q a))) (2*e)
    (fun q => tracks_pair h (A.rep q)) (by
      intro i j a hi hj heq
      rw [heq] at hi
      exact A.eq_of_near ((hi.trans hj.symm).cancel_right.weaken (by omega)))
  have upper := incidence_arith hs inc
  -- Send the many approximately involutive words at denominator y to exact involutions.
  let P (x : V) := x ∈ S ∧ Near e ((g x * (g y)⁻¹)^2) 1
  let Invol (q : A.H) := q⁻¹ = q
  have hyOften : Often e (fun x => Near e ((g x * (g y)⁻¹)^2) 1) := by
    unfold Often countP
    convert hbad using 1
    apply congrArg Finset.card
    ext x
    simp [Near]
  have hP : Often (e+e) P := (mem_often h).and hyOften
  let f : {a // P a} → {q // Invol q} := fun a =>
    ⟨label ⟨a.val,a.property.1⟩, inv_eq_iff_mul_eq_one.mpr (by
      simpa only [pow_two] using A.square_cls (⟨a.val,a.property.1⟩, b) a.property.2)⟩
  have hf : Function.Injective f := by
    intro a c heq
    apply Subtype.ext
    exact congrArg (fun z : ↥S => (z : V)) (hinj (congrArg Subtype.val heq))
  have hI : Often (12*e) Invol := by
    have h₁ := hP.card_le
    have h₂ := count_le_of_inj f hf
    have h₃ := countP_partition Invol
    unfold Often
    omega
  obtain ⟨k,hk⟩ := power_of_many_involutions (G := A.H) (12*e) hI (by omega)
  exact ⟨k, hk ▸ lower, hk ▸ upper⟩

end Rigidity713
