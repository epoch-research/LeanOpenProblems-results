import Submission.NonFano.NFGroupMatch

/-! Quotient the model permutations at half the Hamming diameter. All comparisons of
bracketings below are made back in the actual permutation group. -/
namespace NonFano.GroupRounding
open Finset

variable {N : ℕ} {T : NearSystem N}

def closeSetoid (hN : 0 < N) (T : NearSystem N) : Setoid (Model T) where
  r a b := Near 500 a.val b.val
  iseqv := ⟨fun a => Near.refl _ a.val, fun h => Near.symm h,
    fun h k => ((gap hN h).trans (gap hN k)).mono (by decide)⟩

def Rounded (hN : 0 < N) (T : NearSystem N) := Quotient (closeSetoid hN T)

def cls (hN : 0 < N) (a : Model T) : Rounded hN T := Quotient.mk _ a

lemma cls_eq (hN : 0 < N) (a b : Model T) :
    cls hN a = cls hN b ↔ Near 500 a.val b.val := Quotient.eq

noncomputable def roundRep (hN : 0 < N) (a b : Model T) : Model T :=
  (exists_round hN a b).choose

lemma round_spec (hN : 0 < N) (a b : Model T) :
    Near 4 (roundRep hN a b).val (a.val*b.val) := (exists_round hN a b).choose_spec

lemma round_congr (hN : 0 < N) {a a' b b' : Model T}
    (ha : Near 500 a.val a'.val) (hb : Near 500 b.val b'.val) :
    Near 500 (roundRep hN a b).val (roundRep hN a' b').val :=
  (((round_spec hN a b).trans ((gap hN ha).mul (gap hN hb))).trans
    (round_spec hN a' b').symm).mono (by decide)

def unitRep (T : NearSystem N) : Model T := ⟨1, (match_one T).mono (by decide)⟩
def invRep (a : Model T) : Model T := ⟨a.val⁻¹, a.property.inv⟩
def rowRep (x : Row T) : Model T := ⟨x.val, (match_row x).mono (by decide)⟩

instance (hN : 0 < N) (T : NearSystem N) : One (Rounded hN T) := ⟨cls hN (unitRep T)⟩

instance (hN : 0 < N) (T : NearSystem N) : Inv (Rounded hN T) :=
  ⟨Quotient.map invRep fun _ _ h => Near.inv h⟩

noncomputable instance (hN : 0 < N) (T : NearSystem N) : Mul (Rounded hN T) :=
  ⟨Quotient.map₂ (roundRep hN) (fun _ _ h _ _ k => round_congr hN h k)⟩

noncomputable instance (hN : 0 < N) (T : NearSystem N) : Group (Rounded hN T) := by
  apply Group.ofLeftAxioms
  · intro x y z
    refine Quotient.inductionOn₃ x y z fun a b c => ?_
    apply (cls_eq hN (roundRep hN (roundRep hN a b) c) (roundRep hN a (roundRep hN b c))).2
    have hl := (round_spec hN (roundRep hN a b) c).trans ((round_spec hN a b).right c.val)
    have hr := (round_spec hN a (roundRep hN b c)).trans ((round_spec hN b c).left a.val)
    rw [mul_assoc] at hl
    exact (hl.trans hr.symm).mono (by decide)
  · intro x
    refine Quotient.inductionOn x fun a => ?_
    apply (cls_eq hN (roundRep hN (unitRep T) a) a).2
    simpa [unitRep] using (round_spec hN (unitRep T) a).mono (show 4 ≤ 500 by decide)
  · intro x
    refine Quotient.inductionOn x fun a => ?_
    apply (cls_eq hN (roundRep hN (invRep a) a) (unitRep T)).2
    simpa [invRep, unitRep] using (round_spec hN (invRep a) a).mono (show 4 ≤ 500 by decide)

instance (hN : 0 < N) (T : NearSystem N) : Finite (Rounded hN T) := by
  unfold Rounded
  infer_instance

noncomputable instance (hN : 0 < N) (T : NearSystem N) : Fintype (Rounded hN T) :=
  Fintype.ofFinite _

/-- The original rows inject into the rounded group, and all square to one there. -/
def rowClass (hN : 0 < N) (x : Row T) : Rounded hN T := cls hN (rowRep x)

lemma rowClass_injective (hN : 0 < N) : Function.Injective (rowClass (T := T) hN) := by
  intro x y h
  have hh := (cls_eq hN (rowRep x) (rowRep y)).1 h
  exact sep_eq hN (hh.mono (by decide))

lemma rowClass_sq (hN : 0 < N) (x : Row T) : rowClass hN x * rowClass hN x = 1 := by
  apply (cls_eq hN (roundRep hN (rowRep x) (rowRep x)) (unitRep T)).2
  have hi : Near 1 (x.val*x.val) 1 := by simpa [Near] using T.inv x.property
  exact ((round_spec hN (rowRep x) (rowRep x)).trans hi).mono (by decide)

/-- Count matched `(input, output)` pairs for one representative per class. Distinct
classes cannot charge the same pair. -/
lemma card_upper (hN : 0 < N) (T : NearSystem N) :
    98 * Fintype.card (Rounded hN T) ≤ 100 * N := by
  classical
  let G := Rounded hN T
  let rep (q : G) : Model T := Quotient.out (s := closeSetoid hN T) q
  have hrep (q : G) : cls hN (rep q) = q := Quotient.out_eq q
  choose p S hS hp using fun q : G => (rep q).property
  have same {q q' : G} {x : Row T} (hx : x ∈ S q) (hx' : x ∈ S q')
      (he : p q x = p q' x) : q = q' := by
    have h1 := hp q x hx
    have h2 := hp q' x hx'
    rw [he] at h1
    exact (hrep q).symm.trans (((cls_eq hN _ _).2
      ((Near.cancel_right (h1.trans h2.symm)).mono (by decide))).trans (hrep q'))
  let pack : (Σ _ : G, Row T) → Row T × Row T := fun z => (z.2, p z.1 z.2)
  have hc : (univ.sigma S).card ≤ (univ : Finset (Row T × Row T)).card := by
    apply card_le_card_of_injOn pack (fun _ _ => mem_univ _)
    rintro ⟨q,x⟩ hx ⟨q',y⟩ hy he
    obtain rfl : x = y := congrArg Prod.fst he
    obtain rfl : q = q' := same (mem_sigma.mp hx).2 (mem_sigma.mp hy).2 (congrArg Prod.snd he)
    rfl
  simp only [card_sigma, card_univ, Fintype.card_prod, row_card] at hc
  have hdom (q : G) : 98*N ≤ 100*(S q).card := by have := hS q; omega
  have hsum := sum_le_sum (s := univ) (fun q _ => hdom q)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hsum
  have hfinal : (98 * Fintype.card G) * N ≤ (100 * N) * N := calc
    (98 * Fintype.card G) * N = Fintype.card G * (98*N) := by ac_rfl
    _ ≤ ∑ q, 100*(S q).card := hsum
    _ = 100*(∑ q, (S q).card) := (mul_sum ..).symm
    _ ≤ 100*(T.rows.card*T.rows.card) := Nat.mul_le_mul_left _ hc
    _ ≤ 100*(N*N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul T.low T.low)
    _ = _ := (Nat.mul_assoc ..).symm
  exact Nat.le_of_mul_le_mul_right hfinal hN

end NonFano.GroupRounding
