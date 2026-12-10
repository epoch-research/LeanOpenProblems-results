import Submission.E713.LatinMetric

/-! A group of near-translation classes. All products of representatives are
rounded in the ambient permutation group, before passing to a class. -/
namespace E713.LatinRound
noncomputable section

/-- Quantitative data for rounding a family of permutations. -/
structure RoundSet (X : Type*) [Fintype X] where
  carrier : Set (P X)
  unit_mem : 1 ∈ carrier
  gap : ∀ a ∈ carrier, ∀ b ∈ carrier, d a b ≤ 2/100 ∨ 9/10 ≤ d a b
  closed : ∀ a ∈ carrier, ∀ b ∈ carrier, ∃ c ∈ carrier, d c (a*b) ≤ 1/100
  square : ∀ a ∈ carrier, d (a*a) 1 ≤ 4/100

namespace RoundSet
variable {X : Type*} [Fintype X] [Nonempty X] (S : RoundSet X)

def nearSetoid : Setoid S.carrier where
  r a b := d a.val b.val < 1/2
  iseqv := {
    refl := fun a => by simp
    symm := fun {a b} h => by rwa [d_symm]
    trans := fun {a b c} hab hbc => by
      rcases S.gap a a.property b b.property with h | h <;>
        rcases S.gap b b.property c c.property with h' | h' <;>
          linarith [d_tri a.val b.val c.val] }

/-- The finite type of near-translation classes. -/
def K := Quotient S.nearSetoid
instance : Finite S.K := inferInstanceAs (Finite (Quotient S.nearSetoid))
instance : Fintype S.K := Fintype.ofFinite _

def cls (a : S.carrier) : S.K := Quotient.mk S.nearSetoid a

def rep (q : S.K) : P X := (Quotient.out (s := S.nearSetoid) q).val
lemma rep_mem (q : S.K) : S.rep q ∈ S.carrier := (Quotient.out (s := S.nearSetoid) q).property

lemma cls_eq {a b : S.carrier} : S.cls a = S.cls b ↔ d a.val b.val < 1/2 := Quotient.eq

lemma rep_cls (a : S.carrier) : d (S.rep (S.cls a)) a ≤ 2/100 := by
  have h := (S.cls_eq.mp (Quotient.out_eq (S.cls a)))
  change d (S.rep (S.cls a)) a < 1/2 at h
  exact (S.gap _ (S.rep_mem _) _ a.property).resolve_right (by linarith)

lemma eq_of_close {q r : S.K} (h : d (S.rep q) (S.rep r) < 1/2) : q = r := by
  rw [← Quotient.out_eq q, ← Quotient.out_eq r]
  exact S.cls_eq.mpr h

private def unit : S.K := S.cls ⟨1, S.unit_mem⟩
private def nearest (q r : S.K) : S.carrier :=
  ⟨(S.closed _ (S.rep_mem q) _ (S.rep_mem r)).choose,
   (S.closed _ (S.rep_mem q) _ (S.rep_mem r)).choose_spec.1⟩
private def times (q r : S.K) := S.cls (S.nearest q r)
private lemma rep_unit : d (S.rep S.unit) 1 ≤ 2/100 := S.rep_cls _
private lemma rep_times (q r : S.K) : d (S.rep (S.times q r)) (S.rep q * S.rep r) ≤ 3/100 := by
  have hn : d (S.nearest q r) (S.rep q * S.rep r) ≤ 1/100 :=
    (S.closed _ (S.rep_mem q) _ (S.rep_mem r)).choose_spec.2
  have hc : d (S.rep (S.times q r)) (S.nearest q r) ≤ 2/100 := S.rep_cls _
  linarith [d_tri (S.rep (S.times q r)) (S.nearest q r) (S.rep q * S.rep r)]

private lemma unit_times (q : S.K) : S.times S.unit q = q := by
  apply S.eq_of_close
  have h := d_tri (S.rep (S.times S.unit q)) (S.rep S.unit * S.rep q) (1 * S.rep q)
  rw [d_right, one_mul] at h
  linarith [S.rep_times S.unit q, S.rep_unit]

private lemma times_unit (q : S.K) : S.times q S.unit = q := by
  apply S.eq_of_close
  have h := d_tri (S.rep (S.times q S.unit)) (S.rep q * S.rep S.unit) (S.rep q * 1)
  rw [d_left, mul_one] at h
  linarith [S.rep_times q S.unit, S.rep_unit]

private lemma times_assoc (q r s : S.K) : S.times (S.times q r) s = S.times q (S.times r s) := by
  apply S.eq_of_close
  let a := S.rep (S.times (S.times q r) s)
  let b := S.rep (S.times q (S.times r s))
  let p := S.rep q * S.rep r * S.rep s
  have ha : d a p ≤ 6/100 := by
    have h := d_tri a (S.rep (S.times q r) * S.rep s) (S.rep q * S.rep r * S.rep s)
    rw [d_right] at h
    have h' : d a (S.rep (S.times q r) * S.rep s) ≤ 3/100 := S.rep_times ..
    change d a (S.rep q * S.rep r * S.rep s) ≤ _
    linarith [S.rep_times q r]
  have hb : d b p ≤ 6/100 := by
    have h := d_tri b (S.rep q * S.rep (S.times r s)) (S.rep q * (S.rep r * S.rep s))
    rw [d_left, ← mul_assoc] at h
    have h' : d b (S.rep q * S.rep (S.times r s)) ≤ 3/100 := S.rep_times ..
    change d b (S.rep q * S.rep r * S.rep s) ≤ _
    linarith [S.rep_times r s]
  rw [d_symm b p] at hb
  change d a b < _
  linarith [d_tri a p b]

private lemma times_self (q : S.K) : S.times q q = S.unit := by
  apply S.eq_of_close
  have h := S.rep_unit
  rw [d_symm] at h
  linarith [d_tri (S.rep (S.times q q)) (S.rep q * S.rep q) 1,
    d_tri (S.rep (S.times q q)) 1 (S.rep S.unit), S.rep_times q q, S.square _ (S.rep_mem q)]

instance : Group S.K where
  mul := S.times
  one := S.unit
  inv := id
  mul_assoc := S.times_assoc
  one_mul := S.unit_times
  mul_one := S.times_unit
  inv_mul_cancel := S.times_self

lemma card_power : ∃ k : ℕ, Fintype.card S.K = 2 ^ k := by
  have h : IsPGroup 2 S.K := isPGroup_iff_pow_pow_eq_one.mpr fun q =>
    ⟨1, by rw [pow_one, pow_two]; exact S.times_self q⟩
  simpa only [Nat.card_eq_fintype_card] using h.exists_card_eq

end RoundSet
end
end E713.LatinRound
