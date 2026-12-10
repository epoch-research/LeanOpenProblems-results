import Submission.Round.RoundedGroup

/-!
# Counting rounded classes and their squares

Each member embeds into the square-to-one subtype. For the upper bound,
a successful test consists of a class and an input in its certified domain.
Sending the test to (input, rounded output) injects all such tests into
`S × S`, although different classes may have different successful domains.
-/

namespace Detour713.PermRound

open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} {S : Finset (Perms m)}

namespace RoundedGroup

variable (hm : 0 < m) (h : IsFamily S)

/-- A pair within one hundredth of a retained family member. -/
def memberPair (a : S) : WordPair S :=
  ((Matching.ofMem hm h a).exists_pair (h.card_pos hm) (by decide)).choose

theorem near_memberPair (a : S) : Near 1 a.val (word (memberPair hm h a)) :=
  ((Matching.ofMem hm h a).exists_pair (h.card_pos hm) (by decide)).choose_spec

def ofMember (a : S) : RoundedGroup hm h := ofPair hm h (memberPair hm h a)

theorem ofMember_injective : Function.Injective (ofMember hm h) := by
  intro a b he
  have hd := h.near_of_lt_half hm ((ofPair_eq_iff hm h).1 he)
  have hab := (near_memberPair hm h a).trans (hd.trans (near_memberPair hm h b).symm)
  exact Subtype.ext (h.eq_of_near hm a.property b.property hab (by decide))

theorem ofMember_square (a : S) : ofMember hm h a * ofMember hm h a = 1 := by
  let u := memberPair hm h a
  have ha : Near 1 a.val (word u) := near_memberPair hm h a
  have hi : Near 1 (a.val*a.val) 1 := by simpa only [Near, one_mul] using h.invol a.val a.property
  have hd := (near_pairMul hm h u u).trans ((ha.symm.mul ha.symm).trans hi)
  rw [← word_onePair hm h] at hd
  exact ofPair_eq_of_near hm h hd (by decide)

theorem card_lower : S.card ≤ Nat.card (RoundedGroup hm h) := by
  simpa only [Nat.card_eq_finsetCard] using
    Nat.card_le_card_of_injective (ofMember hm h) (ofMember_injective hm h)

theorem card_squares_lower : S.card ≤ Nat.card {x : RoundedGroup hm h // x*x = 1} := by
  let f (a : S) : {x : RoundedGroup hm h // x*x = 1} := ⟨ofMember hm h a, ofMember_square hm h a⟩
  have hf : Function.Injective f := fun _ _ he ↦ ofMember_injective hm h (congrArg Subtype.val he)
  simpa only [Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective f hf

/-- At a fixed input, different classes cannot certify the same output. -/
private theorem success_injective (M : (x : RoundedGroup hm h) → Matching S 2 (word x.repr)) :
    Function.Injective (fun z : (Σ x : RoundedGroup hm h, ↥(M x).domain) ↦
      (z.2.val, (M z.1).chart z.2.val)) := by
  rintro ⟨x,b,hb⟩ ⟨y,c,hc⟩ he
  change (b, (M x).chart b) = (c, (M y).chart c) at he
  obtain ⟨rfl, hout⟩ := Prod.mk.inj he
  have hx := (M x).tracks b hb
  rw [hout] at hx
  have hd := (Near.mul_right_iff _).1 (hx.trans ((M y).tracks b hc).symm)
  have hxy := ofPair_eq_of_near hm h hd (by decide)
  simp only [ofPair_repr] at hxy
  subst y
  rfl

theorem card_upper : 98 * Nat.card (RoundedGroup hm h) ≤ 100 * S.card := by
  let K := RoundedGroup hm h
  let M (x : K) := wordMatching hm h x.repr
  have hc := Fintype.card_le_of_injective _ (success_injective hm h M)
  simp only [Fintype.card_sigma, Fintype.card_coe, Fintype.card_prod] at hc
  have row (x : K) : 98 * S.card ≤ 100 * (M x).domain.card := by
    have := (M x).dense
    omega
  refine Nat.le_of_mul_le_mul_right (c := S.card) ?_ (h.card_pos hm)
  calc
    (98 * Nat.card K) * S.card = ∑ _ : K, 98 * S.card := by
      simp only [Nat.card_eq_fintype_card, sum_const, card_univ, Nat.nsmul_eq_mul]; ac_rfl
    _ ≤ ∑ x : K, 100 * (M x).domain.card := sum_le_sum fun x _ ↦ row x
    _ = 100 * ∑ x : K, (M x).domain.card := (mul_sum ..).symm
    _ ≤ (100 * S.card) * S.card := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hc

theorem three_quarters_lt : 3 * Nat.card (RoundedGroup hm h) <
    4 * Nat.card {x : RoundedGroup hm h // x*x = 1} := by
  have := h.card_pos hm
  have := card_squares_lower hm h
  have := card_upper hm h
  omega

end RoundedGroup

/-- Second half of permutation-family stability. No structural theorem about
finite groups with many square-to-one elements is used. -/
theorem IsFamily.exists_roundedGroup (h : IsFamily S) (hm : 0 < m) :
    ∃ (K : Type) (_ : Group K) (_ : Fintype K),
      S.card ≤ Nat.card K ∧ 98 * Nat.card K ≤ 100 * S.card ∧
        3 * Nat.card K < 4 * Nat.card {x : K // x*x = 1} :=
  ⟨RoundedGroup hm h, inferInstance, inferInstance, RoundedGroup.card_lower hm h,
    RoundedGroup.card_upper hm h, RoundedGroup.three_quarters_lt hm h⟩

end
end Detour713.PermRound
