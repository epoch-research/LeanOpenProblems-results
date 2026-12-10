import Submission.Round.RoundedAction

/-!
# The finite group of rounded two-letter words

Divide pairs representing `S S⁻¹` by the gap relation. Products of two
pairs track a four-letter word, hence can be rounded to another pair. The
product descends to the quotient, since changing representatives and
rounding twice costs at most 16/100. Associativity is checked against the
actual triple product of permutations, not by assuming that rounding is
associative on representatives.
-/

namespace Detour713.PermRound

open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} {S : Finset (Perms m)} (hm : 0 < m) (h : IsFamily S)

/-- Distance below one half is an equivalence on two-letter words. -/
def wordSetoid : Setoid (WordPair S) where
  r u v := 2 * pd (word u) (word v) < m
  iseqv := {
    refl := fun u ↦ by simpa only [pd_self, Nat.mul_zero] using hm
    symm := fun {u v} huv ↦ by simpa only [pd_comm (word v) (word u)] using huv
    trans := fun {_ _ _} huv hvw ↦
      ((h.near_of_lt_half hm huv).trans (h.near_of_lt_half hm hvw)).lt_half (by decide) hm }

/-- Small-universe group carrier. Duplicates among presentations `a b⁻¹`
are automatically identified by the quotient. -/
def RoundedGroup (hm : 0 < m) (h : IsFamily S) : Type := Quotient (wordSetoid hm h)

namespace RoundedGroup

instance : Fintype (RoundedGroup hm h) := Fintype.ofFinite (Quotient (wordSetoid hm h))

/-- The class of a word. -/
def ofPair (u : WordPair S) : RoundedGroup hm h := Quotient.mk (wordSetoid hm h) u

theorem ofPair_eq_iff {u v : WordPair S} :
    ofPair hm h u = ofPair hm h v ↔ 2 * pd (word u) (word v) < m := Quotient.eq

theorem ofPair_eq_of_near {i : ℕ} {u v : WordPair S} (huv : Near i (word u) (word v))
    (hi : i < 50) : ofPair hm h u = ofPair hm h v := (ofPair_eq_iff hm h).2 (huv.lt_half hi hm)

/-- A representative for use in counting; the group operations do not
depend on this choice. -/
def repr {hm : 0 < m} {h : IsFamily S} (x : RoundedGroup hm h) : WordPair S := Quotient.out x

@[simp] theorem ofPair_repr (x : RoundedGroup hm h) : ofPair hm h (repr x) = x := Quotient.out_eq x

include hm h in
/-- Test the actual four-letter product on one successful input. -/
theorem exists_prod_pair (u v : WordPair S) :
    ∃ w : WordPair S, Near 4 (word u * word v) (word w) :=
  ((wordMatching hm h u).comp (wordMatching hm h v)).exists_pair (h.card_pos hm) (by decide)

def pairMul (u v : WordPair S) : WordPair S := (exists_prod_pair hm h u v).choose

theorem near_pairMul (u v : WordPair S) :
    Near 4 (word (pairMul hm h u v)) (word u * word v) :=
  (exists_prod_pair hm h u v).choose_spec.symm

/-- A diagonal word represents the actual permutation `1`. -/
def onePair : WordPair S :=
  let a : S := ⟨_, (card_pos.mp (h.card_pos hm)).choose_spec⟩
  (a, a)

@[simp] theorem word_onePair : word (onePair hm h) = 1 := by simp [onePair, word]

@[simp] theorem word_swap (u : WordPair S) : word u.swap = (word u)⁻¹ := by simp [word]

private def classMul : RoundedGroup hm h → RoundedGroup hm h → RoundedGroup hm h :=
  Quotient.map₂ (sa := wordSetoid hm h) (sb := wordSetoid hm h) (sc := wordSetoid hm h)
    (pairMul hm h) fun u u' hu v v' hv ↦ by
      have hd := (h.near_of_lt_half hm hu).mul (h.near_of_lt_half hm hv)
      exact ((near_pairMul hm h u v).trans (hd.trans (near_pairMul hm h u' v').symm)).lt_half
        (by decide) hm

private def classInv : RoundedGroup hm h → RoundedGroup hm h :=
  Quotient.map (sa := wordSetoid hm h) (sb := wordSetoid hm h) Prod.swap fun u v huv ↦ by
    change 2 * pd (word u.swap) (word v.swap) < m
    simpa only [word_swap, pd_inv] using (show 2 * pd (word u) (word v) < m from huv)

private theorem assoc_pair (u v w : WordPair S) :
    ofPair hm h (pairMul hm h (pairMul hm h u v) w) =
    ofPair hm h (pairMul hm h u (pairMul hm h v w)) := by
  have hl := (near_pairMul hm h (pairMul hm h u v) w).trans ((near_pairMul hm h u v).mulRight (word w))
  have hr := (near_pairMul hm h u (pairMul hm h v w)).trans ((near_pairMul hm h v w).mulLeft (word u))
  rw [mul_assoc] at hl
  exact ofPair_eq_of_near hm h (hl.trans hr.symm) (by decide)

instance : Group (RoundedGroup hm h) where
  mul := classMul hm h
  mul_assoc x y z := Quotient.inductionOn₃ x y z (assoc_pair hm h)
  one := ofPair hm h (onePair hm h)
  one_mul x := Quotient.inductionOn x fun u ↦ by
    have hd := near_pairMul hm h (onePair hm h) u
    rw [word_onePair, one_mul] at hd
    exact ofPair_eq_of_near hm h hd (by decide)
  mul_one x := Quotient.inductionOn x fun u ↦ by
    have hd := near_pairMul hm h u (onePair hm h)
    rw [word_onePair, mul_one] at hd
    exact ofPair_eq_of_near hm h hd (by decide)
  inv := classInv hm h
  inv_mul_cancel x := Quotient.inductionOn x fun u ↦ by
    have hd := near_pairMul hm h u.swap u
    rw [word_swap, inv_mul_cancel, ← word_onePair hm h] at hd
    exact ofPair_eq_of_near hm h hd (by decide)

@[simp] theorem ofPair_mul (u v : WordPair S) :
    ofPair hm h u * ofPair hm h v = ofPair hm h (pairMul hm h u v) := rfl

@[simp] theorem ofPair_onePair : ofPair hm h (onePair hm h) = 1 := rfl

end RoundedGroup
end
end Detour713.PermRound
