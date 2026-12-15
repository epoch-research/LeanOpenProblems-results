import Submission.FoldedConvolution
import Submission.FoldedRangeLifts
import Submission.FoldedTailReduction

/-!
Actual folded fibers of the integer nonzero difference set.  No modular B₃
assumption is made.  The conditional summation and algebraic step is in
`TailReduction.lean`; the currently missing mathematical input remains the
uniform little-o bound on the one-sided tail.
-/

open Finset

namespace IndependentUpperFolded

open IndependentUpperMatching IndependentUpperDifference
  IndependentUpperConvolution IndependentUpperRange IndependentUpperTail

/-- Ordered integer-difference pairs whose sum reduces to a prescribed residue. -/
def foldedReps (A : Finset ℤ) (N : ℕ) (x : ZMod N) : Finset (ℤ × ℤ) :=
  ((differences A).product (differences A)).filter
    (fun p => ((p.1+p.2 : ℤ) : ZMod N) = x)

@[simp] theorem mem_foldedReps {A : Finset ℤ} {N : ℕ} {x : ZMod N} {a b : ℤ} :
    (a,b) ∈ foldedReps A N x ↔
      a ∈ differences A ∧ b ∈ differences A ∧ ((a+b : ℤ) : ZMod N) = x := by
  simp [foldedReps, and_assoc]

/-- Explicit integer lifts of a residue in the interval [-2N,2N). -/
def lifts (N : ℕ) (x : ZMod N) : Finset ℤ :=
  {(x.val : ℤ)-2*(N : ℤ), (x.val : ℤ)-(N : ℤ), (x.val : ℤ),
    (x.val : ℤ)+(N : ℤ)}

/-- Bounds on an integer difference from the interval hypothesis. -/
theorem difference_bounds {A : Finset ℤ} {N : ℕ}
    (hbox : ∀ a ∈ A, 1 ≤ a ∧ a ≤ (N : ℤ)) {x : ℤ} (hx : x ∈ differences A) :
    1-(N : ℤ) ≤ x ∧ x ≤ (N : ℤ)-1 := by
  rcases mem_differences.mp hx with ⟨a,ha,b,hb,_,rfl⟩
  have ha' := hbox a ha
  have hb' := hbox b hb
  omega

theorem folded_sum_bounds {A : Finset ℤ} {N : ℕ}
    (hbox : ∀ a ∈ A, 1 ≤ a ∧ a ≤ (N : ℤ)) {x : ZMod N} {p : ℤ × ℤ}
    (hp : p ∈ foldedReps A N x) :
    -2*(N : ℤ) < p.1+p.2 ∧ p.1+p.2 < 2*(N : ℤ) := by
  rcases p with ⟨a,b⟩
  rcases mem_foldedReps.mp hp with ⟨ha,hb,_⟩
  have ha' := difference_bounds hbox ha
  have hb' := difference_bounds hbox hb
  omega

/-- Partition a folded fiber into at most four integer convolution fibers. -/
theorem folded_subset_lifts {A : Finset ℤ} {N : ℕ} [NeZero N]
    (hbox : ∀ a ∈ A, 1 ≤ a ∧ a ≤ (N : ℤ)) (x : ZMod N) :
    foldedReps A N x ⊆ (lifts N x).biUnion (diffReps A) := by
  intro p hp
  rcases p with ⟨a,b⟩
  rcases mem_foldedReps.mp hp with ⟨ha,hb,hab⟩
  have hp' : (a,b) ∈ foldedReps A N x := mem_foldedReps.mpr ⟨ha,hb,hab⟩
  have hbound := folded_sum_bounds hbox hp'
  have hn : 0 < (N : ℤ) := by exact_mod_cast (NeZero.pos N)
  have hm := ZMod.val_intCast (a+b) (n := N)
  rw [hab] at hm
  have hcand := four_lift_candidates hn (le_of_lt hbound.1) hbound.2
  rw [←hm] at hcand
  apply Finset.mem_biUnion.mpr
  refine ⟨a+b, ?_, ?_⟩
  · simpa [lifts] using hcand
  · exact mem_diffReps.mpr ⟨ha,hb,rfl⟩

theorem lifts_nonzero {N : ℕ} [NeZero N] {x : ZMod N} (hx : x ≠ 0) :
    ∀ y ∈ lifts N x, y ≠ 0 := by
  have hval : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  have hval' : 0 < (x.val : ℤ) := by exact_mod_cast hval
  have hlt : (x.val : ℤ) < (N : ℤ) := by exact_mod_cast x.val_lt
  intro y hy
  simp only [lifts, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> omega

/-- Every nonzero folded fiber has at most 8k pairs. -/
theorem folded_nonzero_le {A : Finset ℤ} {N : ℕ} [NeZero N]
    (hA : IsB3 A) (hbox : ∀ a ∈ A, 1 ≤ a ∧ a ≤ (N : ℤ))
    {x : ZMod N} (hx : x ≠ 0) :
    (foldedReps A N x).card ≤ 8*A.card := by
  have hc : (lifts N x).card ≤ 4 := by
    dsimp [lifts]
    exact Finset.card_le_four
  have hs : ∑ y ∈ lifts N x, (diffReps A y).card ≤ (lifts N x).card*(2*A.card) := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul (lifts N x) (fun y => (diffReps A y).card) (2*A.card)
        (fun y hy => nonzero_card_le_twice hA (lifts_nonzero hx y hy)))
  calc
    (foldedReps A N x).card ≤ ((lifts N x).biUnion (diffReps A)).card :=
      Finset.card_le_card (folded_subset_lifts hbox x)
    _ ≤ ∑ y ∈ lifts N x, (diffReps A y).card := Finset.card_biUnion_le
    _ ≤ (lifts N x).card*(2*A.card) := hs
    _ ≤ 4*(2*A.card) := Nat.mul_le_mul_right _ hc
    _ = 8*A.card := by omega

/-- Zero has only the integer lifts -N, 0, N. -/
theorem folded_zero_subset {A : Finset ℤ} {N : ℕ} [NeZero N]
    (hbox : ∀ a ∈ A, 1 ≤ a ∧ a ≤ (N : ℤ)) :
    foldedReps A N 0 ⊆ ({-(N : ℤ),0,(N : ℤ)} : Finset ℤ).biUnion (diffReps A) := by
  intro p hp
  rcases p with ⟨a,b⟩
  rcases mem_foldedReps.mp hp with ⟨ha,hb,hab⟩
  have hp' : (a,b) ∈ foldedReps A N 0 := mem_foldedReps.mpr ⟨ha,hb,hab⟩
  have hbound := folded_sum_bounds hbox hp'
  have hn : 0 < (N : ℤ) := by exact_mod_cast (NeZero.pos N)
  have hm := ZMod.val_intCast (a+b) (n := N)
  rw [hab] at hm
  have hm' : (a+b) % (N : ℤ) = 0 := by simpa using hm.symm
  have hcand := zero_lift_candidates hn hbound.1 hbound.2 hm'
  exact Finset.mem_biUnion.mpr ⟨a+b,hcand,mem_diffReps.mpr ⟨ha,hb,rfl⟩⟩

/-- The folded zero fiber is bounded by d+4k. -/
theorem folded_zero_le {A : Finset ℤ} {N : ℕ} [NeZero N]
    (hA : IsB3 A) (hbox : ∀ a ∈ A, 1 ≤ a ∧ a ≤ (N : ℤ)) :
    (foldedReps A N 0).card ≤ A.card*(A.card-1)+4*A.card := by
  let S := diffReps A (-(N : ℤ))
  let T := diffReps A 0
  let U := diffReps A (N : ℤ)
  have hn : 0 < (N : ℤ) := by exact_mod_cast (NeZero.pos N)
  have hsub : foldedReps A N 0 ⊆ S ∪ (T ∪ U) := by
    simpa [S,T,U,Finset.union_assoc] using folded_zero_subset hbox
  have hs : S.card ≤ 2*A.card := nonzero_card_le_twice hA (by dsimp; omega)
  have ht : T.card = A.card*(A.card-1) := zero_card_of_b3 hA
  have hu : U.card ≤ 2*A.card := nonzero_card_le_twice hA (by dsimp; omega)
  calc
    (foldedReps A N 0).card ≤ (S ∪ (T ∪ U)).card := Finset.card_le_card hsub
    _ ≤ S.card+(T ∪ U).card := Finset.card_union_le S (T ∪ U)
    _ ≤ S.card+(T.card+U.card) := Nat.add_le_add_left (Finset.card_union_le T U) _
    _ ≤ A.card*(A.card-1)+4*A.card := by omega

/-- The folded four-difference multiplicity as a real-valued function. -/
def nu (A : Finset ℤ) (N : ℕ) (x : ZMod N) : ℝ := (foldedReps A N x).card

/-- The exceptional folded difference set, with zero included. -/
def exceptional (A : Finset ℤ) (N : ℕ) : Finset (ZMod N) :=
  insert 0 ((differences A).image (fun z : ℤ => (z : ZMod N)))

theorem exceptional_erase_card_le (A : Finset ℤ) (N : ℕ) :
    ((exceptional A N).erase 0).card ≤ (differences A).card := by
  have hsub : (exceptional A N).erase 0 ⊆
      (differences A).image (fun z : ℤ => (z : ZMod N)) := by
    intro x hx
    have hx' := Finset.mem_erase.mp hx
    have he : x = 0 ∨ x ∈ (differences A).image (fun z : ℤ => (z : ZMod N)) := by
      simpa [exceptional] using hx'.2
    rcases he with h | h
    · exact (hx'.1 h).elim
    · exact h
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Total folded four-difference mass equals d². -/
theorem nu_mass (A : Finset ℤ) (N : ℕ) [NeZero N] :
    (∑ x : ZMod N, nu A N x) = ((differences A).card : ℝ)^2 := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := (differences A).product (differences A)) (t := (Finset.univ : Finset (ZMod N)))
    (f := fun p : ℤ × ℤ => ((p.1+p.2 : ℤ) : ZMod N))
    (by intro p hp; simp)
  have hcard' : ((differences A).product (differences A)).card =
      ∑ x : ZMod N, (foldedReps A N x).card := by
    simpa [foldedReps] using hcard
  calc
    (∑ x : ZMod N, nu A N x) =
        ((∑ x : ZMod N, (foldedReps A N x).card : ℕ) : ℝ) := by simp [nu]
    _ = (((differences A).product (differences A)).card : ℝ) := by rw [hcard']
    _ = ((differences A).card : ℝ)^2 := by simp [Finset.card_product, pow_two]

/-- Actual integer B₃ sets satisfy the exact finite folded-tail inequality.
    This is conditional only in the sense that the tail is not yet bounded. -/
theorem folded_tail_cubic {A : Finset ℤ} {N : ℕ} [NeZero N]
    (hA : IsB3 A) (hbox : ∀ a ∈ A, 1 ≤ a ∧ a ≤ (N : ℤ)) (hne : A.Nonempty) :
    (A.card : ℝ)^3 ≤ (N : ℝ) +
      tail (nu A N) (exceptional A N) (A.card : ℝ)/(A.card : ℝ) +
      10*(A.card : ℝ)^2 - 8*(A.card : ℝ) + 3 := by
  have hkN : 1 ≤ A.card := Finset.card_pos.mpr hne
  have hk : 0 < (A.card : ℝ) := by exact_mod_cast hkN
  have hd : ((differences A).card : ℝ) = (A.card : ℝ)*((A.card : ℝ)-1) := by
    rw [differences_card hA, Nat.cast_mul, Nat.cast_sub hkN]
    norm_num
  have hcard : (((exceptional A N).erase 0).card : ℝ) ≤ ((differences A).card : ℝ) := by
    exact_mod_cast exceptional_erase_card_le A N
  have hzeroNat : (foldedReps A N 0).card ≤ (differences A).card + 4*A.card := by
    simpa [differences_card hA] using folded_zero_le hA hbox
  have hzero : nu A N 0 ≤ ((differences A).card : ℝ) + 4*(A.card : ℝ) := by
    dsimp [nu]
    exact_mod_cast hzeroNat
  have hcap : ∀ x ∈ exceptional A N, x ≠ 0 → nu A N x ≤ 8*(A.card : ℝ) := by
    intro x _ hx
    dsimp [nu]
    exact_mod_cast folded_nonzero_le hA hbox hx
  have hz : (0 : ZMod N) ∈ exceptional A N := by simp [exceptional]
  have h := finite_tail_cubic (nu A N) (exceptional A N) (A.card : ℝ)
    ((differences A).card : ℝ) hk hz hcard hzero hcap hd (nu_mass A N)
  simpa only [ZMod.card] using h

#print axioms folded_subset_lifts
#print axioms folded_nonzero_le
#print axioms folded_zero_le
#print axioms nu_mass
#print axioms folded_tail_cubic
end IndependentUpperFolded
