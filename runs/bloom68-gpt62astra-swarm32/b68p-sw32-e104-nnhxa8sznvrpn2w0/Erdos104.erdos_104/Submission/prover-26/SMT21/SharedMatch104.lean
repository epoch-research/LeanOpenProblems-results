import Submission.SMT21.WeakSMT104
import Submission.JetVal104

/-!
# Shared matches to moving pins

A simple hit in the first coordinate of a square lens is a hit in the second
coordinate too, unless the second coordinate has a pole. Outside the fixed
collision set, a pole can cause this loss for at most one pin.
-/

open scoped WithZero BigOperators
open TauCeti Finset

namespace Erdos104.Wronskian

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (H : IsFunctionField K F)

/-- Simple contact with `a` and positive contact with `b`, away from `S`.
The valuation test includes the case `y = b`, unlike `0 < P.ord (y-b)`. -/
noncomputable def commonHits (x y a b : F) (S : Finset (Place K F)) : Finset (Place K F) := by
  classical exact (simpleHits H (x-a) S).filter fun P => P.valuation (y-b) < 1

@[simp] lemma mem_commonHits (x y a b : F) (S : Finset (Place K F)) (P : Place K F) :
    P ∈ commonHits H x y a b S ↔ P ∉ S ∧ P.ord (x-a) = 1 ∧ P.valuation (y-b) < 1 := by
  classical simp only [commonHits, mem_filter, mem_simpleHits, and_assoc]

lemma commonHits_subset_simpleHits (x y a b : F) (S : Finset (Place K F)) :
    commonHits H x y a b S ⊆ simpleHits H (x-a) S := by
  classical exact filter_subset ..

/-- Different first-coordinate pins have disjoint simple hits after excluding collisions. -/
lemma simpleHits_pairwise_disjoint {ι : Type*} [Fintype ι] (a : ι → F)
    (ha : Function.Injective a) (x : F) {S : Finset (Place K F)}
    (hcol : allOrderSupport H (fun ij : ι × ι => a ij.1 - a ij.2) ⊆ S) :
    Pairwise fun i j => Disjoint (simpleHits H (x-a i) S) (simpleHits H (x-a j) S) := by
  intro i j hij
  apply disjoint_left.mpr
  intro P hi hj
  obtain ⟨hP,hi'⟩ := (mem_simpleHits H _ _ _).mp hi
  have hj' := ((mem_simpleHits H _ _ _).mp hj).2
  have hc := min_contact_le_collision P (ha.ne hij) x
  have hz := ord_eq_zero_outside H (fun h => hP (hcol h)) (i,j)
  rw [hi', hj', min_self, hz] at hc
  contradiction

/-- Anchorwise disjointness of common hits needs injectivity only in the first coordinate. -/
lemma commonHits_pairwise_disjoint {ι : Type*} [Fintype ι] (a b : ι → F)
    (ha : Function.Injective a) (x y : F) {S : Finset (Place K F)}
    (hcol : allOrderSupport H (fun ij : ι × ι => a ij.1 - a ij.2) ⊆ S) :
    Pairwise fun i j => Disjoint (commonHits H x y (a i) (b i) S)
      (commonHits H x y (a j) (b j) S) := by
  intro i j hij
  exact Disjoint.mono (commonHits_subset_simpleHits H ..) (commonHits_subset_simpleHits H ..)
    (simpleHits_pairwise_disjoint H a ha x hcol hij)

include H in
private lemma card_le_degree_of_pos [IsAlgClosed K] {D : Divisor K F} (hD : 0 ≤ D)
    (s : Finset (Place K F)) (hpos : ∀ P ∈ s, 0 < D P) : (s.card : ℤ) ≤ Divisor.degree D := by
  classical
  have hle : onPlaces s (fun _ => 1) ≤ D := by
    intro P
    change onPlaces s _ P ≤ D P
    rw [onPlaces_apply]
    split_ifs with h
    · exact hpos P h
    · exact hD P
  simpa only [degree_onPlaces H, sum_const, nsmul_eq_mul, mul_one] using Divisor.degree_le_of_le hle

/-- Even with the junk convention for `ord 0`, every simple hit contributes to the zero divisor. -/
lemma card_simpleHits_le_height0 [IsAlgClosed K] (f : F) (S : Finset (Place K F)) :
    ((simpleHits H f S).card : ℤ) ≤ height0 H f := by
  rw [← zeros0_degree H f]
  refine card_le_degree_of_pos H (zeros0_nonneg H f) _ (fun P hP => ?_)
  rw [zeros0_apply, ((mem_simpleHits H _ _ _).mp hP).2]; decide

@[simp] lemma height0_neg (x : F) : height0 H (-x) = height0 H x := by
  suffices he : poles0 H (-x) = poles0 H x from congrArg Divisor.degree he
  ext P
  change poles0 H (-x) P = poles0 H x P
  simp only [poles0_apply, Place.ord_neg]

lemma height0_sub_le (x a : F) : height0 H (x-a) ≤ height0 H x + height0 H a := by
  simpa only [sub_eq_add_neg, height0_neg] using height0_add_le H x (-a)

lemma card_commonHits_le [IsAlgClosed K] (x y a b : F) (S : Finset (Place K F)) :
    ((commonHits H x y a b S).card : ℤ) ≤ height0 H x + height0 H a := by
  have h : ((commonHits H x y a b S).card : ℤ) ≤ (simpleHits H (x-a) S).card := by
    exact_mod_cast card_le_card (commonHits_subset_simpleHits H x y a b S)
  exact h.trans ((card_simpleHits_le_height0 H _ S).trans (height0_sub_le H x a))

/-- Fixed exceptional places: both coordinates of every pin are integral outside
this set, and the different first coordinates do not collide there. -/
noncomputable def pinExclusions {ι : Type*} [Fintype ι] (a b : ι → F)
    (S : Finset (Place K F)) : Finset (Place K F) := by
  classical exact S ∪ allOrderSupport H a ∪ allOrderSupport H b ∪
    allOrderSupport H (fun ij : ι × ι => a ij.1 - a ij.2)

lemma outside_pinExclusions {ι : Type*} [Fintype ι] {a b : ι → F} {S : Finset (Place K F)}
    {P : Place K F} (h : P ∉ pinExclusions H a b S) : P ∉ S ∧
    (∀ i, a i ∈ P.integers) ∧ (∀ i, b i ∈ P.integers) ∧ ∀ i j, P.ord (a i-a j) = 0 := by
  classical
  simp only [pinExclusions, mem_union, not_or] at h
  obtain ⟨⟨⟨hs,ha⟩,hb⟩,hc⟩ := h
  exact ⟨hs, fun i => P.mem_integers_iff_ord_nonneg.2 (ord_eq_zero_outside H ha i).ge,
    fun i => P.mem_integers_iff_ord_nonneg.2 (ord_eq_zero_outside H hb i).ge,
    fun i j => ord_eq_zero_outside H hc (i,j)⟩

/-- At a simple first-coordinate hit, the square-lens test rules out a unit in
the second difference. If both second coordinates are integral this forces a hit. -/
lemma valuation_lt_one_of_simple_lens [CharZero K] (P : Place K F) {x y a b : F}
    (hx : P.ord (x-a) = 1) (hy : y ∈ P.integers) (hb : b ∈ P.integers)
    (hsq : IsSquare ((x-a)*(y-b) * ((x-a)*(y-b)-4))) : P.valuation (y-b) < 1 := by
  have hx0 : x-a ≠ 0 := fun h => by simp [h] at hx
  have h4 : P.valuation (4 : F) = 1 := by
    simpa only [map_ofNat] using P.isTrivialOn.eq_one (4 : K) (by norm_num)
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp hsq
  exact lt_of_le_of_ne (P.mem_integers_iff.1 (P.integers.sub_mem hy hb))
    (JetVal.simple_lens P.valuation ((P.ord_eq_iff_valuation_eq_exp_neg hx0).mp hx)
      h4 ⟨t,ht.symm⟩ rfl)

/-- Summed over any subsample, simple hits outside the fixed exceptional set
exceed common hits by at most *one* copy of the pole height of `y`. -/
theorem sum_simpleHits_le_commonHits_add_height0 [CharZero K] [IsAlgClosed K]
    {ι : Type*} [Fintype ι] (a b : ι → F) (ha : Function.Injective a)
    (S : Finset (Place K F)) (T : Finset ι) (x y : F)
    (hsq : ∀ i ∈ T, IsSquare ((x-a i)*(y-b i) * ((x-a i)*(y-b i)-4))) :
    (∑ i ∈ T, ((simpleHits H (x-a i) (pinExclusions H a b S)).card : ℤ)) ≤
      (∑ i ∈ T, ((commonHits H x y (a i) (b i) S).card : ℤ)) + height0 H y := by
  classical
  let J := pinExclusions H a b S
  let U (i : ι) := simpleHits H (x-a i) J
  let V (i : ι) := commonHits H x y (a i) (b i) S
  let E (i : ι) := U i \ V i
  have hdj : Pairwise fun i j => Disjoint (U i) (U j) :=
    simpleHits_pairwise_disjoint H a ha x subset_union_right
  have hdisj : (T : Set ι).PairwiseDisjoint E := by
    intro i _ j _ hij
    exact Disjoint.mono sdiff_subset sdiff_subset (hdj hij)
  have hsub : T.biUnion E ⊆ (poles0 H y).support := by
    intro P hp
    obtain ⟨i,hi,hE⟩ := mem_biUnion.mp hp
    obtain ⟨hU,hV⟩ := mem_sdiff.mp hE
    obtain ⟨hJ,hx⟩ := (mem_simpleHits H _ _ _).mp hU
    obtain ⟨hS,_,hb,_⟩ := outside_pinExclusions H hJ
    by_contra hP
    have hzero := Finsupp.notMem_support_iff.mp hP
    rw [poles0_apply] at hzero
    have hy : y ∈ P.integers := P.mem_integers_iff_ord_nonneg.2 (by omega)
    exact hV ((mem_commonHits H ..).2 ⟨hS,hx,valuation_lt_one_of_simple_lens P hx hy (hb i) (hsq i hi)⟩)
  have hE : (∑ i ∈ T, (E i).card) ≤ (poles0 H y).support.card := by
    rw [← card_biUnion hdisj]; exact card_le_card hsub
  have hE' : (∑ i ∈ T, ((E i).card : ℤ)) ≤ ((poles0 H y).support.card : ℤ) := by exact_mod_cast hE
  have hdeg : ((poles0 H y).support.card : ℤ) ≤ height0 H y :=
    card_le_degree_of_pos H (poles0_nonneg H y) _ fun P hP =>
      lt_of_le_of_ne (poles0_nonneg H y P) (Finsupp.mem_support_iff.mp hP).symm
  have hlocal (i : ι) : ((U i).card : ℤ) ≤ (E i).card + (V i).card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := U i) (t := V i))
  have htotal := sum_le_sum (s := T) (fun i _ => hlocal i)
  rw [sum_add_distrib] at htotal
  exact htotal.trans ((add_le_add (hE'.trans hdeg) le_rfl).trans_eq (add_comm ..))

/-- An elementary deficit count. A pin below the cutoff loses at least a
quarter-height; the fixed upper-bound errors are absorbed by `hlarge`. -/
private lemma count_three_quarters {ι : Type*} (T : Finset ι) (c A : ι → ℤ)
    {h C : ℤ} (e : ℕ) (h0 : 0 ≤ h) (hlarge : 4*(C + ∑ i ∈ T, A i) < h)
    (hA : ∀ i ∈ T, 0 ≤ A i) (hcap : ∀ i ∈ T, c i ≤ h + A i)
    (hlower : ((T.card : ℤ) - e)*h ≤ (∑ i ∈ T, c i) + C) :
    ∃ I : Finset ι, T.card ≤ I.card + 4*e ∧ ∀ i ∈ I, 3*h ≤ 4*c i := by
  classical
  let I := T.filter fun i => 3*h ≤ 4*c i
  have hsub : I ⊆ T := filter_subset ..
  have localCap (i) (hi : i ∈ T) : 4*c i ≤ 3*h + (if i ∈ I then h else 0) + 4*A i := by
    by_cases hm : i ∈ I
    · rw [if_pos hm]; linarith only [hcap i hi]
    · rw [if_neg hm]
      have hn : ¬3*h ≤ 4*c i := fun he => hm (mem_filter.mpr ⟨hi,he⟩)
      linarith only [not_le.mp hn, hA i hi]
  have upper := sum_le_sum localCap
  simp only [sum_add_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.mpr hsub, sum_const,
    nsmul_eq_mul] at upper
  have hcount : (T.card : ℤ) ≤ (I.card : ℤ) + 4*(e : ℤ) := by
    by_contra! hlt
    have hh : ((I.card : ℤ) + 4*(e : ℤ) + 1)*h ≤ (T.card : ℤ)*h :=
      mul_le_mul_of_nonneg_right (by omega) h0
    linarith only [upper, hlower, hlarge, hh]
  exact ⟨I, by exact_mod_cast hcount, fun _ hi => (mem_filter.mp hi).2⟩

/-- The subsample has at least `(d+1)^2` pins; at most `4*(12*d+8)` pins of
its size are lost at the three-quarter cutoff. The height threshold is nonnegative
and depends only on fixed data, not on either test function. -/
theorem commonHits_subsample [CharZero K] [CharZero F] [IsAlgClosed K]
    {q : ℕ} (a b : Fin q → F) (ha : Function.Injective a) {d : ℕ} (hd : 0 < d)
    (hq : d + (d+1)*(d+1)^2 ≤ q) (S : Finset (Place K F)) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ x y : F, C < height0 H x → height0 H x = height0 H y →
      (∀ i, IsSquare ((x-a i)*(y-b i) * ((x-a i)*(y-b i)-4))) →
      ∃ I : Finset (Fin q), (d+1)^2 ≤ I.card + 4*(12*d+8) ∧
        ∀ i ∈ I, 3 * height0 H x ≤ 4 * ((commonHits H x y (a i) (b i) S).card : ℤ) := by
  classical
  obtain ⟨T,hT,hweak⟩ := strong_simple_subsample H a ha hd hq
  obtain ⟨C,hC⟩ := hweak (pinExclusions H a b S)
  let A := ∑ i ∈ T, height0 H (a i)
  refine ⟨max 0 (max C (4*(C+A))), le_max_left .., ?_⟩
  intro x y hx hxy hsq
  let c (i : Fin q) : ℤ := (commonHits H x y (a i) (b i) S).card
  have hs := hC x (by omega)
  have hp := sum_simpleHits_le_commonHits_add_height0 H a b ha S T x y (fun i _ => hsq i)
  rw [← hxy] at hp
  have hlower : ((T.card : ℤ) - ((12*d+8 : ℕ) : ℤ))*height0 H x ≤ (∑ i ∈ T, c i) + C := by
    dsimp only [c]; push_cast
    linarith only [hs, hp]
  obtain ⟨I,hcard,hgood⟩ := count_three_quarters T c (fun i => height0 H (a i)) (12*d+8)
    (height0_nonneg H x) (show 4*(C+A) < height0 H x by omega) (fun i _ => height0_nonneg H (a i))
    (fun i _ => card_commonHits_le H x y (a i) (b i) S) hlower
  exact ⟨I, hT.trans hcard, hgood⟩

/-- A pin-count threshold depending only on the desired number of good pins. -/
def sharedMatchThreshold (M : ℕ) : ℕ :=
  let d := M + 50
  d + (d+1)*(d+1)^2

/-- Explicit uniform threshold version, with a nonnegative height bound. -/
theorem many_commonHits_of_threshold [CharZero K] [CharZero F] [IsAlgClosed K]
    (M : ℕ) {q : ℕ} (hq : sharedMatchThreshold M ≤ q) (a b : Fin q → F)
    (ha : Function.Injective a) (S : Finset (Place K F)) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ x y : F, C < height0 H x → height0 H x = height0 H y →
      (∀ i, IsSquare ((x-a i)*(y-b i) * ((x-a i)*(y-b i)-4))) →
      ∃ I : Finset (Fin q), M ≤ I.card ∧
        ∀ i ∈ I, 3 * height0 H x ≤ 4 * ((commonHits H x y (a i) (b i) S).card : ℤ) := by
  let d := M+50
  have hd : 0 < d := by dsimp [d]; omega
  obtain ⟨C,hC,hgood⟩ := commonHits_subsample H a b ha hd hq S
  refine ⟨C,hC,fun x y hx hxy hsq => ?_⟩
  obtain ⟨I,hcard,hI⟩ := hgood x y hx hxy hsq
  have hsize : M + 4*(12*d+8) ≤ (d+1)^2 := by dsimp only [d]; nlinarith
  exact ⟨I,by omega,hI⟩

/-- For arbitrarily many prescribed good pins, sufficiently many pins suffice
uniformly over curves and pin data. Only `a` needs to be injective. -/
theorem many_commonHits [CharZero K] [CharZero F] [IsAlgClosed K] (M : ℕ) :
    ∃ q0 : ℕ, ∀ q ≥ q0, ∀ (a b : Fin q → F) (_ : Function.Injective a) (S : Finset (Place K F)),
      ∃ C : ℤ, ∀ x y : F, C < height0 H x → height0 H x = height0 H y →
        (∀ i, IsSquare ((x-a i)*(y-b i) * ((x-a i)*(y-b i)-4))) →
        ∃ I : Finset (Fin q), M ≤ I.card ∧
          ∀ i ∈ I, 3 * height0 H x ≤ 4 * ((commonHits H x y (a i) (b i) S).card : ℤ) := by
  refine ⟨sharedMatchThreshold M, fun q hq a b ha S => ?_⟩
  obtain ⟨C,_,hC⟩ := many_commonHits_of_threshold H M hq a b ha S
  exact ⟨C,hC⟩

end Erdos104.Wronskian
