import Mathlib

/-!
# An asymmetric Ramsey-algebra criterion for Erdős 172

This file proves an infinite same-sequence finite-sums/finite-products theorem
for colorings with a finite semigroup-type cover of all but one color.  The
sets in the cover need not be multiplicative semigroups: multiplication by
any fixed positive member need only preserve the set eventually.  The result
therefore includes a restricted two-color, all-finite-sizes case of the exact
specification.  It does not prove the unrestricted Erdős 172 conjecture.

No specification theorem is imported or assumed.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace TwoColor172New

open Filter Hindman
open scoped BigOperators
attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-- A free additive idempotent on the naturals. -/
def FreeAddIdem (p : Ultrafilter ℕ) : Prop :=
  p + p = p ∧ (p : Filter ℕ) ≤ atTop

private theorem fs_positive {a : Stream' ℕ} {n : ℕ} (hn : n ∈ Hindman.FS a) :
    (∀ i, 0 < a.get i) → 0 < n := by
  induction hn with
  | head' a =>
      intro ha
      exact ha 0
  | tail' a n hn ih =>
      intro ha
      apply ih
      intro i
      simpa using ha (i+1)
  | cons' a n hn ih =>
      intro ha
      have h0 := ha 0
      have h1 := ih (fun i => by simpa using ha (i+1))
      omega

/-- Any additive idempotent with positive support is free. -/
theorem add_idem_free_of_pos (p : Ultrafilter ℕ) (hp : p + p = p)
    (hpos : {n : ℕ | 0 < n} ∈ p) : (p : Filter ℕ) ≤ atTop := by
  rcases p.le_cofinite_or_eq_pure with h | ⟨n, hn⟩
  · exact h.trans_eq Nat.cofinite_eq_atTop
  · subst p
    have hsingle : ({n} : Set ℕ) ∈ (pure n : Ultrafilter ℕ) := by simp
    have hsum : ({n} : Set ℕ) ∈ (pure n : Ultrafilter ℕ) + pure n := by
      rw [hp]
      exact hsingle
    have hadd := (Ultrafilter.eventually_add (pure n) (pure n)
      (fun x : ℕ => x ∈ ({n} : Set ℕ))).1 hsum
    simp only [Ultrafilter.coe_pure, eventually_pure, Set.mem_singleton_iff] at hadd
    have hpos' : 0 < n := by simpa using hpos
    omega

/-- Existence comes from Hindman's additive idempotent theorem, not from the
Erdős 172 specification. -/
theorem free_add_idem_exists : ∃ p : Ultrafilter ℕ, FreeAddIdem p := by
  obtain ⟨p, hp, hFS⟩ := Hindman.exists_idempotent_ultrafilter_le_FS
    (Stream'.const (1 : ℕ))
  have hpos : {n : ℕ | 0 < n} ∈ p := by
    filter_upwards [hFS] with x hx
    exact fs_positive hx (by intro i; simp)
  exact ⟨p, hp, add_idem_free_of_pos p hp hpos⟩

/-- Positive integer dilation is an additive homomorphism and hence sends a
free additive idempotent to a free additive idempotent. -/
theorem dilation_free_add_idem (n : ℕ) (hn : 0 < n) (p : Ultrafilter ℕ)
    (hp : FreeAddIdem p) : FreeAddIdem (p.map (fun x => n*x)) := by
  constructor
  · have hmap : (p.map (fun x => n*x)) + (p.map (fun x => n*x)) =
        (p+p).map (fun x => n*x) := by
      apply Ultrafilter.ext
      intro D
      change (∀ᶠ z in ((p.map (fun x => n*x)) + (p.map (fun x => n*x)) :
          Ultrafilter ℕ), z ∈ D) ↔
        (∀ᶠ z in ((p+p).map (fun x => n*x) : Ultrafilter ℕ), z ∈ D)
      simp only [Ultrafilter.eventually_add, Ultrafilter.coe_map, eventually_map, Nat.mul_add]
    simpa only [hp.1] using hmap
  · rw [Ultrafilter.coe_map]
    exact Filter.tendsto_atTop_mono (fun x => Nat.le_mul_of_pos_left x hn) hp.2

/-- For an idempotent, every large set contains a large set of additive
star points. -/
private theorem add_star_mem (p : Ultrafilter ℕ) (hp : p+p = p)
    (E : Set ℕ) (hE : E ∈ p) :
    {x : ℕ | x ∈ E ∧ {y : ℕ | x+y ∈ E} ∈ p} ∈ p := by
  have hsum : E ∈ p+p := by rw [hp]; exact hE
  have hsec : ∀ᶠ x in (p : Filter ℕ), ∀ᶠ y in (p : Filter ℕ), x+y ∈ E :=
    (Ultrafilter.eventually_add p p (fun z => z ∈ E)).1 hsum
  filter_upwards [hE, hsec] with x hx hs
  exact ⟨hx, hs⟩

/-- The finite-state invariant for the joint construction.  The additive
section is tracked as well as membership, so that new finite sums can be
adjoined while keeping the reservoir large. -/
private def Good (p : Ultrafilter ℕ) (D : Set ℕ) (A : Finset ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ A → T.Nonempty →
    (∑ x ∈ T, x) ∈ D ∧ {y : ℕ | (∑ x ∈ T, x) + y ∈ D} ∈ p ∧
      (∏ x ∈ T, x) ∈ D

/-- One can adjoin a new, arbitrarily large generator to a finite good set.
Only finitely many sections are intersected. -/
private theorem good_extend (p : Ultrafilter ℕ) (hp : FreeAddIdem p)
    (D : Set ℕ) (hD : D ∈ p)
    (hdiv : ∀ x ∈ D, {y : ℕ | x*y ∈ D} ∈ p)
    (A : Finset ℕ) (hA : Good p D A) (B : ℕ) :
    ∃ x : ℕ, max B (A.sup id) < x ∧ Good p D (insert x A) := by
  classical
  let Q := A.powerset.filter Finset.Nonempty
  have hQ (T : Finset ℕ) (hT : T ∈ Q) : T ⊆ A ∧ T.Nonempty := by
    simpa [Q] using hT
  have hsum : ∀ᶠ x in (p : Filter ℕ), ∀ T ∈ Q,
      (∑ z ∈ T, z) + x ∈ D ∧
        {y : ℕ | ((∑ z ∈ T, z) + x) + y ∈ D} ∈ p := by
    apply (eventually_all_finset Q).2
    intro T hT
    obtain ⟨hsub, hne⟩ := hQ T hT
    have hsec := (hA T hsub hne).2.1
    let E : Set ℕ := {x | (∑ z ∈ T, z) + x ∈ D}
    have hstar := add_star_mem p hp.1 E hsec
    filter_upwards [hstar] with x hx
    refine ⟨hx.1, ?_⟩
    simpa only [E, Set.mem_ofPred_eq, Nat.add_assoc] using hx.2
  have hprod : ∀ᶠ x in (p : Filter ℕ), ∀ T ∈ Q,
      (∏ z ∈ T, z) * x ∈ D := by
    apply (eventually_all_finset Q).2
    intro T hT
    obtain ⟨hsub, hne⟩ := hQ T hT
    exact hdiv _ (hA T hsub hne).2.2
  have hstar : ∀ᶠ x in (p : Filter ℕ),
      x ∈ D ∧ {y : ℕ | x+y ∈ D} ∈ p := add_star_mem p hp.1 D hD
  have hlarge : ∀ᶠ x in (p : Filter ℕ), max B (A.sup id) < x :=
    (eventually_gt_atTop _).filter_mono hp.2
  obtain ⟨x, hxstar, hxsum, hxprod, hxlarge⟩ :=
    (hstar.and (hsum.and (hprod.and hlarge))).exists
  have hxA : x ∉ A := by
    intro hx
    have hle : x ≤ A.sup id := Finset.le_sup (f := id) hx
    omega
  refine ⟨x, hxlarge, ?_⟩
  intro T hT hTne
  by_cases hxT : x ∈ T
  · let U := T.erase x
    have hUsub : U ⊆ A := by
      intro z hz
      have hzt : z ∈ T := (Finset.mem_erase.mp hz).2
      have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
      have hz' := hT hzt
      rcases Finset.mem_insert.mp hz' with hz' | hz'
      · exact (hzx hz').elim
      · exact hz'
    have hTform : T = insert x U := (Finset.insert_erase hxT).symm
    by_cases hUne : U.Nonempty
    · have hUQ : U ∈ Q := by simp [Q, hUsub, hUne]
      obtain ⟨hs, hss⟩ := hxsum U hUQ
      have hm := hxprod U hUQ
      rw [hTform, Finset.sum_insert (Finset.notMem_erase x T),
        Finset.prod_insert (Finset.notMem_erase x T)]
      exact ⟨by simpa [Nat.add_comm] using hs,
        by simpa [Nat.add_comm] using hss,
        by simpa [Nat.mul_comm] using hm⟩
    · have hUempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
      have hTs : T = {x} := by simpa [hUempty] using hTform
      simpa [hTs] using And.intro hxstar.1 (And.intro hxstar.2 hxstar.1)
  · have hTsub : T ⊆ A := by
      intro z hz
      have hz' := hT hz
      rcases Finset.mem_insert.mp hz' with h | h
      · subst z
        exact (hxT hz).elim
      · exact h
    exact hA T hTsub hTne

private structure State (p : Ultrafilter ℕ) (D : Set ℕ) where
  elems : Finset ℕ
  good : Good p D elems

section SequenceConstruction
variable (p : Ultrafilter ℕ) (hp : FreeAddIdem p)
variable (D : Set ℕ) (hD : D ∈ p)
variable (hdiv : ∀ x ∈ D, {y : ℕ | x*y ∈ D} ∈ p)
variable (B : ℕ)

private noncomputable def selectNext (s : State p D) : ℕ :=
  (good_extend p hp D hD hdiv s.elems s.good B).choose

private theorem selectNext_spec (s : State p D) :
    max B (s.elems.sup id) < selectNext p hp D hD hdiv B s ∧
      Good p D (insert (selectNext p hp D hD hdiv B s) s.elems) :=
  (good_extend p hp D hD hdiv s.elems s.good B).choose_spec

private noncomputable def step (s : State p D) : State p D where
  elems := insert (selectNext p hp D hD hdiv B s) s.elems
  good := (selectNext_spec p hp D hD hdiv B s).2

private noncomputable def initial (p : Ultrafilter ℕ) (D : Set ℕ) : State p D where
  elems := ∅
  good := by
    intro T hT hne
    have : T = ∅ := Finset.subset_empty.mp hT
    exact (hne.ne_empty this).elim

private noncomputable def states : ℕ → State p D
  | 0 => initial p D
  | n+1 => step p hp D hD hdiv B (states n)

private noncomputable def chosen (n : ℕ) : ℕ :=
  selectNext p hp D hD hdiv B (states p hp D hD hdiv B n)

private theorem states_mono : Monotone (fun n => (states p hp D hD hdiv B n).elems) := by
  apply monotone_nat_of_le_succ
  intro n
  change (states p hp D hD hdiv B n).elems ⊆
    insert (chosen p hp D hD hdiv B n) (states p hp D hD hdiv B n).elems
  exact Finset.subset_insert _ _

private theorem chosen_mem_state {i j : ℕ} (hij : i < j) :
    chosen p hp D hD hdiv B i ∈ (states p hp D hD hdiv B j).elems := by
  have hnext : chosen p hp D hD hdiv B i ∈
      (states p hp D hD hdiv B (i+1)).elems := by
    change chosen p hp D hD hdiv B i ∈
      insert (chosen p hp D hD hdiv B i) (states p hp D hD hdiv B i).elems
    exact Finset.mem_insert_self _ _
  exact (states_mono p hp D hD hdiv B (by omega : i+1 ≤ j)) hnext

private theorem chosen_strictMono : StrictMono (chosen p hp D hD hdiv B) := by
  intro i j hij
  have hi := chosen_mem_state p hp D hD hdiv B hij
  have hle : chosen p hp D hD hdiv B i ≤
      (states p hp D hD hdiv B j).elems.sup id := Finset.le_sup (f := id) hi
  have hgt := (selectNext_spec p hp D hD hdiv B
    (states p hp D hD hdiv B j)).1
  change max B ((states p hp D hD hdiv B j).elems.sup id) <
    chosen p hp D hD hdiv B j at hgt
  omega

include hp hD hdiv

/-- A free additive idempotent, together with multiplicative sections for
all members of `D`, produces an infinite strictly increasing *same-generator*
FS/FP set in `D`.  The threshold is arbitrary. -/
theorem idempotent_joint_sequence :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i) ∧
      ∀ F : Finset ℕ, F.Nonempty →
        (∑ i ∈ F, a i) ∈ D ∧ (∏ i ∈ F, a i) ∈ D := by
  classical
  let a := chosen p hp D hD hdiv B
  have ha : StrictMono a := chosen_strictMono p hp D hD hdiv B
  refine ⟨a, ha, ?_, ?_⟩
  · intro i
    have h := (selectNext_spec p hp D hD hdiv B
      (states p hp D hD hdiv B i)).1
    change max B ((states p hp D hD hdiv B i).elems.sup id) < a i at h
    omega
  · intro F hF
    let T := F.image a
    let N := F.sup id + 1
    have hTne : T.Nonempty := Finset.image_nonempty.mpr hF
    have hsub : T ⊆ (states p hp D hD hdiv B N).elems := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hle : i ≤ F.sup id := Finset.le_sup (f := id) hi
      exact chosen_mem_state p hp D hD hdiv B (by dsimp [N]; omega)
    have hg := (states p hp D hD hdiv B N).good T hsub hTne
    have hs : (∑ x ∈ T, x) = ∑ i ∈ F, a i :=
      Finset.sum_image ha.injective.injOn
    have hm : (∏ x ∈ T, x) = ∏ i ∈ F, a i :=
      Finset.prod_image ha.injective.injOn
    exact ⟨hs ▸ hg.1, hm ▸ hg.2.2⟩

end SequenceConstruction

/-- Every additive idempotent contains each positive divisibility ideal. -/
theorem add_idem_dvd (p : Ultrafilter ℕ) (hp : p+p = p)
    (M : ℕ) (hM : 0 < M) : {n : ℕ | M ∣ n} ∈ p := by
  classical
  let : NeZero M := ⟨by omega⟩
  let f : ℕ → ZMod M := fun n => n
  obtain ⟨z, hz⟩ := Ultrafilter.eq_pure_of_finite (p.map f)
  have hsingle : ({z} : Set (ZMod M)) ∈ p.map f := by rw [hz]; simp
  have hcell : {n : ℕ | f n = z} ∈ p := Ultrafilter.mem_map.mp hsingle
  have hsum : {n : ℕ | f n = z} ∈ p+p := by rw [hp]; exact hcell
  have hsec : ∀ᶠ x in (p : Filter ℕ), ∀ᶠ y in (p : Filter ℕ),
      f (x+y) = z := (Ultrafilter.eventually_add p p (fun n => f n = z)).1 hsum
  have hcell' : ∀ᶠ n in (p : Filter ℕ), f n = z := hcell
  obtain ⟨x, hx, hxsec⟩ := (hcell'.and hsec).exists
  obtain ⟨y, hy, hxy⟩ := (hcell'.and hxsec).exists
  have hzadd : z+z = z := by
    calc
      z+z = f x + f y := by rw [hx, hy]
      _ = f (x+y) := by simp [f]
      _ = z := hxy
  have hz0 : z = 0 := by
    apply add_left_cancel (a := z)
    simpa using hzadd
  filter_upwards [hcell] with n hn
  apply (ZMod.natCast_eq_zero_iff n M).mp
  change f n = 0
  exact hn.trans hz0

/-- The defective right factors for each fixed positive member are finite.
The threshold may depend on the first factor. -/
def AlmostMulClosed (C : Set ℕ) : Prop :=
  ∀ x ∈ C, 0 < x → ∃ N : ℕ, ∀ y ∈ C, N < y → x*y ∈ C

/-- An actual multiplicative subsemigroup satisfies the weaker condition. -/
theorem almostMulClosed_of_mulClosed {C : Set ℕ}
    (h : ∀ x ∈ C, ∀ y ∈ C, x*y ∈ C) : AlmostMulClosed C := by
  intro x hx _
  exact ⟨0, fun y hy _ => h x hx y hy⟩

/-- Every nontrivial integer divides only finitely many elements of the
exceptional set.  We state this as a bound rather than using a finite-set
representation. -/
def DivisorSparse (E : Set ℕ) : Prop :=
  ∀ x : ℕ, 1 < x → ∃ N : ℕ, ∀ e ∈ E, x ∣ e → e ≤ N

/-- Divisor sparsity passes to subsets. -/
theorem divisorSparse_mono {E F : Set ℕ} (hEF : E ⊆ F)
    (hF : DivisorSparse F) : DivisorSparse E := by
  intro x hx
  obtain ⟨N, hN⟩ := hF x hx
  exact ⟨N, fun e he hd => hN e (hEF he) hd⟩

/-- Removing a divisor-sparse set from a multiplicatively closed set leaves
an almost multiplicatively closed set.  The case `x = 1` requires no bound
on exceptional multiples, since `1*y = y`. -/
theorem almostMulClosed_diff_of_divisorSparse {H E : Set ℕ}
    (hH : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H) (hE : DivisorSparse E) :
    AlmostMulClosed (H \ E) := by
  intro x hx hxpos
  by_cases h1 : x = 1
  · subst x
    exact ⟨0, fun y hy _ => by simpa using hy⟩
  · have hxgt : 1 < x := by omega
    obtain ⟨N, hN⟩ := hE x hxgt
    refine ⟨N, ?_⟩
    intro y hy hyN
    refine ⟨hH x hx.1 y hy.1, ?_⟩
    intro hxy
    have hbound : x*y ≤ N := hN (x*y) hxy (dvd_mul_right x y)
    have hybound : y ≤ x*y := Nat.le_mul_of_pos_left y hxpos
    omega

/-- One selected power of each prime.  Exponents may vary arbitrarily with
the prime, and may even be zero. -/
def PrimePowerExceptions (exponent : ℕ → ℕ) : Set ℕ :=
  {n | ∃ p : ℕ, p.Prime ∧ n = p ^ exponent p}

/-- Every nontrivial integer divides at most one of the selected prime-power
exceptions (as a value), so the exceptional set is divisor-sparse. -/
theorem primePowerExceptions_divisorSparse (exponent : ℕ → ℕ) :
    DivisorSparse (PrimePowerExceptions exponent) := by
  intro x hx
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
  refine ⟨p ^ exponent p, ?_⟩
  intro e he hxe
  obtain ⟨q, hq, heq⟩ := he
  have hpqe : p ∣ q ^ exponent q := by rw [← heq]; exact dvd_trans hpx hxe
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hpqe)
  subst q
  exact le_of_eq heq

/-- In particular, arbitrary subfamilies of these exceptions may be excised
from any multiplicatively closed set. -/
theorem almostMulClosed_diff_primePowers {H E : Set ℕ} (exponent : ℕ → ℕ)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H)
    (hE : E ⊆ PrimePowerExceptions exponent) : AlmostMulClosed (H \ E) :=
  almostMulClosed_diff_of_divisorSparse hH
    (divisorSparse_mono hE (primePowerExceptions_divisorSparse exponent))

/-- Dichotomy for a finite family of asymptotically multiplicative sets.
Either a member of the family contains the whole infinite joint FS/FP set,
or the whole joint set avoids every member.  All generators, sums, and
products can also be made multiples of an arbitrary positive modulus. -/
theorem finite_almost_closed_dichotomy {ι : Type*} [Finite ι]
    (C : ι → Set ℕ) (hC : ∀ i, AlmostMulClosed (C i))
    (M B : ℕ) (hM : 0 < M) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      ((∃ j, ∀ F : Finset ℕ, F.Nonempty →
          (∑ i ∈ F, a i) ∈ C j ∧ (∏ i ∈ F, a i) ∈ C j) ∨
        (∀ F : Finset ℕ, F.Nonempty →
          (∀ j, (∑ i ∈ F, a i) ∉ C j) ∧
          (∀ j, (∏ i ∈ F, a i) ∉ C j))) := by
  classical
  by_cases hcase : ∃ (j : ι) (p : Ultrafilter ℕ), FreeAddIdem p ∧ C j ∈ p
  · obtain ⟨j, p, hp, hmem⟩ := hcase
    let D : Set ℕ := {n | n ∈ C j ∧ 0 < n ∧ M ∣ n}
    have hpos : ∀ᶠ n in (p : Filter ℕ), 0 < n :=
      (eventually_gt_atTop 0).filter_mono hp.2
    have hMmem : {n : ℕ | M ∣ n} ∈ p := add_idem_dvd p hp.1 M hM
    have hD : D ∈ p := by
      filter_upwards [hmem, hpos, hMmem] with n hn hnp hnM
      exact ⟨hn, hnp, hnM⟩
    have hdiv : ∀ x ∈ D, {y : ℕ | x*y ∈ D} ∈ p := by
      intro x hx
      obtain ⟨N, hN⟩ := hC j x hx.1 hx.2.1
      have hlarge : ∀ᶠ y in (p : Filter ℕ), max N 0 < y :=
        (eventually_gt_atTop _).filter_mono hp.2
      filter_upwards [hmem, hlarge] with y hy hyl
      refine ⟨hN y hy (by omega), Nat.mul_pos hx.2.1 (by omega), ?_⟩
      exact dvd_mul_of_dvd_left hx.2.2 y
    obtain ⟨a, ha, hab, hjoint⟩ := idempotent_joint_sequence p hp D hD hdiv B
    refine ⟨a, ha, ?_, Or.inl ⟨j, ?_⟩⟩
    · intro i
      have hsingle := hjoint {i} (by simp)
      have hm : M ∣ a i := by simpa [D] using hsingle.1.2.2
      exact ⟨hab i, hm⟩
    · intro F hF
      have h := hjoint F hF
      exact ⟨h.1.1, h.2.1⟩
  · obtain ⟨p, hp⟩ := free_add_idem_exists
    have hnot (j : ι) (q : Ultrafilter ℕ) (hq : FreeAddIdem q) : C j ∉ q := by
      intro hm
      exact hcase ⟨j, q, hq, hm⟩
    have hall (q : Ultrafilter ℕ) (hq : FreeAddIdem q) :
        ∀ᶠ n in (q : Filter ℕ), ∀ j, n ∉ C j := by
      apply eventually_all.2
      intro j
      exact Ultrafilter.compl_mem_iff_notMem.mpr (hnot j q hq)
    let D : Set ℕ := {n | 0 < n ∧ M ∣ n ∧ ∀ j, n ∉ C j}
    have hpos : ∀ᶠ n in (p : Filter ℕ), 0 < n :=
      (eventually_gt_atTop 0).filter_mono hp.2
    have hMmem : {n : ℕ | M ∣ n} ∈ p := add_idem_dvd p hp.1 M hM
    have hD : D ∈ p := by
      filter_upwards [hpos, hMmem, hall p hp] with n hnp hnM hn
      exact ⟨hnp, hnM, hn⟩
    have hdiv : ∀ x ∈ D, {y : ℕ | x*y ∈ D} ∈ p := by
      intro x hx
      let q : Ultrafilter ℕ := p.map (fun y => x*y)
      have hq : FreeAddIdem q := dilation_free_add_idem x hx.1 p hp
      have hout : ∀ᶠ y in (p : Filter ℕ), ∀ j, x*y ∉ C j := by
        have h := hall q hq
        simpa [q, Ultrafilter.coe_map, eventually_map] using h
      filter_upwards [hpos, hout] with y hy hxy
      exact ⟨Nat.mul_pos hx.1 hy, dvd_mul_of_dvd_left hx.2.1 y, hxy⟩
    obtain ⟨a, ha, hab, hjoint⟩ := idempotent_joint_sequence p hp D hD hdiv B
    refine ⟨a, ha, ?_, Or.inr ?_⟩
    · intro i
      have hsingle := hjoint {i} (by simp)
      have hm : M ∣ a i := by simpa [D] using hsingle.1.2.1
      exact ⟨hab i, hm⟩
    · intro F hF
      have h := hjoint F hF
      exact ⟨h.1.2.2, h.2.2.2⟩

/-- A finite coloring whose nonexceptional colors have finite covers by
almost multiplicatively closed sets has one infinite same-sequence FS/FP
witness.  The color type itself need not have any algebraic structure. -/
theorem finite_color_cover_infinite {ι κ : Type*} [Finite ι]
    (color : ℕ → κ) (C : ι → Set ℕ) (label : ι → κ) (exception : κ)
    (hC : ∀ i, AlmostMulClosed (C i))
    (hcolor : ∀ i n, 0 < n → n ∈ C i → color n = label i)
    (hout : ∀ n, 0 < n → (∀ i, n ∉ C i) → color n = exception)
    (M B : ℕ) (hM : 0 < M) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      ∃ c : κ, ∀ F : Finset ℕ, F.Nonempty →
        color (∑ i ∈ F, a i) = c ∧ color (∏ i ∈ F, a i) = c := by
  obtain ⟨a, ha, hlarge, hcases⟩ := finite_almost_closed_dichotomy C hC M B hM
  have hpos (i : ℕ) : 0 < a i := by have := (hlarge i).1; omega
  have hsumpos (F : Finset ℕ) (hF : F.Nonempty) : 0 < ∑ i ∈ F, a i :=
    Finset.sum_pos (fun i _ => hpos i) hF
  have hprodpos (F : Finset ℕ) : 0 < ∏ i ∈ F, a i :=
    Finset.prod_pos (fun i _ => hpos i)
  refine ⟨a, ha, hlarge, ?_⟩
  rcases hcases with ⟨j, hj⟩ | hj
  · refine ⟨label j, ?_⟩
    intro F hF
    have h := hj F hF
    exact ⟨hcolor j _ (hsumpos F hF) h.1, hcolor j _ (hprodpos F) h.2⟩
  · refine ⟨exception, ?_⟩
    intro F hF
    have h := hj F hF
    exact ⟨hout _ (hsumpos F hF) h.1, hout _ (hprodpos F) h.2⟩

/-- Convert a single injective infinite joint witness into the exact
subtype-indexed finite-set shape used by the specification. -/
theorem sequence_to_exact_spec {κ : Type*} (color : ℕ → κ)
    (a : ℕ → ℕ) (ha : Function.Injective a) (B M : ℕ)
    (hlarge : ∀ i, B < a i ∧ M ∣ a i)
    (c : κ) (hc : ∀ F : Finset ℕ, F.Nonempty →
      color (∑ i ∈ F, a i) = c ∧ color (∏ i ∈ F, a i) = c)
    (m : ℕ) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, B < x ∧ M ∣ x) ∧
      ∀ S : Finset A, S.Nonempty →
        color (∑ x ∈ S, (x : ℕ)) = c ∧ color (∏ x ∈ S, (x : ℕ)) = c := by
  classical
  let x : Fin m → ℕ := fun i => a i.val
  have hx : Function.Injective x := ha.comp Fin.val_injective
  let A : Finset ℕ := Finset.univ.image x
  have hcard : A.card = m := by
    simpa [A] using Finset.card_image_of_injective (Finset.univ : Finset (Fin m)) hx
  have hAB : ∀ z ∈ A, B < z ∧ M ∣ z := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hlarge i.val
  let e : Fin m ≃ A := Equiv.ofBijective
    (fun i => ⟨x i, by simp [A]⟩) (by
      constructor
      · intro i j hij
        apply hx
        exact congrArg Subtype.val hij
      · intro z
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp z.property
        exact ⟨i, Subtype.ext hi⟩)
  have he (z : A) : a (e.symm z).val = (z : ℕ) := by
    have hz := congrArg (fun v : A => (v : ℕ)) (e.apply_symm_apply z)
    change a (e.symm z).val = (z : ℕ) at hz
    exact hz
  refine ⟨A, hcard, hAB, ?_⟩
  intro S hS
  let I : Finset (Fin m) := S.map e.symm.toEmbedding
  let F : Finset ℕ := I.image Fin.val
  have hF : F.Nonempty := Finset.image_nonempty.mpr (Finset.map_nonempty.mpr hS)
  have hs1 : (∑ i ∈ F, a i) = ∑ i ∈ I, a i.val :=
    Finset.sum_image Fin.val_injective.injOn
  have hp1 : (∏ i ∈ F, a i) = ∏ i ∈ I, a i.val :=
    Finset.prod_image Fin.val_injective.injOn
  have hs2 : (∑ i ∈ I, a i.val) = ∑ z ∈ S, (z : ℕ) := by
    simp only [I, Finset.sum_map]
    exact Finset.sum_congr rfl (fun z _ => he z)
  have hp2 : (∏ i ∈ I, a i.val) = ∏ z ∈ S, (z : ℕ) := by
    simp only [I, Finset.prod_map]
    exact Finset.prod_congr rfl (fun z _ => he z)
  simpa [hs1, hs2, hp1, hp2] using hc F hF

/-- Exact finite-set result for the finite-cover criterion, with prescribed
lower bound and divisibility.  This does not assert the criterion for every
coloring. -/
theorem finite_color_cover_exact {ι κ : Type*} [Finite ι]
    (color : ℕ → κ) (C : ι → Set ℕ) (label : ι → κ) (exception : κ)
    (hC : ∀ i, AlmostMulClosed (C i))
    (hcolor : ∀ i n, 0 < n → n ∈ C i → color n = label i)
    (hout : ∀ n, 0 < n → (∀ i, n ∉ C i) → color n = exception)
    (M B : ℕ) (hM : 0 < M) (m : ℕ) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, B < x ∧ M ∣ x) ∧
      ∃ c : κ, ∀ S : Finset A, S.Nonempty →
        color (∑ x ∈ S, (x : ℕ)) = c ∧ color (∏ x ∈ S, (x : ℕ)) = c := by
  obtain ⟨a, ha, hlarge, c, hc⟩ :=
    finite_color_cover_infinite color C label exception hC hcolor hout M B hM
  obtain ⟨A, hcard, hA, h⟩ :=
    sequence_to_exact_spec color a ha.injective B M hlarge c hc m
  exact ⟨A, hcard, hA, c, h⟩

/-- Tail version: the finite cover may fail at any numbers up to `B`.
Every selected sum and product is greater than `B`, not just the generators. -/
theorem finite_color_tail_cover_infinite {ι κ : Type*} [Finite ι]
    (color : ℕ → κ) (C : ι → Set ℕ) (label : ι → κ) (exception : κ)
    (M B : ℕ) (hM : 0 < M) (hC : ∀ i, AlmostMulClosed (C i))
    (hcolor : ∀ i n, B < n → n ∈ C i → color n = label i)
    (hout : ∀ n, B < n → (∀ i, n ∉ C i) → color n = exception) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      ∃ c : κ, ∀ F : Finset ℕ, F.Nonempty →
        color (∑ i ∈ F, a i) = c ∧ color (∏ i ∈ F, a i) = c := by
  obtain ⟨a, ha, hlarge, hcases⟩ := finite_almost_closed_dichotomy C hC M B hM
  have hsumlarge (F : Finset ℕ) (hF : F.Nonempty) : B < ∑ i ∈ F, a i := by
    obtain ⟨j, hj⟩ := hF
    have hle : a j ≤ ∑ i ∈ F, a i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) hj
    exact lt_of_lt_of_le (hlarge j).1 hle
  have hprodlarge (F : Finset ℕ) (hF : F.Nonempty) : B < ∏ i ∈ F, a i := by
    obtain ⟨j, hj⟩ := hF
    have hle : a j ≤ ∏ i ∈ F, a i :=
      Finset.single_le_prod' (fun i _ => by have := (hlarge i).1; omega) hj
    exact lt_of_lt_of_le (hlarge j).1 hle
  refine ⟨a, ha, hlarge, ?_⟩
  rcases hcases with ⟨j, hj⟩ | hj
  · refine ⟨label j, ?_⟩
    intro F hF
    have h := hj F hF
    exact ⟨hcolor j _ (hsumlarge F hF) h.1, hcolor j _ (hprodlarge F hF) h.2⟩
  · refine ⟨exception, ?_⟩
    intro F hF
    have h := hj F hF
    exact ⟨hout _ (hsumlarge F hF) h.1, hout _ (hprodlarge F hF) h.2⟩

private theorem fin2_other (a b : Fin 2) (h : a ≠ b) : a = b+1 := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- Two colors, all sizes, when one positive color class is a finite union
of almost multiplicatively closed sets. -/
theorem two_color_finite_union_infinite {ι : Type*} [Finite ι]
    (color : ℕ → Fin 2) (c : Fin 2) (C : ι → Set ℕ)
    (hC : ∀ i, AlmostMulClosed (C i))
    (hcover : ∀ n, 0 < n → (color n = c ↔ ∃ i, n ∈ C i))
    (M B : ℕ) (hM : 0 < M) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      ∃ d : Fin 2, ∀ F : Finset ℕ, F.Nonempty →
        color (∑ i ∈ F, a i) = d ∧ color (∏ i ∈ F, a i) = d := by
  apply finite_color_cover_infinite color C (fun _ => c) (c+1) hC
  · intro i n hn hni
    exact (hcover n hn).2 ⟨i, hni⟩
  · intro n hn hnot
    apply fin2_other
    intro hc
    obtain ⟨i, hi⟩ := (hcover n hn).1 hc
    exact hnot i hi
  · exact hM

/-- The same theorem when the cover describes the chosen color only on a
cofinite tail. -/
theorem two_color_tail_union_infinite {ι : Type*} [Finite ι]
    (color : ℕ → Fin 2) (c : Fin 2) (C : ι → Set ℕ)
    (M B : ℕ) (hM : 0 < M) (hC : ∀ i, AlmostMulClosed (C i))
    (hcover : ∀ n, B < n → (color n = c ↔ ∃ i, n ∈ C i)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      ∃ d : Fin 2, ∀ F : Finset ℕ, F.Nonempty →
        color (∑ i ∈ F, a i) = d ∧ color (∏ i ∈ F, a i) = d := by
  apply finite_color_tail_cover_infinite color C (fun _ => c) (c+1) M B hM hC
  · intro i n hn hni
    exact (hcover n hn).2 ⟨i, hni⟩
  · intro n hn hnot
    apply fin2_other
    intro hc
    obtain ⟨i, hi⟩ := (hcover n hn).1 hc
    exact hnot i hi

/-- The corresponding exact subtype-indexed statement, for arbitrary size. -/
theorem two_color_finite_union_exact {ι : Type*} [Finite ι]
    (color : ℕ → Fin 2) (c : Fin 2) (C : ι → Set ℕ)
    (hC : ∀ i, AlmostMulClosed (C i))
    (hcover : ∀ n, 0 < n → (color n = c ↔ ∃ i, n ∈ C i))
    (M B : ℕ) (hM : 0 < M) (m : ℕ) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, B < x ∧ M ∣ x) ∧
      ∃ d : Fin 2, ∀ S : Finset A, S.Nonempty →
        color (∑ x ∈ S, (x : ℕ)) = d ∧ color (∏ x ∈ S, (x : ℕ)) = d := by
  obtain ⟨a, ha, hlarge, d, hd⟩ :=
    two_color_finite_union_infinite color c C hC hcover M B hM
  obtain ⟨A, hcard, hA, h⟩ :=
    sequence_to_exact_spec color a ha.injective B M hlarge d hd m
  exact ⟨A, hcard, hA, d, h⟩

/-- The complement of the squares of primes. -/
def PrimeSquareComplement : Set ℕ :=
  Set.univ \ PrimePowerExceptions (fun _ => 2)

/-- A concrete non-semigroup example of the row-eventual condition. -/
theorem primeSquareComplement_almost : AlmostMulClosed PrimeSquareComplement := by
  apply almostMulClosed_diff_of_divisorSparse
  · intro x _ y _
    exact Set.mem_univ _
  · exact primePowerExceptions_divisorSparse (fun _ => 2)

private theorem prime_mem_primeSquareComplement {p : ℕ} (hp : p.Prime) :
    p ∈ PrimeSquareComplement := by
  simp only [PrimeSquareComplement, Set.mem_sdiff, Set.mem_univ, true_and,
    PrimePowerExceptions, Set.mem_ofPred_eq]
  rintro ⟨q, hq, heq⟩
  have hqp : q ∣ p := by rw [heq, pow_two]; exact dvd_mul_right q q
  have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp
  subst q
  have hp2 := hp.two_le
  simp only [pow_two] at heq
  nlinarith

private theorem square_not_mem_primeSquareComplement {p : ℕ} (hp : p.Prime) :
    p*p ∉ PrimeSquareComplement := by
  simp only [PrimeSquareComplement, Set.mem_sdiff, Set.mem_univ, true_and,
    PrimePowerExceptions, Set.mem_ofPred_eq]
  exact not_not_intro ⟨p, hp, by simp [pow_two]⟩

/-- Even on a tail, this set is not a union of multiplicative semigroups:
a large prime belongs to it but its square does not.  The index type may
be arbitrary, so this rules out infinite unions as well. -/
theorem primeSquareComplement_not_tail_union_mulClosed {ι : Type*}
    (C : ι → Set ℕ) (B : ℕ)
    (hcover : ∀ n, B < n → (n ∈ PrimeSquareComplement ↔ ∃ i, n ∈ C i)) :
    ¬ (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x*y ∈ C i) := by
  intro hclosed
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B+1)
  have hpB' : B < p := by omega
  obtain ⟨i, hi⟩ := (hcover p hpB').1 (prime_mem_primeSquareComplement hp)
  have hppB : B < p*p :=
    lt_of_lt_of_le hpB' (Nat.le_mul_of_pos_left p hp.pos)
  have hpp : p*p ∈ PrimeSquareComplement :=
    (hcover (p*p) hppB).2 ⟨i, hclosed i p hi p hi⟩
  exact (square_not_mem_primeSquareComplement hp) hpp

/-- The prime-square complement is not eventually periodic: for any proposed
period and cutoff there is a prime square followed by a non-prime-square. -/
theorem primeSquareComplement_aperiodic (B T : ℕ) (hT : 0 < T) :
    ∃ n : ℕ, B < n ∧ n ∉ PrimeSquareComplement ∧
      n+T ∈ PrimeSquareComplement := by
  obtain ⟨p, hpmax, hp⟩ := Nat.exists_infinite_primes (max B T + 1)
  have hpB : B < p := by omega
  have hpT : T < p := by omega
  have hppB : B < p*p := lt_of_lt_of_le hpB (Nat.le_mul_of_pos_left p hp.pos)
  refine ⟨p*p, hppB, square_not_mem_primeSquareComplement hp, ?_⟩
  simp only [PrimeSquareComplement, Set.mem_sdiff, Set.mem_univ, true_and,
    PrimePowerExceptions, Set.mem_ofPred_eq]
  rintro ⟨q, _, heq⟩
  simp only [pow_two] at heq
  have hpq : p < q := by
    by_contra h
    have hqp : q ≤ p := by omega
    have hm : q*q ≤ p*p := Nat.mul_le_mul hqp hqp
    omega
  have hm : (p+1)*(p+1) ≤ q*q :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- A two-coloring covered by the new theorem, with an aperiodic color class
that is not even an infinite union of multiplicative semigroups on a tail. -/
noncomputable def primeSquareColor : ℕ → Fin 2 := by
  classical
  exact fun n => if n ∈ PrimeSquareComplement then 0 else 1

/-- One infinite positive joint FS/FP sequence for the prime-square coloring,
with arbitrary lower bound and divisibility. -/
theorem primeSquareColor_joint (M B : ℕ) (hM : 0 < M) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      ∃ c : Fin 2, ∀ F : Finset ℕ, F.Nonempty →
        primeSquareColor (∑ i ∈ F, a i) = c ∧
          primeSquareColor (∏ i ∈ F, a i) = c := by
  classical
  apply two_color_finite_union_infinite primeSquareColor 0
    (fun _ : Unit => PrimeSquareComplement)
  · intro _
    exact primeSquareComplement_almost
  · intro n _
    simp [primeSquareColor]
  · exact hM

/-- The exact diagram stated using ordinary subsets of the generator set. -/
def JointOn {κ : Type*} (color : ℕ → κ) (d : κ) (A : Finset ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ A → T.Nonempty →
    color (∑ x ∈ T, x) = d ∧ color (∏ x ∈ T, x) = d

/-- Ordinary subsets and the specification's subtype-indexed subsets agree. -/
theorem jointOn_iff_subtype {κ : Type*} (color : ℕ → κ) (d : κ) (A : Finset ℕ) :
    JointOn color d A ↔ ∀ S : Finset A, S.Nonempty →
      color (∑ x ∈ S, (x : ℕ)) = d ∧ color (∏ x ∈ S, (x : ℕ)) = d := by
  classical
  constructor
  · intro h S hS
    let T : Finset ℕ := S.image Subtype.val
    have hT : T ⊆ A := by
      intro x hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
      exact z.property
    have hTne : T.Nonempty := Finset.image_nonempty.mpr hS
    have hs : (∑ x ∈ T, x) = ∑ z ∈ S, (z : ℕ) :=
      Finset.sum_image Subtype.val_injective.injOn
    have hp : (∏ x ∈ T, x) = ∏ z ∈ S, (z : ℕ) :=
      Finset.prod_image Subtype.val_injective.injOn
    simpa [hs, hp] using h T hT hTne
  · intro h T hTA hTne
    let S : Finset A := T.subtype (fun z => z ∈ A)
    have hSne : S.Nonempty := by
      obtain ⟨t, ht⟩ := hTne
      refine ⟨⟨t, hTA ht⟩, ?_⟩
      simp [S, ht]
    have hs : (∑ z ∈ S, (z : ℕ)) = ∑ x ∈ T, x := by
      simpa [S] using (Finset.sum_subtype_of_mem (s := T) (p := fun z => z ∈ A) id hTA)
    have hp : (∏ z ∈ S, (z : ℕ)) = ∏ x ∈ T, x := by
      simpa [S] using (Finset.prod_subtype_of_mem (s := T) (p := fun z => z ∈ A) id hTA)
    simpa [hs, hp] using h S hSne

private theorem jointOn_mono {κ : Type*} {color : ℕ → κ} {d : κ} {A B : Finset ℕ}
    (hBA : B ⊆ A) (hA : JointOn color d A) : JointOn color d B := by
  intro T hTB hT
  exact hA T (hTB.trans hBA) hT

/-- Adding zero to a diagram already colored with the color of zero is exact:
subsets containing zero have product zero and otherwise the same sum. -/
theorem jointOn_insert_zero_iff {κ : Type*} (color : ℕ → κ) (A : Finset ℕ) :
    JointOn color (color 0) (insert 0 A) ↔ JointOn color (color 0) A := by
  classical
  constructor
  · exact jointOn_mono (Finset.subset_insert _ _)
  · intro h T hT hTne
    by_cases hz : 0 ∈ T
    · let U := T.erase 0
      have hUA : U ⊆ A := by
        intro z hzU
        have hzt : z ∈ T := (Finset.mem_erase.mp hzU).2
        have hz0 : z ≠ 0 := (Finset.mem_erase.mp hzU).1
        rcases Finset.mem_insert.mp (hT hzt) with heq | ha
        · exact (hz0 heq).elim
        · exact ha
      have hTform : T = insert 0 U := (Finset.insert_erase hz).symm
      have hs : (∑ z ∈ T, z) = ∑ z ∈ U, z := by
        rw [hTform, Finset.sum_insert (Finset.notMem_erase 0 T)]
        simp [U]
      have hp : (∏ z ∈ T, z) = 0 := by
        rw [hTform, Finset.prod_insert (Finset.notMem_erase 0 T)]
        simp
      by_cases hUne : U.Nonempty
      · exact ⟨by simpa [hs] using (h U hUA hUne).1, by simp [hp]⟩
      · have he : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
        simp [hs, hp, he]
    · have hTA : T ⊆ A := by
        intro z hzT
        rcases Finset.mem_insert.mp (hT hzT) with he | ha
        · subst z
          exact (hz hzT).elim
        · exact ha
      exact h T hTA hTne

/-- The two-generator diagram really is the four displayed values. -/
theorem jointOn_pair_iff {κ : Type*} (color : ℕ → κ) (d : κ) {a b : ℕ}
    (hab : a ≠ b) :
    JointOn color d {a,b} ↔
      color a = d ∧ color b = d ∧ color (a+b) = d ∧ color (a*b) = d := by
  classical
  constructor
  · intro h
    have h1 := h {a} (by simp) (by simp)
    have h2 := h {b} (by simp) (by simp)
    have h12 := h {a,b} (by simp) (by simp)
    simpa [hab] using And.intro h1.1 (And.intro h2.1 h12)
  · rintro ⟨ha, hb, hs, hp⟩ T hT hTne
    have he (x : ℕ) (hx : x ∈ T) : x = a ∨ x = b := by
      simpa using hT hx
    have hcases : T = {a} ∨ T = {b} ∨ T = {a,b} := by
      by_cases hTa : a ∈ T
      · by_cases hTb : b ∈ T
        · right; right
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨he x, by rintro (rfl | rfl) <;> assumption⟩
        · left
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            rcases he x hx with h | h
            · exact h
            · subst x; exact (hTb hx).elim
          · intro h; subst x; exact hTa
      · right; left
        have hTb : b ∈ T := by
          obtain ⟨x, hx⟩ := hTne
          rcases he x hx with h | h
          · subst x; exact (hTa hx).elim
          · subst x; exact hx
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases he x hx with h | h
          · subst x; exact (hTa hx).elim
          · exact h
        · intro h; subst x; exact hTb
    rcases hcases with h | h | h
    · simp [h, ha]
    · simp [h, hb]
    · simp [h, hab, hs, hp]

/-- Exact zero-allowing three-generator target, stated without importing the
unproved specification. -/
def SpecTriple {κ : Type*} (color : ℕ → κ) : Prop :=
  ∃ A : Finset ℕ, 3 ≤ A.card ∧ ∃ d : κ,
    ∀ S : Finset A, S.Nonempty →
      color (∑ x ∈ S, (x : ℕ)) = d ∧ color (∏ x ∈ S, (x : ℕ)) = d

/-- At two colors and size three, this definition is definitionally the
specialization of the displayed specification type, including zero. -/
theorem specTriple_is_specification_2_3 (color : ℕ → Fin 2) :
    SpecTriple color ↔ ∃ (A : Finset ℕ), A.card ≥ 3 ∧ ∃ c, ∀ (S : Finset A),
      S.Nonempty → color (∑ x ∈ S, x) = c ∧ color (∏ x ∈ S, x) = c := Iff.rfl

/-- A joint diagram of exactly three positive distinct generators. -/
def PositiveTriple {κ : Type*} (color : ℕ → κ) : Prop :=
  ∃ A : Finset ℕ, A.card = 3 ∧ (∀ x ∈ A, 0 < x) ∧
    ∃ d : κ, JointOn color d A

/-- Two positive distinct generators whose complete joint diagram has the
color of zero. -/
def ZeroColorPair {κ : Type*} (color : ℕ → κ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧
    color a = color 0 ∧ color b = color 0 ∧
      color (a+b) = color 0 ∧ color (a*b) = color 0

/-- Precisely how the zero-allowing specification differs from a positive
triple: a zero-color positive pair also gives an exact triple.  This
reduction works for any color type, not only for two colors. -/
theorem specTriple_iff_positive_or_zero_pair {κ : Type*} (color : ℕ → κ) :
    SpecTriple color ↔ PositiveTriple color ∨ ZeroColorPair color := by
  classical
  constructor
  · rintro ⟨A, hcard, d, hA⟩
    obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hcard
    have hB : JointOn color d B :=
      jointOn_mono hBA ((jointOn_iff_subtype color d A).2 hA)
    by_cases hz : 0 ∈ B
    · right
      have hd : color 0 = d := by
        have h0 := hB {0} (by simpa using hz) (by simp)
        simpa using h0.1
      have hB0 : JointOn color (color 0) B := by rw [hd]; exact hB
      have htwo : (B.erase 0).card = 2 := by
        rw [Finset.card_erase_of_mem hz, hBcard]
      obtain ⟨a, b, hab, habs⟩ := Finset.card_eq_two.mp htwo
      have ha : a ∈ B.erase 0 := by rw [habs]; simp
      have hb : b ∈ B.erase 0 := by rw [habs]; simp
      have hapos : 0 < a := by have := (Finset.mem_erase.mp ha).1; omega
      have hbpos : 0 < b := by have := (Finset.mem_erase.mp hb).1; omega
      have hpair : JointOn color (color 0) {a,b} := by
        rw [← habs]
        exact jointOn_mono (Finset.erase_subset _ _) hB0
      exact ⟨a, b, hapos, hbpos, hab, (jointOn_pair_iff color (color 0) hab).1 hpair⟩
    · left
      refine ⟨B, hBcard, ?_, d, hB⟩
      intro x hx
      have hx0 : x ≠ 0 := by intro h; subst x; exact hz hx
      omega
  · rintro (⟨A, hcard, _, d, hA⟩ | ⟨a, b, ha, hb, hab, hdiag⟩)
    · exact ⟨A, by omega, d, (jointOn_iff_subtype color d A).1 hA⟩
    · have hpair : JointOn color (color 0) {a,b} :=
        (jointOn_pair_iff color (color 0) hab).2 hdiag
      have hzero : JointOn color (color 0) (insert 0 {a,b}) :=
        (jointOn_insert_zero_iff color {a,b}).2 hpair
      refine ⟨insert 0 {a,b}, ?_, color 0,
        (jointOn_iff_subtype color (color 0) (insert 0 {a,b})).1 hzero⟩
      have h0a : 0 ≠ a := by omega
      have h0b : 0 ≠ b := by omega
      simp [h0a, h0b, hab]

/-- If the exact two-color triple fails, then in *each* color there are
arbitrarily large fixed left factors with infinitely many same-colored right
factors whose product has the other color.  This is a necessary condition,
not a proof that a countercoloring exists. -/
theorem failure_forces_unbounded_defect_rows (color : ℕ → Fin 2)
    (hfail : ¬ SpecTriple color) (c : Fin 2) (K : ℕ) :
    ∃ x : ℕ, K < x ∧ color x = c ∧
      ∀ N : ℕ, ∃ y : ℕ, N < y ∧ color y = c ∧ color (x*y) ≠ c := by
  classical
  by_contra hbad
  have hrow (x : ℕ) (hxK : K < x) (hxc : color x = c) :
      ∃ N, ∀ y, N < y → color y = c → color (x*y) = c := by
    by_contra h
    have hinf : ∀ N, ∃ y, N < y ∧ color y = c ∧ color (x*y) ≠ c := by
      push Not at h
      exact h
    exact hbad ⟨x, hxK, hxc, hinf⟩
  let C : Unit → Set ℕ := fun _ => {n | K < n ∧ color n = c}
  have hC : ∀ i, AlmostMulClosed (C i) := by
    intro i x hx _
    obtain ⟨N, hN⟩ := hrow x hx.1 hx.2
    refine ⟨N, ?_⟩
    intro y hy hyN
    have hypos : 0 < y := by omega
    have hxle : x ≤ x*y := Nat.le_mul_of_pos_right x hypos
    exact ⟨lt_of_lt_of_le hx.1 hxle, hN y hyN hy.2⟩
  have hcover : ∀ n, K < n → (color n = c ↔ ∃ i, n ∈ C i) := by
    intro n hn
    simp [C, hn]
  obtain ⟨a, ha, hlarge, d, hd⟩ :=
    two_color_tail_union_infinite color c C 1 K (by omega) hC hcover
  obtain ⟨A, hcard, _, h⟩ :=
    sequence_to_exact_spec color a ha.injective K 1 hlarge d hd 3
  apply hfail
  exact ⟨A, by omega, d, h⟩

/-- A bounded version of the exact finite-set diagram.  All nonempty sums
and products must lie in the initial interval. -/
def BoundedJoint (color : ℕ → Fin 2) (m N : ℕ) : Prop :=
  ∃ A : Finset ℕ, A.card = m ∧ ∃ d : Fin 2,
    ∀ S : Finset A, S.Nonempty →
      (∑ x ∈ S, (x : ℕ)) ≤ N ∧ (∏ x ∈ S, (x : ℕ)) ≤ N ∧
      color (∑ x ∈ S, (x : ℕ)) = d ∧ color (∏ x ∈ S, (x : ℕ)) = d

/-- Every bounded diagram depends only on the colors in that initial interval. -/
theorem boundedJoint_of_agree {f g : ℕ → Fin 2} {m N : ℕ}
    (hagree : ∀ n, n ≤ N → f n = g n) (h : BoundedJoint f m N) :
    BoundedJoint g m N := by
  obtain ⟨A, hcard, d, hA⟩ := h
  refine ⟨A, hcard, d, ?_⟩
  intro S hS
  obtain ⟨hs, hp, hcs, hcp⟩ := hA S hS
  exact ⟨hs, hp, (hagree _ hs).symm.trans hcs, (hagree _ hp).symm.trans hcp⟩

/-- A single uniform bound over the almost-closed class would already be the
same uniform bound for *all* two-colorings.  The restricted class includes
arbitrary finite prefixes extended by one constant color, so pointwise
existence cannot simply be upgraded by compactness. -/
theorem uniform_almost_closed_iff_all (m N : ℕ) :
    (∀ color : ℕ → Fin 2,
        (∃ c, AlmostMulClosed {n | color n = c}) → BoundedJoint color m N) ↔
      (∀ color : ℕ → Fin 2, BoundedJoint color m N) := by
  constructor
  · intro h color
    let trunc : ℕ → Fin 2 := fun n => if n ≤ N then color n else 0
    have halmost : AlmostMulClosed {n | trunc n = 1} := by
      intro x hx hxpos
      refine ⟨N, ?_⟩
      intro y hy hyN
      have : trunc y = 0 := by simp [trunc, not_le_of_gt hyN]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      exact (h01 (this.symm.trans hy)).elim
    have hw : BoundedJoint trunc m N := h trunc ⟨1, halmost⟩
    apply boundedJoint_of_agree (f := trunc) (g := color) ?_ hw
    intro n hn
    simp [trunc, hn]
  · intro h color _
    exact h color

/-- A bounded positive-generator version, stronger than the zero-allowing
bounded witness. -/
def BoundedPositiveJoint (color : ℕ → Fin 2) (m N : ℕ) : Prop :=
  ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧ ∃ d : Fin 2,
    ∀ S : Finset A, S.Nonempty →
      (∑ x ∈ S, (x : ℕ)) ≤ N ∧ (∏ x ∈ S, (x : ℕ)) ≤ N ∧
      color (∑ x ∈ S, (x : ℕ)) = d ∧ color (∏ x ∈ S, (x : ℕ)) = d

private theorem boundedPositive_mono {m N N' : ℕ} (hNN' : N ≤ N')
    {f : ℕ → Fin 2} (hf : BoundedPositiveJoint f m N) :
    BoundedPositiveJoint f m N' := by
  obtain ⟨A, hc, hpos, d, h⟩ := hf
  refine ⟨A, hc, hpos, d, ?_⟩
  intro S hS
  obtain ⟨hs, hp, hcs, hcp⟩ := h S hS
  exact ⟨hs.trans hNN', hp.trans hNN', hcs, hcp⟩

/-- Bounded witnesses form an open set of colorings in the product topology. -/
theorem boundedPositive_open (m N : ℕ) :
    IsOpen {f : ℕ → Fin 2 | BoundedPositiveJoint f m N} := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro f hf
  obtain ⟨A, hcard, hpos, d, hc⟩ := hf
  let W : Set (ℕ → Fin 2) := {g | ∀ T : Finset A, T.Nonempty →
    g (∑ x ∈ T, (x : ℕ)) = d ∧ g (∏ x ∈ T, (x : ℕ)) = d}
  have hW : IsOpen W := by
    have hWeq : W = ⋂ T : Finset A, ⋂ _ : T.Nonempty,
        ((fun g : ℕ → Fin 2 => g (∑ x ∈ T, (x : ℕ))) ⁻¹' {d} ∩
         (fun g : ℕ → Fin 2 => g (∏ x ∈ T, (x : ℕ))) ⁻¹' {d}) := by
      ext g
      simp [W]
    rw [hWeq]
    apply isOpen_iInter_of_finite
    intro T
    apply isOpen_iInter_of_finite
    intro _
    exact ((isOpen_discrete ({d} : Set (Fin 2))).preimage
      (continuous_apply (∑ x ∈ T, (x : ℕ)) : Continuous
        (fun g : ℕ → Fin 2 => g (∑ x ∈ T, (x : ℕ))))).inter
      ((isOpen_discrete ({d} : Set (Fin 2))).preimage
      (continuous_apply (∏ x ∈ T, (x : ℕ)) : Continuous
        (fun g : ℕ → Fin 2 => g (∏ x ∈ T, (x : ℕ)))))
  refine ⟨W, ?_, hW, ?_⟩
  · intro g hg
    refine ⟨A, hcard, hpos, d, ?_⟩
    intro T hT
    exact ⟨(hc T hT).1, (hc T hT).2.1, (hg T hT).1, (hg T hT).2⟩
  · intro T hT
    exact ⟨(hc T hT).2.2.1, (hc T hT).2.2.2⟩

/-- A quantitative, finitely checkable approximation to almost closure.
Only products at most `N` are constrained. -/
def LocalMulClosed (threshold : ℕ → ℕ) (color : ℕ → Fin 2) (c : Fin 2) (N : ℕ) : Prop :=
  ∀ x y, 0 < x → threshold x < y → x*y ≤ N →
    color x = c → color y = c → color (x*y) = c

private theorem localMulClosed_mono {threshold : ℕ → ℕ} {color : ℕ → Fin 2}
    {c : Fin 2} {N N' : ℕ} (hNN' : N ≤ N')
    (h : LocalMulClosed threshold color c N') : LocalMulClosed threshold color c N := by
  intro x y hx hy hxy hcx hcy
  exact h x y hx hy (hxy.trans hNN') hcx hcy

/-- The local multiplicative constraints are closed in the coloring space. -/
theorem localMulClosed_closed (threshold : ℕ → ℕ) (c : Fin 2) (N : ℕ) :
    IsClosed {f : ℕ → Fin 2 | LocalMulClosed threshold f c N} := by
  classical
  have heq : {f : ℕ → Fin 2 | LocalMulClosed threshold f c N} =
      ⋂ x : ℕ, ⋂ y : ℕ, ⋂ _ : 0 < x, ⋂ _ : threshold x < y, ⋂ _ : x*y ≤ N,
        (((fun f : ℕ → Fin 2 => f x) ⁻¹' {c})ᶜ ∪
         ((fun f : ℕ → Fin 2 => f y) ⁻¹' {c})ᶜ ∪
         ((fun f : ℕ → Fin 2 => f (x*y)) ⁻¹' {c})) := by
    ext f
    simp only [LocalMulClosed, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h x y hx hy hxy
      by_cases hxcol : f x = c
      · by_cases hycol : f y = c
        · exact Or.inr (h x y hx hy hxy hxcol hycol)
        · exact Or.inl (Or.inr hycol)
      · exact Or.inl (Or.inl hxcol)
    · intro h x y hx hy hxy hxcol hycol
      rcases h x y hx hy hxy with (hn | hn) | hxycol
      · exact (hn hxcol).elim
      · exact (hn hycol).elim
      · exact hxycol
  rw [heq]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro _
  have hopen (z : ℕ) : IsOpen ((fun f : ℕ → Fin 2 => f z) ⁻¹' {c}) :=
    (isOpen_discrete ({c} : Set (Fin 2))).preimage (continuous_apply z)
  have hclosed (z : ℕ) : IsClosed ((fun f : ℕ → Fin 2 => f z) ⁻¹' {c}) :=
    (isClosed_discrete ({c} : Set (Fin 2))).preimage (continuous_apply z)
  exact ((hopen x).isClosed_compl.union (hopen y).isClosed_compl).union (hclosed (x*y))

/-- If the exceptional right-factor bound is specified in advance, then
compactness supplies a *uniform finite* bound even for colorings of a finite
interval with only the corresponding local closure constraints. -/
theorem local_closed_uniform_fixed_color (threshold : ℕ → ℕ) (m : ℕ) (c : Fin 2) :
    ∃ N, ∀ f : ℕ → Fin 2, LocalMulClosed threshold f c N →
      BoundedPositiveJoint f m N := by
  classical
  by_contra hfail
  let K (n : ℕ) : Set (ℕ → Fin 2) :=
    {f | LocalMulClosed threshold f c n ∧ ¬ BoundedPositiveJoint f m n}
  have hclosed (n : ℕ) : IsClosed (K n) := by
    change IsClosed ({f : ℕ → Fin 2 | LocalMulClosed threshold f c n} ∩
      {f : ℕ → Fin 2 | BoundedPositiveJoint f m n}ᶜ)
    exact (localMulClosed_closed threshold c n).inter (boundedPositive_open m n).isClosed_compl
  have hnonempty (n : ℕ) : (K n).Nonempty := by
    by_contra hn
    apply hfail
    refine ⟨n, ?_⟩
    intro f hf
    by_contra hbad
    exact hn ⟨f, hf, hbad⟩
  have hdecr (n : ℕ) : K (n+1) ⊆ K n := by
    intro f hf
    refine ⟨localMulClosed_mono (by omega) hf.1, ?_⟩
    intro hgood
    exact hf.2 (boundedPositive_mono (by omega) hgood)
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hdecr hnonempty (hclosed 0).isCompact hclosed
  have hglobal : ∀ x y, 0 < x → threshold x < y →
      f x = c → f y = c → f (x*y) = c := by
    intro x y hx hy hcx hcy
    have hloc := (Set.mem_iInter.mp hf (x*y)).1
    exact hloc x y hx hy (le_refl _) hcx hcy
  let C : Unit → Set ℕ := fun _ => {n | f n = c}
  have hC : ∀ i, AlmostMulClosed (C i) := by
    intro i x hx hxpos
    exact ⟨threshold x, fun y hy hty => hglobal x y hxpos hty hx hy⟩
  have hcover : ∀ n, 0 < n → (f n = c ↔ ∃ i, n ∈ C i) := by
    intro n _
    simp [C]
  obtain ⟨A, hcard, hlarge, d, hA⟩ :=
    two_color_finite_union_exact f c C hC hcover 1 0 (by decide) m
  let N : ℕ := (Finset.univ : Finset (Finset A)).sup (fun T =>
    max (∑ x ∈ T, (x : ℕ)) (∏ x ∈ T, (x : ℕ)))
  have hgood : BoundedPositiveJoint f m N := by
    refine ⟨A, hcard, (fun x hx => (hlarge x hx).1), d, ?_⟩
    intro T hT
    have hmax : max (∑ x ∈ T, (x : ℕ)) (∏ x ∈ T, (x : ℕ)) ≤ N :=
      Finset.le_sup (f := fun U : Finset A =>
        max (∑ x ∈ U, (x : ℕ)) (∏ x ∈ U, (x : ℕ))) (Finset.mem_univ T)
    exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax,
      (hA T hT).1, (hA T hT).2⟩
  exact (Set.mem_iInter.mp hf N).2 hgood

/-- Uniform finite form with either color allowed to obey the prescribed
closure bound.  All generators are positive; their complete FS/FP diagram
stays within `[1,N]`. -/
theorem local_closed_uniform (threshold : ℕ → ℕ) (m : ℕ) :
    ∃ N, ∀ f : ℕ → Fin 2,
      (∃ c, LocalMulClosed threshold f c N) → BoundedPositiveJoint f m N := by
  obtain ⟨N0, h0⟩ := local_closed_uniform_fixed_color threshold m 0
  obtain ⟨N1, h1⟩ := local_closed_uniform_fixed_color threshold m 1
  refine ⟨max N0 N1, ?_⟩
  intro f ⟨c, hc⟩
  fin_cases c
  · apply boundedPositive_mono (le_max_left N0 N1)
    exact h0 f (localMulClosed_mono (le_max_left N0 N1) hc)
  · apply boundedPositive_mono (le_max_right N0 N1)
    exact h1 f (localMulClosed_mono (le_max_right N0 N1) hc)

/-- Local closure phrased directly for a finite coloring of `[0,N]`. -/
def IntervalMulClosed (threshold : ℕ → ℕ) {N : ℕ}
    (f : Fin (N+1) → Fin 2) (c : Fin 2) : Prop :=
  ∀ (x y : ℕ) (hx : x < N+1) (hy : y < N+1) (hxy : x*y < N+1),
    0 < x → threshold x < y →
      f ⟨x, hx⟩ = c → f ⟨y, hy⟩ = c → f ⟨x*y, hxy⟩ = c

/-- Positive exact-size witness whose whole diagram lies in `[0,N]`. -/
def IntervalPositiveJoint {N : ℕ} (f : Fin (N+1) → Fin 2) (m : ℕ) : Prop :=
  ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧ ∃ c : Fin 2,
    ∀ S : Finset A, S.Nonempty →
      ∃ hs : (∑ x ∈ S, (x : ℕ)) < N+1,
      ∃ hp : (∏ x ∈ S, (x : ℕ)) < N+1,
        f ⟨∑ x ∈ S, (x : ℕ), hs⟩ = c ∧
        f ⟨∏ x ∈ S, (x : ℕ), hp⟩ = c

/-- Purely finite interval consequence of the noncomputational theorem.
The bound depends only on `threshold` and `m`, not on the coloring. -/
theorem interval_local_closed_uniform (threshold : ℕ → ℕ) (m : ℕ) :
    ∃ N, ∀ f : Fin (N+1) → Fin 2,
      (∃ c, IntervalMulClosed threshold f c) → IntervalPositiveJoint f m := by
  classical
  obtain ⟨N, hN⟩ := local_closed_uniform threshold m
  refine ⟨N, ?_⟩
  intro f ⟨c, hc⟩
  let extend (n : ℕ) : Fin 2 := if h : n < N+1 then f ⟨n, h⟩ else 0
  have hloc : LocalMulClosed threshold extend c N := by
    intro x y hx hty hxy hcx hcy
    have hypos : 0 < y := by omega
    have hxle : x ≤ x*y := Nat.le_mul_of_pos_right x hypos
    have hyle : y ≤ x*y := Nat.le_mul_of_pos_left y hx
    have hxb : x < N+1 := by omega
    have hyb : y < N+1 := by omega
    have hpb : x*y < N+1 := by omega
    have hextx : extend x = f ⟨x, hxb⟩ := by
      dsimp only [extend]
      rw [dif_pos hxb]
    have hexty : extend y = f ⟨y, hyb⟩ := by
      dsimp only [extend]
      rw [dif_pos hyb]
    have hextp : extend (x*y) = f ⟨x*y, hpb⟩ := by
      dsimp only [extend]
      rw [dif_pos hpb]
    exact hextp.trans (hc x y hxb hyb hpb hx hty
      (hextx.symm.trans hcx) (hexty.symm.trans hcy))
  obtain ⟨A, hcard, hpos, d, hA⟩ := hN extend ⟨c, hloc⟩
  refine ⟨A, hcard, hpos, d, ?_⟩
  intro S hS
  obtain ⟨hs, hp, hcs, hcp⟩ := hA S hS
  have hs' : (∑ x ∈ S, (x : ℕ)) < N+1 := by omega
  have hp' : (∏ x ∈ S, (x : ℕ)) < N+1 := by omega
  refine ⟨hs', hp', ?_, ?_⟩
  · have hext : extend (∑ x ∈ S, (x : ℕ)) = f ⟨∑ x ∈ S, (x : ℕ), hs'⟩ := by
      dsimp only [extend]
      rw [dif_pos hs']
    exact hext.symm.trans hcs
  · have hext : extend (∏ x ∈ S, (x : ℕ)) = f ⟨∏ x ∈ S, (x : ℕ), hp'⟩ := by
      dsimp only [extend]
      rw [dif_pos hp']
    exact hext.symm.trans hcp

#print axioms idempotent_joint_sequence
#print axioms almostMulClosed_diff_of_divisorSparse
#print axioms primePowerExceptions_divisorSparse
#print axioms almostMulClosed_diff_primePowers
#print axioms finite_almost_closed_dichotomy
#print axioms finite_color_cover_infinite
#print axioms finite_color_tail_cover_infinite
#print axioms sequence_to_exact_spec
#print axioms finite_color_cover_exact
#print axioms two_color_finite_union_infinite
#print axioms two_color_finite_union_exact
#print axioms two_color_tail_union_infinite
#print axioms primeSquareComplement_almost
#print axioms primeSquareComplement_not_tail_union_mulClosed
#print axioms primeSquareComplement_aperiodic
#print axioms primeSquareColor_joint
#print axioms jointOn_iff_subtype
#print axioms jointOn_insert_zero_iff
#print axioms jointOn_pair_iff
#print axioms specTriple_is_specification_2_3
#print axioms specTriple_iff_positive_or_zero_pair
#print axioms failure_forces_unbounded_defect_rows
#print axioms uniform_almost_closed_iff_all
#print axioms local_closed_uniform_fixed_color
#print axioms local_closed_uniform
#print axioms interval_local_closed_uniform

end TwoColor172New
