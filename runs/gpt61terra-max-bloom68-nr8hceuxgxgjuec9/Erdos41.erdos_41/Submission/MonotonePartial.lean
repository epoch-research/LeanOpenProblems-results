import Submission.Partial

/-!
# Erdős 41: eventually monotone normalized densities

This file proves the requested zero-liminf result, and the stronger zero-limit
result, for a B₃ set whose `Partial.density` is eventually monotone or
antitone.  The proof uses `Partial.B3_implies_B2`, but neither the admitted
Erdős 41 theorem nor `HelmPartial`.

The hypotheses are very restrictive: for any set, eventual antitonicity is
equivalent to finiteness; for a B₃ set, eventual monotonicity is equivalent to
being contained in `{0}`.  Consequently the disjunction is exactly
finiteness in the B₃ setting.  In particular, it cannot hold for an infinite
B₃ set, so the liminf result is not a nonvacuous instance of the original
infinite-set conjecture.  The concrete singleton example below does satisfy the
antitone hypothesis.

As a separate, nonvacuous consequence, every infinite B₃ density has
arbitrarily late strict rises and falls.  This does not assert that its
liminf and limsup are distinct; `Partial.powers4` gives an explicit infinite
B₃ example.
-/

open Filter Set
open scoped Topology

namespace Erdos41.MonotonePartial

/-- Normalized density strictly increases when the next positive integer belongs to the set. -/
theorem density_increases_at_member (A : Set ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hmem : n + 1 ∈ A) : Partial.density A n < Partial.density A (n + 1) := by
  have hset : A ∩ Icc 1 (n + 1) = insert (n + 1) (A ∩ Icc 1 n) := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_insert_iff]
    constructor
    · rintro ⟨hxA, hxlo, hxhi⟩
      by_cases hx : x = n + 1
      · exact Or.inl hx
      · exact Or.inr ⟨hxA, hxlo, by omega⟩
    · rintro (rfl | ⟨hxA, hxlo, hxhi⟩)
      · exact ⟨hmem, by omega, le_rfl⟩
      · exact ⟨hxA, hxlo, by omega⟩
  have hfinit : (A ∩ Icc 1 n).Finite := (finite_Icc 1 n).subset inter_subset_right
  have hnmem : n + 1 ∉ A ∩ Icc 1 n := by simp
  have hcount : (A ∩ Icc 1 (n + 1)).ncard = (A ∩ Icc 1 n).ncard + 1 := by
    rw [hset, ncard_insert_of_notMem hnmem hfinit]
  have hle : (A ∩ Icc 1 n).ncard ≤ n := by
    have h := ncard_le_ncard (show A ∩ Icc 1 n ⊆ Icc 1 n from inter_subset_right)
      (finite_Icc 1 n)
    simpa using h
  let m : ℝ := (A ∩ Icc 1 n).ncard
  let x : ℝ := n
  let y : ℝ := n + 1
  let r : ℝ := x ^ (1 / 3 : ℝ)
  let s : ℝ := y ^ (1 / 3 : ℝ)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast hn
  have hy : 0 < y := by dsimp [y]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hxy : x < y := by dsimp [x, y]; linarith
  have hrs : r ≤ s := Real.rpow_le_rpow (le_of_lt hx) (le_of_lt hxy) (by norm_num)
  -- The ratio `t / t^(1/3)` is `t^(2/3)`, hence strictly increasing.
  have hratio : x / r < y / s := by
    have ht : x ^ ((2 : ℝ) / 3) < y ^ ((2 : ℝ) / 3) :=
      Real.rpow_lt_rpow (le_of_lt hx) hxy (by norm_num)
    have ha : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rw [← ha, Real.rpow_one_sub' (le_of_lt hx) (by norm_num),
      Real.rpow_one_sub' (le_of_lt hy) (by norm_num)] at ht
    exact ht
  have hcomp : x * s < y * r := (div_lt_div_iff₀ hr hs).mp hratio
  have hmr : m ≤ x := by dsimp [m, x]; exact_mod_cast hle
  have hdiff := mul_le_mul_of_nonneg_right hmr (sub_nonneg.mpr hrs)
  have hprod : m * s < (m + 1) * r := by
    have hxy' : y = x + 1 := by rfl
    rw [hxy'] at hcomp
    nlinarith [hdiff]
  unfold Partial.density
  rw [hcount]
  push_cast
  change m / r < (m + 1) / s
  exact (div_lt_div_iff₀ hr hs).mpr hprod

/-- At a missing next integer, density strictly decreases once the count is positive. -/
theorem density_decreases_at_gap (A : Set ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hpos : (A ∩ Icc 1 n).Nonempty) (hgap : n + 1 ∉ A) :
    Partial.density A (n + 1) < Partial.density A n := by
  have hset : A ∩ Icc 1 (n + 1) = A ∩ Icc 1 n := by
    ext x
    simp only [mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨hxA, hxlo, hxhi⟩
      have hx : x ≠ n + 1 := by
        intro he
        exact hgap (he ▸ hxA)
      exact ⟨hxA, hxlo, by omega⟩
    · rintro ⟨hxA, hxlo, hxhi⟩
      exact ⟨hxA, hxlo, by omega⟩
  have hfinit : (A ∩ Icc 1 n).Finite := (finite_Icc 1 n).subset inter_subset_right
  have hnum : (0 : ℝ) < ((A ∩ Icc 1 n).ncard : ℝ) := by
    exact_mod_cast (ncard_pos hfinit).mpr hpos
  have hroot : (0 : ℝ) < (n : ℝ) ^ (1/3 : ℝ) := by positivity
  have hlt : (n : ℝ) ^ (1/3 : ℝ) < ((n+1 : ℕ) : ℝ) ^ (1/3 : ℝ) := by
    apply Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.lt_succ_self n) (by norm_num)
  unfold Partial.density
  rw [hset]
  exact div_lt_div_of_pos_left hnum hroot hlt

/-- An eventually nondecreasing B₃ normalized density is possible only when
no positive integer belongs to the set. -/
theorem subset_zero_of_eventually_monotone (A : Set ℕ) (hA : NtupleCondition A 3)
    (hmono : ∃ k : ℕ, MonotoneOn (Partial.density A) (Ici k)) : A ⊆ {0} := by
  obtain ⟨k, hk⟩ := hmono
  intro a ha
  simp only [mem_singleton_iff]
  by_contra ha0
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
  let M := max k a
  have hkM : k ≤ M := le_max_left k a
  have haM : a ≤ M := le_max_right k a
  have hM1 : 1 ≤ M := ha1.trans haM
  -- After a positive element appears, a gap would strictly decrease density.
  have hnext (n : ℕ) (hn : M ≤ n) : n + 1 ∈ A := by
    by_contra hgap
    have hn1 : 1 ≤ n := hM1.trans hn
    have hcount : (A ∩ Icc 1 n).Nonempty := ⟨a, ha, ha1, haM.trans hn⟩
    have hdec := density_decreases_at_gap A n hn1 hcount hgap
    have hinc := hk (show n ∈ Ici k from hkM.trans hn)
      (show n + 1 ∈ Ici k from by simp; omega) (Nat.le_succ n)
    exact (not_lt_of_ge hinc) hdec
  let x := M + 1
  have hx : x ∈ A := by dsimp [x]; exact hnext M le_rfl
  have hx1 : x + 1 ∈ A := by dsimp [x]; exact hnext (M + 1) (by omega)
  have hx2 : x + 2 ∈ A := by
    have hh := hnext (M + 2) (by omega)
    have he : M + 2 + 1 = x + 2 := by dsimp [x]
    simpa only [he] using hh
  -- Three consecutive elements violate the B₂ consequence of B₃.
  have heq : ({x, x + 2} : Multiset ℕ) = {x + 1, x + 1} := by
    apply Partial.B3_implies_B2 A hA
    · intro z hz
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hx2
    · intro z hz
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact hx1
    · simp
    · simp
    · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      omega
  have hx_mem : x ∈ ({x + 1, x + 1} : Multiset ℕ) := by
    rw [← heq]
    simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx_mem
  omega

/-- A set supported at zero has identically zero normalized density. -/
theorem density_eq_zero_of_subset_zero (A : Set ℕ) (hsub : A ⊆ {0}) (n : ℕ) :
    Partial.density A n = 0 := by
  have hset : A ∩ Icc 1 n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx0 : x = 0 := by simpa only [mem_singleton_iff] using hsub hx.1
    have hx1 : 1 ≤ x := hx.2.1
    omega
  simp [Partial.density, hset]

/-- For B₃ sets, the eventually monotone case is exactly support at zero. -/
theorem eventually_monotone_iff_subset_zero (A : Set ℕ) (hA : NtupleCondition A 3) :
    (∃ k : ℕ, MonotoneOn (Partial.density A) (Ici k)) ↔ A ⊆ {0} := by
  refine ⟨subset_zero_of_eventually_monotone A hA, ?_⟩
  intro hsub
  refine ⟨0, ?_⟩
  intro i hi j hj hij
  simp only [density_eq_zero_of_subset_zero A hsub]
  exact le_rfl

/-- Eventual antitonicity forces finiteness for any set, without a B₃ hypothesis. -/
theorem finite_of_eventually_antitone (A : Set ℕ)
    (hanti : ∃ k : ℕ, AntitoneOn (Partial.density A) (Ici k)) : A.Finite := by
  obtain ⟨k, hk⟩ := hanti
  apply (finite_Iic (max k 1)).subset
  intro n hn
  change n ≤ max k 1
  by_contra hnn
  have hnlarge : max k 1 < n := by omega
  let m := n - 1
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hmk : k ≤ m := by dsimp [m]; omega
  have hsucc : m + 1 = n := by dsimp [m]; omega
  have hmA : m + 1 ∈ A := by simpa [hsucc] using hn
  -- Every sufficiently late member would create an upward jump.
  have hinc := density_increases_at_member A m hm1 hmA
  have hdec := hk (show m ∈ Ici k from hmk)
    (show m + 1 ∈ Ici k from by simp; omega) (Nat.le_succ m)
  exact (not_lt_of_ge hdec) hinc

/-- Every finite set has an eventually antitone normalized density. -/
theorem eventually_antitone_of_finite (A : Set ℕ) (hfin : A.Finite) :
    ∃ k : ℕ, AntitoneOn (Partial.density A) (Ici k) := by
  obtain ⟨K, hK⟩ := hfin.bddAbove
  refine ⟨max K 1, ?_⟩
  intro i hi j hj hij
  have hKi : K ≤ i := (le_max_left K 1).trans hi
  have hKj : K ≤ j := (le_max_left K 1).trans hj
  have hbound (n : ℕ) (hn : K ≤ n) : A ∩ Icc 1 n = A ∩ Ici 1 := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨hxA, hxlo, hxhi⟩
      exact ⟨hxA, hxlo⟩
    · rintro ⟨hxA, hxlo⟩
      exact ⟨hxA, hxlo, (hK hxA).trans hn⟩
  have hi1 : 1 ≤ i := (le_max_right K 1).trans hi
  have hroot_pos : 0 < (i : ℝ) ^ (1/3 : ℝ) := by positivity
  have hroot_le : (i : ℝ) ^ (1/3 : ℝ) ≤ (j : ℝ) ^ (1/3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hij) (by norm_num)
  unfold Partial.density
  rw [hbound i hKi, hbound j hKj]
  exact div_le_div_of_nonneg_left (by positivity) hroot_pos hroot_le

/-- Eventual antitonicity is exactly finiteness, without any B₃ hypothesis. -/
theorem eventually_antitone_iff_finite (A : Set ℕ) :
    (∃ k : ℕ, AntitoneOn (Partial.density A) (Ici k)) ↔ A.Finite :=
  ⟨finite_of_eventually_antitone A, eventually_antitone_of_finite A⟩

/-- The normalized counting function of every finite set tends to zero. -/
theorem density_tendsto_zero_of_finite (A : Set ℕ) (hfin : A.Finite) :
    Tendsto (Partial.density A) atTop (𝓝 0) := by
  have hroot : Tendsto (fun n : ℕ => (n : ℝ) ^ (1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (y := (1/3 : ℝ)) (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun n : ℕ => (A.ncard : ℝ) / (n : ℝ) ^ (1/3 : ℝ))
      atTop (𝓝 0) := hroot.const_div_atTop _
  apply squeeze_zero (Partial.density_nonneg A) _ hupper
  intro n
  unfold Partial.density
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast ncard_le_ncard (show A ∩ Icc 1 n ⊆ A from inter_subset_left) hfin

/-- This is valid without any B₃ assumption. -/
theorem density_tendsto_zero_of_eventually_antitone (A : Set ℕ)
    (hanti : ∃ k : ℕ, AntitoneOn (Partial.density A) (Ici k)) :
    Tendsto (Partial.density A) atTop (𝓝 0) :=
  density_tendsto_zero_of_finite A (finite_of_eventually_antitone A hanti)

/-- For B₃ sets, either eventual direction is equivalent to finiteness. -/
theorem eventually_monotone_or_antitone_iff_finite (A : Set ℕ)
    (hA : NtupleCondition A 3) :
    ((∃ k : ℕ, MonotoneOn (Partial.density A) (Ici k)) ∨
      (∃ k : ℕ, AntitoneOn (Partial.density A) (Ici k))) ↔ A.Finite := by
  constructor
  · rintro (hm | ha)
    · exact (finite_singleton 0).subset (subset_zero_of_eventually_monotone A hA hm)
    · exact finite_of_eventually_antitone A ha
  · intro hfin
    exact Or.inr (eventually_antitone_of_finite A hfin)

/-- In the nondecreasing B₃ case, the density vanishes at every index. -/
theorem density_eq_zero_of_eventually_monotone (A : Set ℕ) (hA : NtupleCondition A 3)
    (hmono : ∃ k : ℕ, MonotoneOn (Partial.density A) (Ici k)) :
    Partial.density A = fun _ => 0 := by
  funext n
  exact density_eq_zero_of_subset_zero A (subset_zero_of_eventually_monotone A hA hmono) n

/-- An eventually nondecreasing B₃ normalized density converges to zero. -/
theorem density_tendsto_zero_of_eventually_monotone (A : Set ℕ)
    (hA : NtupleCondition A 3)
    (hmono : ∃ k : ℕ, MonotoneOn (Partial.density A) (Ici k)) :
    Tendsto (Partial.density A) atTop (𝓝 0) := by
  rw [density_eq_zero_of_eventually_monotone A hA hmono]
  exact tendsto_const_nhds

/-- Either eventual direction yields convergence to zero for a B₃ set. -/
theorem density_tendsto_zero_of_eventually_monotone_or_antitone (A : Set ℕ)
    (hA : NtupleCondition A 3)
    (h : (∃ k : ℕ, MonotoneOn (Partial.density A) (Ici k)) ∨
      (∃ k : ℕ, AntitoneOn (Partial.density A) (Ici k))) :
    Tendsto (Partial.density A) atTop (𝓝 0) := by
  rcases h with hm | ha
  · exact density_tendsto_zero_of_eventually_monotone A hA hm
  · exact density_tendsto_zero_of_eventually_antitone A ha

/-- An eventually nondecreasing B₃ normalized density has lower limit zero. -/
theorem density_liminf_eq_zero_of_eventually_monotone (A : Set ℕ)
    (hA : NtupleCondition A 3)
    (hmono : ∃ k : ℕ, MonotoneOn (Partial.density A) (Ici k)) :
    atTop.liminf (Partial.density A) = 0 :=
  (density_tendsto_zero_of_eventually_monotone A hA hmono).liminf_eq

/-- An eventually nonincreasing normalized density has lower limit zero for any set. -/
theorem density_liminf_eq_zero_of_eventually_antitone (A : Set ℕ)
    (hanti : ∃ k : ℕ, AntitoneOn (Partial.density A) (Ici k)) :
    atTop.liminf (Partial.density A) = 0 :=
  (density_tendsto_zero_of_eventually_antitone A hanti).liminf_eq

/-- The requested B₃ liminf conclusion in either eventual monotonicity direction. -/
theorem density_liminf_eq_zero_of_eventually_monotone_or_antitone (A : Set ℕ)
    (hA : NtupleCondition A 3)
    (h : (∃ k : ℕ, MonotoneOn (Partial.density A) (Ici k)) ∨
      (∃ k : ℕ, AntitoneOn (Partial.density A) (Ici k))) :
    atTop.liminf (Partial.density A) = 0 :=
  (density_tendsto_zero_of_eventually_monotone_or_antitone A hA h).liminf_eq

/-- A stepwise formulation of eventual monotonicity also gives convergence. -/
theorem density_tendsto_zero_of_eventually_succ_comparison (A : Set ℕ)
    (hA : NtupleCondition A 3)
    (h : (∀ᶠ n in atTop, Partial.density A n ≤ Partial.density A (n + 1)) ∨
      (∀ᶠ n in atTop, Partial.density A (n + 1) ≤ Partial.density A n)) :
    Tendsto (Partial.density A) atTop (𝓝 0) := by
  apply density_tendsto_zero_of_eventually_monotone_or_antitone A hA
  rcases h with hm | ha
  · obtain ⟨k, hk⟩ := eventually_atTop.mp hm
    exact Or.inl ⟨k, monotoneOn_nat_Ici_of_le_succ hk⟩
  · obtain ⟨k, hk⟩ := eventually_atTop.mp ha
    exact Or.inr ⟨k, antitoneOn_nat_Ici_of_succ_le hk⟩

/-- The liminf version of the eventual adjacent-comparison formulation. -/
theorem density_liminf_eq_zero_of_eventually_succ_comparison (A : Set ℕ)
    (hA : NtupleCondition A 3)
    (h : (∀ᶠ n in atTop, Partial.density A n ≤ Partial.density A (n + 1)) ∨
      (∀ᶠ n in atTop, Partial.density A (n + 1) ≤ Partial.density A n)) :
    atTop.liminf (Partial.density A) = 0 :=
  (density_tendsto_zero_of_eventually_succ_comparison A hA h).liminf_eq

/-- Every infinite B₃ normalized density has arbitrarily late strict rises
and arbitrarily late strict falls.  This concerns adjacent indices only and
makes no claim that the liminf and limsup are distinct. -/
theorem density_frequently_increases_and_decreases (A : Set ℕ)
    (hA : NtupleCondition A 3) (hinf : A.Infinite) :
    (∃ᶠ n in atTop, Partial.density A n < Partial.density A (n + 1)) ∧
      (∃ᶠ n in atTop, Partial.density A (n + 1) < Partial.density A n) := by
  have hnot_antitone : ¬ ∀ᶠ n in atTop,
      Partial.density A (n + 1) ≤ Partial.density A n := by
    intro h
    obtain ⟨k, hk⟩ := eventually_atTop.mp h
    exact hinf (finite_of_eventually_antitone A ⟨k, antitoneOn_nat_Ici_of_succ_le hk⟩)
  have hnot_monotone : ¬ ∀ᶠ n in atTop,
      Partial.density A n ≤ Partial.density A (n + 1) := by
    intro h
    obtain ⟨k, hk⟩ := eventually_atTop.mp h
    have hsub := subset_zero_of_eventually_monotone A hA
      ⟨k, monotoneOn_nat_Ici_of_le_succ hk⟩
    exact hinf ((finite_singleton 0).subset hsub)
  constructor
  · simpa only [not_le] using Filter.not_eventually.mp hnot_antitone
  · simpa only [not_le] using Filter.not_eventually.mp hnot_monotone

/-- The strict-rise/fall result has an explicit infinite B₃ instance. -/
theorem powers4_frequently_increases_and_decreases :
    (∃ᶠ n in atTop, Partial.density Partial.powers4 n <
      Partial.density Partial.powers4 (n + 1)) ∧
    (∃ᶠ n in atTop, Partial.density Partial.powers4 (n + 1) <
      Partial.density Partial.powers4 n) :=
  density_frequently_increases_and_decreases Partial.powers4
    Partial.powers4_B3 Partial.powers4_infinite

/-- The singleton `{1}` is B₃ and eventually antitone, but not eventually
monotone. -/
theorem singleton_one_example :
    NtupleCondition ({1} : Set ℕ) 3 ∧
      (∃ k : ℕ, AntitoneOn (Partial.density ({1} : Set ℕ)) (Ici k)) ∧
      (¬ ∃ k : ℕ, MonotoneOn (Partial.density ({1} : Set ℕ)) (Ici k)) ∧
      atTop.liminf (Partial.density ({1} : Set ℕ)) = 0 := by
  have hB3 : NtupleCondition ({1} : Set ℕ) 3 := by
    apply Partial.separated_B3
    · intro x hx
      simp only [mem_singleton_iff] at hx
      omega
    · intro x hx y hy hxy
      simp only [mem_singleton_iff] at hx hy
      omega
  have hanti : ∃ k : ℕ, AntitoneOn (Partial.density ({1} : Set ℕ)) (Ici k) :=
    eventually_antitone_of_finite _ (finite_singleton 1)
  have hnot : ¬ ∃ k : ℕ, MonotoneOn (Partial.density ({1} : Set ℕ)) (Ici k) := by
    intro hmono
    have hsub := subset_zero_of_eventually_monotone ({1} : Set ℕ) hB3 hmono
    have h : (1 : ℕ) ∈ ({0} : Set ℕ) := hsub (by simp)
    simp at h
  exact ⟨hB3, hanti, hnot, density_liminf_eq_zero_of_eventually_antitone _ hanti⟩

/- Kernel-axiom audit for every declaration in this file. -/
#print axioms density_increases_at_member
#print axioms density_decreases_at_gap
#print axioms subset_zero_of_eventually_monotone
#print axioms density_eq_zero_of_subset_zero
#print axioms eventually_monotone_iff_subset_zero
#print axioms finite_of_eventually_antitone
#print axioms eventually_antitone_of_finite
#print axioms eventually_antitone_iff_finite
#print axioms density_tendsto_zero_of_finite
#print axioms density_tendsto_zero_of_eventually_antitone
#print axioms eventually_monotone_or_antitone_iff_finite
#print axioms density_eq_zero_of_eventually_monotone
#print axioms density_tendsto_zero_of_eventually_monotone
#print axioms density_tendsto_zero_of_eventually_monotone_or_antitone
#print axioms density_liminf_eq_zero_of_eventually_monotone
#print axioms density_liminf_eq_zero_of_eventually_antitone
#print axioms density_liminf_eq_zero_of_eventually_monotone_or_antitone
#print axioms density_tendsto_zero_of_eventually_succ_comparison
#print axioms density_liminf_eq_zero_of_eventually_succ_comparison
#print axioms density_frequently_increases_and_decreases
#print axioms powers4_frequently_increases_and_decreases
#print axioms singleton_one_example

end Erdos41.MonotonePartial
