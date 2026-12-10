import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Splitting a permutation orbit at two visits to the same vertex

Darts are the elements of a finite type `α`. In a tour permutation `σ`, the
endpoints of dart `x` are labelled `tail x` and `tail (σ x)`. Left multiplication
by `Equiv.swap i j` switches the two arrivals at `i` and `j`.

`cycleCount` counts *all* orbits, including fixed darts. `descents` counts the
strict descents from a dart's label to the label two steps later.
The main results are `exists_orbitwise_injective` (all permutations) and
`exists_orbitwise_injective_loopless` (using mathlib's nontrivial cycle factors).
-/

namespace Erdos184.OrbitSplit

open Equiv Equiv.Perm

variable {α β : Type*}

/-- The type of orbits, including singleton orbits. -/
abbrev Orbit (σ : Perm α) := Quotient (SameCycle.setoid σ)

/-- The orbit containing a given dart. -/
def orbit (σ : Perm α) (x : α) : Orbit σ := Quotient.mk _ x

@[simp] theorem orbit_eq_iff {σ : Perm α} {x y : α} :
    orbit σ x = orbit σ y ↔ σ.SameCycle x y := Quotient.eq

@[simp] theorem orbit_apply (σ : Perm α) (x : α) : orbit σ (σ x) = orbit σ x :=
  orbit_eq_iff.mpr (SameCycle.refl σ x).apply_left

/-- Total number of cycles, with each fixed dart contributing one. -/
noncomputable def cycleCount (σ : Perm α) : ℕ := Nat.card (Orbit σ)

theorem cycleCount_le_card [Fintype α] (σ : Perm α) : cycleCount σ ≤ Fintype.card α := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (orbit σ) Quotient.mk_surjective

/-- A surjective naming of the orbits can be used to compute their number. -/
private theorem cycleCount_eq_of_names (σ : Perm α) (name : α → β)
    (h : ∀ x y, σ.SameCycle x y ↔ name x = name y) (hs : Function.Surjective name) :
    cycleCount σ = Nat.card β := by
  let f : Orbit σ → β := Quotient.lift name fun x y hxy => (h x y).mp hxy
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro q r
    induction q, r using Quotient.inductionOn₂ with
    | _ x y => exact fun e => Quotient.sound ((h x y).mpr e)
  · intro b
    obtain ⟨x, rfl⟩ := hs b
    exact ⟨orbit σ x, rfl⟩

private theorem closed_on_cycle [Finite α] (σ : Perm α) {P : α → Prop} {x y : α}
    (hstep : ∀ a, P a → P (σ a)) (hx : P x) (hxy : σ.SameCycle x y) : P y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => simpa using hx
  | succ n ih => simpa only [pow_succ', mul_apply] using hstep _ ih

private theorem eq_on_cycle [Finite α] (σ : Perm α) {f : α → β} (hstep : ∀ a, f (σ a) = f a)
    {x y : α} (hxy : σ.SameCycle x y) : f x = f y :=
  closed_on_cycle σ (P := fun a => f x = f a) (fun a ha => ha.trans (hstep a).symm) rfl hxy

section Split

variable [DecidableEq α]

/-- Switch the arrivals at `i` and `j`. Products of permutations act right-to-left. -/
abbrev splitAt (σ : Perm α) (i j : α) : Perm α := swap i j * σ

@[simp] theorem splitAt_self (σ : Perm α) (i : α) : splitAt σ i i = σ := by
  rw [splitAt, swap_self]
  exact one_mul σ

variable [Fintype α]

/-- A split within an orbit never joins different old orbits. -/
theorem sameCycle_of_split {σ : Perm α} {i j x y : α} (h : σ.SameCycle i j)
    (hxy : (splitAt σ i j).SameCycle x y) : σ.SameCycle x y := by
  apply orbit_eq_iff.mp
  apply eq_on_cycle _ (f := orbit σ) _ hxy
  intro a
  rw [mul_apply, apply_swap_eq_self (orbit_eq_iff.mpr h), orbit_apply]

/-- The two marked darts end up in different cycles. The initial segment from
`i` up to, but not including, the first `j` closes on itself after the swap. -/
theorem not_sameCycle_split {σ : Perm α} {i j : α} (hne : i ≠ j) (h : σ.SameCycle i j) :
    ¬ (splitAt σ i j).SameCycle i j := by
  classical
  let k := Nat.find h.exists_nat_pow_eq
  have hk : (σ ^ k) i = j := Nat.find_spec h.exists_nat_pow_eq
  have hbefore (m : ℕ) (hm : m < k) : (σ ^ m) i ≠ j :=
    Nat.find_min h.exists_nat_pow_eq hm
  have hkpos : 0 < k := by
    by_contra! he
    exact hne (by simpa [Nat.eq_zero_of_le_zero he] using hk)
  have hnoreturn (m : ℕ) (hm : 0 < m) (hmk : m < k) : (σ ^ m) i ≠ i := by
    intro he
    apply hbefore (k - m) (by omega)
    calc (σ ^ (k - m)) i = (σ ^ (k - m)) ((σ ^ m) i) := by rw [he]
      _ = (σ ^ k) i := by rw [← mul_apply, ← pow_add, Nat.sub_add_cancel hmk.le]
      _ = j := hk
  let P (x : α) := ∃ m < k, (σ ^ m) i = x
  have hi : P i := ⟨0, hkpos, rfl⟩
  have hstep : ∀ x, P x → P (splitAt σ i j x) := by
    rintro _ ⟨m, hm, rfl⟩
    rw [mul_apply, ← mul_apply σ, ← pow_succ']
    rcases (Nat.succ_le_of_lt hm).eq_or_lt with he | he
    · rw [show m + 1 = k from he, hk, swap_apply_right]
      exact hi
    · rw [swap_apply_of_ne_of_ne (hnoreturn _ (by omega) he) (hbefore _ he)]
      exact ⟨m + 1, he, rfl⟩
  intro hτ
  obtain ⟨m, hm, he⟩ := closed_on_cycle _ hstep hi hτ
  exact hbefore m hm he

/-- Away from the *new* orbit of `j`, being in the same old orbit is sufficient
for being in the same new one. This and `sameCycle_of_split` describe all
unchanged orbits as well as the pieces of the cut orbit. -/
theorem sameCycle_split_of_avoid {σ : Perm α} {i j x y : α}
    (hx : ¬ (splitAt σ i j).SameCycle x j) (hy : ¬ (splitAt σ i j).SameCycle y j)
    (hxy : σ.SameCycle x y) : (splitAt σ i j).SameCycle x y := by
  classical
  let τ := splitAt σ i j
  -- Identify the two marked new classes. The resulting name is invariant under σ.
  let merge (q : Orbit τ) := if q = orbit τ j then orbit τ i else q
  let f (a : α) := merge (orbit τ a)
  have hij : f i = f j := by simp only [f, merge, ite_self, if_pos rfl]
  have hτ (a : α) : f (τ a) = f a := congrArg merge (orbit_apply τ a)
  have hσ (a : α) : f (σ a) = f a :=
    (apply_swap_eq_self hij (σ a)).symm.trans (hτ a)
  have he := eq_on_cycle σ hσ hxy
  apply orbit_eq_iff.mp
  have hx' : orbit τ x ≠ orbit τ j := fun e => hx (orbit_eq_iff.mp e)
  have hy' : orbit τ y ≠ orbit τ j := fun e => hy (orbit_eq_iff.mp e)
  simpa only [f, merge, if_neg hx', if_neg hy'] using he

/-- Outside the affected old orbit the orbit relation does not change. -/
theorem sameCycle_split_iff_of_outside {σ : Perm α} {i j x y : α}
    (h : σ.SameCycle i j) (hx : ¬ σ.SameCycle i x) :
    (splitAt σ i j).SameCycle x y ↔ σ.SameCycle x y := by
  refine ⟨sameCycle_of_split h, fun hxy => sameCycle_split_of_avoid ?_ ?_ hxy⟩
  · intro he
    exact hx (h.trans (sameCycle_of_split h he).symm)
  · intro he
    exact hx ((h.trans (sameCycle_of_split h he).symm).trans hxy.symm)

/-- The affected old cycle is exactly the union of the two new ones. These are
separate when `i ≠ j`, by `not_sameCycle_split`. -/
theorem sameCycle_split_iff_or {σ : Perm α} {i j x : α} (h : σ.SameCycle i j) :
    σ.SameCycle i x ↔ (splitAt σ i j).SameCycle i x ∨ (splitAt σ i j).SameCycle j x := by
  constructor
  · intro hx
    by_cases he : (splitAt σ i j).SameCycle j x
    · exact Or.inr he
    by_cases hij : i = j
    · subst j
      exact Or.inl (by simpa only [splitAt_self] using hx)
    exact Or.inl (sameCycle_split_of_avoid (not_sameCycle_split hij h) (fun e => he e.symm) hx)
  · rintro (hx | hx)
    · exact sameCycle_of_split h hx
    · exact h.trans (sameCycle_of_split h hx)

/-- A transposition of two distinct arrivals in one orbit increases the number
of orbits by exactly one. In particular this also counts a newly fixed dart. -/
theorem cycleCount_split {σ : Perm α} {i j : α} (hne : i ≠ j) (h : σ.SameCycle i j) :
    cycleCount (splitAt σ i j) = cycleCount σ + 1 := by
  classical
  let τ := splitAt σ i j
  have hsep : ¬ τ.SameCycle i j := not_sameCycle_split hne h
  -- Retain the old orbit name except on the new class of `j`, whose name is `none`.
  let name (x : α) : Option (Orbit σ) := if τ.SameCycle x j then none else some (orbit σ x)
  have hclass (x y : α) : τ.SameCycle x y ↔ name x = name y := by
    by_cases hx : τ.SameCycle x j <;> by_cases hy : τ.SameCycle y j
    · simp [name, hx, hy, hx.trans hy.symm]
    · simp [name, hx, hy, show ¬ τ.SameCycle x y from fun e => hy (e.symm.trans hx)]
    · simp [name, hx, hy, show ¬ τ.SameCycle x y from fun e => hx (e.trans hy)]
    · simpa only [name, if_neg hx, if_neg hy, Option.some.injEq, orbit_eq_iff] using
        (Iff.intro (sameCycle_of_split h) (sameCycle_split_of_avoid hx hy))
  have hsurj : Function.Surjective name := by
    rintro (_ | q)
    · exact ⟨j, if_pos (SameCycle.refl τ j)⟩
    · induction q using Quotient.inductionOn with
      | _ x =>
        by_cases hx : τ.SameCycle x j
        · refine ⟨i, ?_⟩
          have he := h.trans (sameCycle_of_split h hx).symm
          change name i = some (orbit σ x)
          rw [show name i = some (orbit σ i) from if_neg hsep, orbit_eq_iff.mpr he]
        · exact ⟨x, if_neg hx⟩
  exact (cycleCount_eq_of_names τ name hclass hsurj).trans Finite.card_option

end Split

section Factors

variable [Fintype α] [DecidableEq α]

/-- Mathlib's cycle factors omit all fixed points. Here is the exact correction
term for passing between the two counting conventions. -/
theorem cycleCount_eq_factors_add_fixed (σ : Perm α) :
    cycleCount σ = σ.cycleFactorsFinset.card + (Finset.univ.filter fun x => σ x = x).card := by
  let name (x : α) : σ.cycleFactorsFinset ⊕ {a // σ a = a} :=
    if hx : σ x = x then .inr ⟨x, hx⟩
    else .inl ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx)⟩
  have hclass (x y : α) : σ.SameCycle x y ↔ name x = name y := by
    by_cases hx : σ x = x <;> by_cases hy : σ y = y
    · simpa [name, hx, hy] using (Iff.intro (fun h => SameCycle.eq_of_left h hx)
        (fun e => Eq.sameCycle e σ) : σ.SameCycle x y ↔ x = y)
    · simp [name, hx, hy, show ¬ σ.SameCycle x y from fun h => hy (h.apply_eq_self_iff.mp hx)]
    · simp [name, hx, hy, show ¬ σ.SameCycle x y from fun h => hx (h.apply_eq_self_iff.mpr hy)]
    · simpa [name, hx, hy] using
        (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr hx) (mem_support.mpr hy))
  have hsurj : Function.Surjective name := by
    rintro (⟨c, hc⟩ | ⟨x, hx⟩)
    · obtain ⟨x, hx, _⟩ := (mem_cycleFactorsFinset_iff.mp hc).1
      have hm : x ∈ c.support := mem_support.mpr hx
      have hm' : σ x ≠ x := mem_support.mp (mem_cycleFactorsFinset_support_le hc hm)
      exact ⟨x, by simp [name, hm', ← cycle_is_cycleOf hm hc]⟩
    · exact ⟨x, by simp [name, hx]⟩
  rw [cycleCount_eq_of_names σ name hclass hsurj, Nat.card_sum]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- For a permutation without fixed darts, mathlib's factor count needs no correction. -/
theorem cycleCount_eq_factors {σ : Perm α} (h : ∀ x, σ x ≠ x) :
    cycleCount σ = σ.cycleFactorsFinset.card := by
  rw [cycleCount_eq_factors_add_fixed]
  simp [h]

end Factors

section Descents

/-- If the two visits have equal labels, every dart keeps its original head label. -/
theorem tail_splitAt [DecidableEq α] (tail : α → β) (σ : Perm α) {i j : α}
    (h : tail i = tail j) (x : α) : tail (splitAt σ i j x) = tail (σ x) :=
  apply_swap_eq_self h (σ x)

variable [Fintype α] [LinearOrder β]

/-- Darts whose label strictly decreases on looking two steps ahead. -/
def descentSet (tail : α → β) (σ : Perm α) : Finset α :=
  Finset.univ.filter fun x => tail (σ (σ x)) < tail x

@[simp] theorem mem_descentSet {tail : α → β} {σ : Perm α} {x : α} :
    x ∈ descentSet tail σ ↔ tail (σ (σ x)) < tail x := by simp [descentSet]

/-- Number of skip-one descents; a comparison of equal labels never contributes. -/
def descents (tail : α → β) (σ : Perm α) : ℕ := (descentSet tail σ).card

variable [DecidableEq α]

/-- If the old target label after `i` is at most that after `j`, the only possible
*new* descent is at the old predecessor of `j`. -/
theorem descentSet_split_subset {tail : α → β} {σ : Perm α} {i j : α}
    (h : tail i = tail j) (hle : tail (σ i) ≤ tail (σ j)) :
    descentSet tail (splitAt σ i j) ⊆ insert (σ.symm j) (descentSet tail σ) := by
  intro x hx
  have hx' := mem_descentSet.mp hx
  rw [tail_splitAt tail σ h] at hx'
  by_cases hj : σ x = j
  · exact Finset.mem_insert.mpr (Or.inl (σ.eq_symm_apply.mpr hj))
  apply Finset.mem_insert_of_mem
  apply mem_descentSet.mpr
  by_cases hi : σ x = i
  · rw [mul_apply, hi, swap_apply_left] at hx'
    rw [hi]
    exact hle.trans_lt hx'
  · rwa [mul_apply, swap_apply_of_ne_of_ne hi hj] at hx'

/-- A same-label swap creates at most one additional skip-one descent, regardless
of whether the two darts were in the same orbit. -/
theorem descents_split_le {tail : α → β} {σ : Perm α} {i j : α} (h : tail i = tail j) :
    descents tail (splitAt σ i j) ≤ descents tail σ + 1 := by
  rcases le_total (tail (σ i)) (tail (σ j)) with hle | hle
  · exact (Finset.card_le_card (descentSet_split_subset h hle)).trans (Finset.card_insert_le _ _)
  · rw [splitAt, swap_comm i j]
    exact (Finset.card_le_card (descentSet_split_subset h.symm hle)).trans (Finset.card_insert_le _ _)

/-- The at-most-one extra descent is paid for by the one extra cycle. -/
theorem potential_split_le {tail : α → β} {σ : Perm α} {i j : α}
    (hne : i ≠ j) (hc : σ.SameCycle i j) (h : tail i = tail j) :
    (descents tail (splitAt σ i j) : ℤ) - cycleCount (splitAt σ i j) ≤
      (descents tail σ : ℤ) - cycleCount σ := by
  have hd := descents_split_le (σ := σ) h
  rw [cycleCount_split hne hc]
  omega

end Descents

section Refinement

/-- No label repeats within an orbit. Labels may repeat in different orbits. -/
def OrbitInjective (tail : α → β) (σ : Perm α) : Prop :=
  ∀ ⦃x y⦄, σ.SameCycle x y → tail x = tail y → x = y

theorem orbitInjective_iff_injOn {tail : α → β} {σ : Perm α} :
    OrbitInjective tail σ ↔ ∀ x, Set.InjOn tail {y | σ.SameCycle x y} := by
  constructor
  · intro h x a ha b hb he
    exact h ((show σ.SameCycle x a from ha).symm.trans hb) he
  · intro h x y hxy he
    exact h x (SameCycle.refl σ x) hxy he

/-- A convenient form of orbitwise injectivity for working with mathlib's factors. -/
theorem OrbitInjective.injOn_factor [Fintype α] [DecidableEq α] {tail : α → β} {σ c : Perm α}
    (hinj : OrbitInjective tail σ) (hc : c ∈ σ.cycleFactorsFinset) :
    Set.InjOn tail (c.support : Set α) :=
  fun _ hx _ hy => hinj ((isCycleOn_support_of_mem_cycleFactorsFinset hc).2 hx hy)

/-- Distinct endpoint labels exclude a fixed dart. -/
theorem no_fixed_of_loopless {tail : α → β} {σ : Perm α}
    (h : ∀ x, tail x ≠ tail (σ x)) (x : α) : σ x ≠ x :=
  fun he => h x (congrArg tail he).symm

/-- A same-label split in a loopless tour increases the number of *nontrivial*
cycle factors by one as well. Endpoints stay unchanged, so no fixed dart appears. -/
theorem cycleFactorsFinset_card_split [Fintype α] [DecidableEq α]
    {tail : α → β} {σ : Perm α} {i j : α} (hloop : ∀ x, tail x ≠ tail (σ x))
    (hne : i ≠ j) (hc : σ.SameCycle i j) (h : tail i = tail j) :
    (splitAt σ i j).cycleFactorsFinset.card = σ.cycleFactorsFinset.card + 1 := by
  have hτ (x : α) : tail x ≠ tail (splitAt σ i j x) := by
    rw [tail_splitAt tail σ h]
    exact hloop x
  simpa only [cycleCount_eq_factors (no_fixed_of_loopless hloop),
    cycleCount_eq_factors (no_fixed_of_loopless hτ)] using cycleCount_split hne hc

variable [Fintype α] [LinearOrder β]

/-- Split at repeated labels until every orbit is label-injective. The endpoint
of each dart is preserved, each new orbit lies inside an old one, and the
signed potential `descents - cycleCount` never increases. The subtraction is
in `ℤ`, not truncated subtraction in `ℕ`. No looplessness hypothesis is needed. -/
theorem exists_orbitwise_injective (tail : α → β) (σ : Perm α) :
    ∃ τ : Perm α,
      (∀ x, tail (τ x) = tail (σ x)) ∧
      (∀ ⦃x y⦄, τ.SameCycle x y → σ.SameCycle x y) ∧
      OrbitInjective tail τ ∧ cycleCount σ ≤ cycleCount τ ∧
      (descents tail τ : ℤ) - cycleCount τ ≤ (descents tail σ : ℤ) - cycleCount σ := by
  classical
  by_cases good : OrbitInjective tail σ
  · exact ⟨σ, fun _ => rfl, fun _ _ h => h, good, le_rfl, le_rfl⟩
  unfold OrbitInjective at good
  push Not at good
  obtain ⟨i, j, hcycle, heq, hne⟩ := good
  let σ' := splitAt σ i j
  have hc : cycleCount σ' = cycleCount σ + 1 := cycleCount_split hne hcycle
  obtain ⟨τ, hend, href, hinj, hcount, hpot⟩ := exists_orbitwise_injective tail σ'
  exact ⟨τ, fun x => (hend x).trans (tail_splitAt tail σ heq x),
    fun _ _ h => sameCycle_of_split hcycle (href h), hinj, by omega,
    hpot.trans (potential_split_le hne hcycle heq)⟩
termination_by Fintype.card α - cycleCount σ
decreasing_by
  change Fintype.card α - cycleCount σ' < Fintype.card α - cycleCount σ
  have := cycleCount_le_card σ'
  omega

/-- Loopless version in terms of `cycleFactorsFinset`, with no fixed-point
correction. Applies in particular to `tail : α → Fin n`, for any `n`. -/
theorem exists_orbitwise_injective_loopless [DecidableEq α] (tail : α → β) (σ : Perm α)
    (h : ∀ x, tail x ≠ tail (σ x)) :
    ∃ τ : Perm α,
      (∀ x, tail (τ x) = tail (σ x)) ∧ (∀ x, tail x ≠ tail (τ x)) ∧
      (∀ ⦃x y⦄, τ.SameCycle x y → σ.SameCycle x y) ∧ OrbitInjective tail τ ∧
      σ.cycleFactorsFinset.card ≤ τ.cycleFactorsFinset.card ∧
      (descents tail τ : ℤ) - τ.cycleFactorsFinset.card ≤
        (descents tail σ : ℤ) - σ.cycleFactorsFinset.card := by
  obtain ⟨τ, hend, href, hinj, hcount, hpot⟩ := exists_orbitwise_injective tail σ
  have hτ (x : α) : tail x ≠ tail (τ x) := fun he => h x (he.trans (hend x))
  rw [cycleCount_eq_factors (no_fixed_of_loopless h),
    cycleCount_eq_factors (no_fixed_of_loopless hτ)] at hcount hpot
  exact ⟨τ, hend, hτ, href, hinj, hcount, hpot⟩

end Refinement

end Erdos184.OrbitSplit
