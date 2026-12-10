import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra

/-!
# Splitting circuits in a permutation of edge labels

The orbits of the successor permutation are the circuits.  We count *all* orbits,
including singleton orbits.  A step costs one if its key does not strictly increase.
Swapping the successors of two labels on one circuit splits it into two and cannot
increase `weight - cycleCount`.  Thus the final number of circuits with weight at least two
is at most the initial excess.  For directed edge labels, `exists_vertexSimple_circuits`
preserves endpoint compatibility and every key's excess bound.
-/

namespace Erdos184.Circuit

open Equiv Finset
open scoped BigOperators

variable {α : Type*}

/-- Cost of a transition; equal keys also cost one. -/
def cost (φ : α → ℕ) (x y : α) : ℕ := if φ y ≤ φ x then 1 else 0

/-- Total number of non-increasing transitions of the successor permutation. -/
def weight [Fintype α] (φ : α → ℕ) (σ : Perm α) : ℕ := ∑ x, cost φ x (σ x)

theorem weight_eq_card_filter [Fintype α] (φ : α → ℕ) (σ : Perm α) :
    weight φ σ = (univ.filter (fun z ↦ φ (σ z) ≤ φ z)).card := by simp [weight, cost]

@[simp] theorem weight_one [Fintype α] (φ : α → ℕ) :
    weight φ (1 : Perm α) = Fintype.card α := by simp [weight, cost]

/-- Swap the outgoing successors at `x` and `y` (right multiplication). -/
def swapSucc [DecidableEq α] (σ : Perm α) (x y : α) : Perm α := σ * Equiv.swap x y

section Swap
variable [DecidableEq α]

@[simp] theorem swapSucc_apply_left (σ : Perm α) (x y : α) :
    swapSucc σ x y x = σ y := by simp [swapSucc, Perm.mul_apply]

@[simp] theorem swapSucc_apply_right (σ : Perm α) (x y : α) :
    swapSucc σ x y y = σ x := by simp [swapSucc, Perm.mul_apply]

theorem swapSucc_apply_of_ne (σ : Perm α) {x y z : α} (hx : z ≠ x) (hy : z ≠ y) :
    swapSucc σ x y z = σ z := by simp [swapSucc, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]

@[simp] theorem swapSucc_self (σ : Perm α) (x : α) : swapSucc σ x x = σ := by
  simp [swapSucc, ← Perm.one_def]

@[simp] theorem swapSucc_twice (σ : Perm α) (x y : α) :
    swapSucc (swapSucc σ x y) x y = σ := by simp [swapSucc, mul_assoc]

end Swap

/-- The two switched transitions cannot both gain a unit of cost. -/
theorem cost_cross_le (φ : α → ℕ) (x y u v : α) :
    cost φ x v + cost φ y u ≤ cost φ x u + cost φ y v + 1 := by
  unfold cost
  split_ifs <;> omega

section WeightSwap
variable [Fintype α] [DecidableEq α]

/-- Exact additive identity for the change of total weight. -/
theorem weight_swapSucc_balance (φ : α → ℕ) (σ : Perm α) {x y : α} (hxy : x ≠ y) :
    weight φ (swapSucc σ x y) + (cost φ x (σ x) + cost φ y (σ y)) =
      weight φ σ + (cost φ x (σ y) + cost φ y (σ x)) := by
  let s := ((univ : Finset α).erase x).erase y
  have sum_eq (f : α → ℕ) : ∑ z, f z = (∑ z ∈ s, f z) + f y + f x := by
    dsimp only [s]
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hxy.symm, mem_univ y⟩), sum_erase_add _ _ (mem_univ x)]
  have rest : ∑ z ∈ s, cost φ z (swapSucc σ x y z) = ∑ z ∈ s, cost φ z (σ z) := by
    apply sum_congr rfl
    intro z hz
    have hz' := mem_erase.mp hz
    rw [swapSucc_apply_of_ne σ (mem_erase.mp hz'.2).1 hz'.1]
  unfold weight
  rw [sum_eq (fun z ↦ cost φ z (swapSucc σ x y z)), sum_eq (fun z ↦ cost φ z (σ z)), rest]
  simp only [swapSucc_apply_left, swapSucc_apply_right]
  omega

/-- Swapping two successors increases the weight by at most one. -/
theorem weight_swapSucc_le (φ : α → ℕ) (σ : Perm α) (x y : α) :
    weight φ (swapSucc σ x y) ≤ weight φ σ + 1 := by
  by_cases hxy : x = y
  · simp [hxy]
  · have := weight_swapSucc_balance φ σ hxy
    have := cost_cross_le φ x y (σ x) (σ y)
    omega

/-- Swapping two successors decreases the weight by at most one. -/
theorem le_weight_swapSucc_add_one (φ : α → ℕ) (σ : Perm α) (x y : α) :
    weight φ σ ≤ weight φ (swapSucc σ x y) + 1 := by
  simpa using weight_swapSucc_le φ (swapSucc σ x y) x y

/-- Absolute-value formulation of the one-unit bound. -/
theorem abs_weight_swapSucc_sub_le_one (φ : α → ℕ) (σ : Perm α) (x y : α) :
    |(weight φ (swapSucc σ x y) : ℤ) - (weight φ σ : ℤ)| ≤ 1 := by
  have := weight_swapSucc_le φ σ x y
  have := le_weight_swapSucc_add_one φ σ x y
  rw [abs_le]
  omega

end WeightSwap

/-- Individual circuits (orbits), including fixed points. -/
abbrev CycleId (σ : Perm α) := Quotient (Perm.SameCycle.setoid σ)

/-- The circuit containing a label. -/
def cycleClass (σ : Perm α) (a : α) : CycleId σ := Quotient.mk _ a

theorem cycleClass_eq_iff {σ : Perm α} {a b : α} :
    cycleClass σ a = cycleClass σ b ↔ σ.SameCycle a b := Quotient.eq

@[simp] theorem cycleClass_apply (σ : Perm α) (a : α) : cycleClass σ (σ a) = cycleClass σ a :=
  cycleClass_eq_iff.mpr (Perm.SameCycle.rfl.apply_left)

/-- The number of successor circuits. Unlike `cycleFactorsFinset.card`, this counts fixed points. -/
noncomputable def cycleCount [Finite α] (σ : Perm α) : ℕ := Nat.card (CycleId σ)

section Cycles
variable [Finite α] {σ : Perm α} {x y : α}

/-- A property closed under successors holds throughout a cycle once it holds anywhere on it. -/
theorem prop_of_sameCycle {P : α → Prop} (hstep : ∀ a, P a → P (σ a))
    (h : σ.SameCycle x y) (hx : P x) : P y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simpa using hx
  | succ n ih => simpa only [pow_succ', Perm.mul_apply] using hstep _ ih

/-- Successor-invariant functions are constant on cycles. -/
theorem eq_of_sameCycle {β : Type*} {f : α → β} (hf : ∀ a, f (σ a) = f a)
    (h : σ.SameCycle x y) : f x = f y :=
  prop_of_sameCycle (P := fun z ↦ f x = f z) (fun z hz ↦ hz.trans (hf z).symm) h rfl

/-- Descend a successor-invariant function to the circuit quotient. -/
def liftCycleMap {β : Type*} (σ : Perm α) (f : α → β) (hf : ∀ a, f (σ a) = f a) :
    CycleId σ → β := Quotient.lift f (fun _ _ h ↦ eq_of_sameCycle hf h)

@[simp] theorem liftCycleMap_class {β : Type*} (σ : Perm α) (f : α → β)
    (hf : ∀ a, f (σ a) = f a) (z : α) : liftCycleMap σ f hf (cycleClass σ z) = f z := rfl

@[simp] theorem cycleCount_one : cycleCount (1 : Perm α) = Nat.card α := by
  let e : CycleId (1 : Perm α) ≃ α :=
    { toFun := liftCycleMap 1 id (fun _ ↦ rfl)
      invFun := cycleClass 1
      left_inv := fun q ↦ Quotient.inductionOn q (fun _ ↦ rfl)
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr e

end Cycles

section Splitting
variable [DecidableEq α] {σ : Perm α} {x y : α}

/-- If the two cut labels have equal values, a successor-invariant function stays invariant. -/
theorem invariant_swapSucc {β : Type*} {f : α → β} (hf : ∀ a, f (σ a) = f a)
    (hxy : f x = f y) (a : α) : f (swapSucc σ x y a) = f a := by
  by_cases hx : a = x
  · subst a; rw [swapSucc_apply_left, hf, hxy]
  by_cases hy : a = y
  · subst a; rw [swapSucc_apply_right, hf, hxy]
  rw [swapSucc_apply_of_ne σ hx hy, hf]

variable [Finite α]

/-- No new circuit crosses between old circuits in a same-cycle split. -/
theorem sameCycle_of_split {a b : α} (hs : σ.SameCycle x y)
    (h : (swapSucc σ x y).SameCycle a b) : σ.SameCycle a b :=
  cycleClass_eq_iff.mp (eq_of_sameCycle
    (invariant_swapSucc (cycleClass_apply σ) (cycleClass_eq_iff.mpr hs)) h)

/-- After a same-cycle split the two cut labels belong to different circuits. -/
theorem not_sameCycle_swapSucc (hne : x ≠ y) (hs : σ.SameCycle x y) :
    ¬ (swapSucc σ x y).SameCycle x y := by
  -- The arc from the successor of `x` through the first visit to `y` is now closed.
  let hits := hs.exists_nat_pow_eq
  let n := Nat.find hits
  have hhit : (σ ^ n) x = y := Nat.find_spec hits
  have hn : 0 < n := by
    by_contra! hz
    have : n = 0 := by omega
    exact hne (by simpa [this] using hhit)
  let arc := fun z ↦ ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ (σ ^ i) x = z
  have hy : arc y := ⟨n, hn, le_rfl, hhit⟩
  have hx : ¬ arc x := by
    rintro ⟨i, hi, hin, he⟩
    apply Nat.find_min hits (show n - i < n by omega)
    calc (σ ^ (n - i)) x = (σ ^ (n - i)) ((σ ^ i) x) := by rw [he]
         _ = (σ ^ n) x := by rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hin]
         _ = y := hhit
  have step (a : α) (ha : arc a) : arc (swapSucc σ x y a) := by
    by_cases hey : a = y
    · subst a; rw [swapSucc_apply_right]; exact ⟨1, by omega, hn, by simp⟩
    have hex : a ≠ x := fun e ↦ hx (e ▸ ha)
    obtain ⟨i, hi, hin, he⟩ := ha
    have hlt : i < n := lt_of_le_of_ne hin (fun e ↦ hey (he.symm.trans (e ▸ hhit)))
    rw [swapSucc_apply_of_ne σ hex hey]
    exact ⟨i + 1, by omega, hlt, by rw [pow_succ', Perm.mul_apply, he]⟩
  exact fun h ↦ hx (prop_of_sameCycle step h.symm hy)

/-- The cycles after a split are in bijection with the old cycles plus one new cycle.
The cycle of `y` becomes `none`; the cycle of `x` retains the original circuit's place. -/
noncomputable def splitCycleEquiv (hne : x ≠ y) (hs : σ.SameCycle x y) :
    CycleId (swapSucc σ x y) ≃ Option (CycleId σ) := by
  classical
  let τ := swapSucc σ x y
  have hold := cycleClass_eq_iff.mpr hs
  have hsep : cycleClass τ x ≠ cycleClass τ y :=
    fun e ↦ not_sameCycle_swapSucc hne hs (cycleClass_eq_iff.mp e)
  let forget := liftCycleMap τ (cycleClass σ) (invariant_swapSucc (cycleClass_apply σ) hold)
  have hforget (z : α) : forget (cycleClass τ z) = cycleClass σ z := rfl
  let fold := fun q : CycleId τ ↦ if q = cycleClass τ y then cycleClass τ x else q
  have hfold (z : α) : fold (cycleClass τ (τ z)) = fold (cycleClass τ z) := by rw [cycleClass_apply]
  have hfxy : fold (cycleClass τ x) = fold (cycleClass τ y) := by simp [fold]
  let keep := liftCycleMap σ (fun z ↦ fold (cycleClass τ z)) (by
    simpa only [τ, swapSucc_twice] using
      invariant_swapSucc (σ := τ) (f := fun z ↦ fold (cycleClass τ z)) hfold hfxy)
  have hkeep (z : α) : keep (cycleClass σ z) = fold (cycleClass τ z) := rfl
  let encode := fun q : CycleId τ ↦ if q = cycleClass τ y then none else some (forget q)
  let decode := fun o : Option (CycleId σ) ↦ o.elim (cycleClass τ y) keep
  refine ⟨encode, decode, ?_, ?_⟩
  · intro q
    induction q using Quotient.inductionOn with | _ a =>
    change decode (encode (cycleClass τ a)) = cycleClass τ a
    by_cases h : cycleClass τ a = cycleClass τ y
    · simp [decode, encode, h]
    · simp [decode, encode, h, hkeep, hforget, fold]
  · intro o
    cases o with
    | none => simp [decode, encode]
    | some q =>
      induction q using Quotient.inductionOn with | _ a =>
      change encode (decode (some (cycleClass σ a))) = some (cycleClass σ a)
      by_cases h : cycleClass τ a = cycleClass τ y
      · have e : cycleClass σ a = cycleClass σ y := congrArg forget h
        simp [decode, encode, hkeep, hforget, fold, hsep, hold, e]
      · simp [decode, encode, hkeep, hforget, fold, h]

/-- A same-cycle split increases the number of cycles by exactly one. -/
theorem cycleCount_swapSucc (hne : x ≠ y) (hs : σ.SameCycle x y) :
    cycleCount (swapSucc σ x y) = cycleCount σ + 1 :=
  (Nat.card_congr (splitCycleEquiv hne hs)).trans Finite.card_option

end Splitting

/-- Excess weight above the number of cycles. Each cycle has weight at least one. -/
noncomputable def excess [Fintype α] (φ : α → ℕ) (σ : Perm α) : ℕ := weight φ σ - cycleCount σ

/-- The excess cannot increase when one circuit is split. -/
theorem excess_swapSucc_le [Fintype α] [DecidableEq α] (φ : α → ℕ) {σ : Perm α} {x y : α}
    (hne : x ≠ y) (hs : σ.SameCycle x y) : excess φ (swapSucc σ x y) ≤ excess φ σ := by
  unfold excess
  rw [cycleCount_swapSucc hne hs]
  have := weight_swapSucc_le φ σ x y
  omega

/-- `IsSplit σ τ` means `τ` is obtained by one same-circuit successor swap from `σ`. -/
def IsSplit [DecidableEq α] (σ τ : Perm α) : Prop :=
  ∃ x y, x ≠ y ∧ σ.SameCycle x y ∧ τ = swapSucc σ x y

theorem IsSplit.excess_le [Fintype α] [DecidableEq α] {σ τ : Perm α}
    (h : IsSplit σ τ) (φ : α → ℕ) : excess φ τ ≤ excess φ σ := by
  obtain ⟨x, y, hne, hs, rfl⟩ := h
  exact excess_swapSucc_le φ hne hs

/-- Any finite sequence of such splits is non-increasing in excess, for every key function. -/
theorem excess_le_of_splits [Fintype α] [DecidableEq α] {σ τ : Perm α}
    (h : Relation.ReflTransGen IsSplit σ τ) (φ : α → ℕ) : excess φ τ ≤ excess φ σ := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact (h.excess_le φ).trans ih

section CycleWeights
variable [Fintype α]
open scoped Classical

/-- The labels in one orbit. -/
noncomputable def cycleLabels (σ : Perm α) (q : CycleId σ) : Finset α :=
  univ.filter (fun a ↦ cycleClass σ a = q)

@[simp] theorem mem_cycleLabels {σ : Perm α} {q : CycleId σ} {z : α} :
    z ∈ cycleLabels σ q ↔ cycleClass σ z = q := by simp [cycleLabels]

@[simp] theorem apply_mem_cycleLabels {σ : Perm α} {q : CycleId σ} {z : α} :
    σ z ∈ cycleLabels σ q ↔ z ∈ cycleLabels σ q := by simp

theorem cycleLabels_nonempty (σ : Perm α) (q : CycleId σ) : (cycleLabels σ q).Nonempty :=
  Quotient.inductionOn q fun z ↦ ⟨z, mem_cycleLabels.mpr rfl⟩

/-- Contribution of a single circuit to the total weight. -/
noncomputable def cycleWeight (φ : α → ℕ) (σ : Perm α) (q : CycleId σ) : ℕ :=
  ∑ z ∈ cycleLabels σ q, cost φ z (σ z)

/-- The circuit contributions partition the total weight. -/
theorem sum_cycleWeight (φ : α → ℕ) (σ : Perm α) :
    ∑ q : CycleId σ, cycleWeight φ σ q = weight φ σ :=
  sum_fiberwise univ (cycleClass σ) (fun z ↦ cost φ z (σ z))

/-- On each circuit, a label with maximal key has a non-increasing outgoing step. -/
theorem exists_cost_one (φ : α → ℕ) (σ : Perm α) (q : CycleId σ) :
    ∃ z ∈ cycleLabels σ q, cost φ z (σ z) = 1 := by
  obtain ⟨z, hz, hm⟩ := (cycleLabels σ q).exists_max_image φ (cycleLabels_nonempty σ q)
  exact ⟨z, hz, if_pos (hm (σ z) (apply_mem_cycleLabels.mpr hz))⟩

theorem one_le_cycleWeight (φ : α → ℕ) (σ : Perm α) (q : CycleId σ) : 1 ≤ cycleWeight φ σ q := by
  obtain ⟨z, hz, he⟩ := exists_cost_one φ σ q
  rw [← he]
  exact single_le_sum (f := fun a ↦ cost φ a (σ a)) (fun _ _ ↦ Nat.zero_le _) hz

/-- The total weight bounds the number of all cycles (fixed points included). -/
theorem cycleCount_le_weight (φ : α → ℕ) (σ : Perm α) : cycleCount σ ≤ weight φ σ := calc
  cycleCount σ = ∑ _ : CycleId σ, 1 := by simp [cycleCount, Nat.card_eq_fintype_card]
  _ ≤ ∑ q : CycleId σ, cycleWeight φ σ q := sum_le_sum fun q _ ↦ one_le_cycleWeight φ σ q
  _ = weight φ σ := sum_cycleWeight φ σ

/-- The global excess is the sum of the individual circuit excesses. -/
theorem sum_cycleWeight_sub_one (φ : α → ℕ) (σ : Perm α) :
    ∑ q : CycleId σ, (cycleWeight φ σ q - 1) = excess φ σ := by
  have h : (∑ q : CycleId σ, (cycleWeight φ σ q - 1)) + cycleCount σ = weight φ σ := calc
    _ = ∑ q : CycleId σ, ((cycleWeight φ σ q - 1) + 1) := by
      simp [sum_add_distrib, cycleCount, Nat.card_eq_fintype_card]
    _ = ∑ q : CycleId σ, cycleWeight φ σ q := sum_congr rfl fun q _ ↦
      Nat.sub_add_cancel (one_le_cycleWeight φ σ q)
    _ = _ := sum_cycleWeight φ σ
  unfold excess; omega

/-- In particular, the number of cycles of weight at least two is at most the excess. -/
theorem card_heavyCycles_le_excess (φ : α → ℕ) (σ : Perm α) :
    (univ.filter (fun q : CycleId σ ↦ 2 ≤ cycleWeight φ σ q)).card ≤ excess φ σ := calc
  _ = ∑ q : CycleId σ, (if 2 ≤ cycleWeight φ σ q then 1 else 0) := by simp
  _ ≤ ∑ q : CycleId σ, (cycleWeight φ σ q - 1) := sum_le_sum fun q _ ↦ by split_ifs <;> omega
  _ = _ := sum_cycleWeight_sub_one φ σ

end CycleWeights

section Vertices
variable {V : Type*} [DecidableEq α]

/-- A split at two labels with the same head vertex. -/
def IsVertexSplit (head : α → V) (σ τ : Perm α) : Prop :=
  ∃ x y, x ≠ y ∧ σ.SameCycle x y ∧ head x = head y ∧ τ = swapSucc σ x y

theorem IsVertexSplit.isSplit {head : α → V} {σ τ : Perm α} (h : IsVertexSplit head σ τ) :
    IsSplit σ τ := by
  obtain ⟨x, y, hne, hs, _, heq⟩ := h
  exact ⟨x, y, hne, hs, heq⟩

theorem splits_of_vertexSplits {head : α → V} {σ τ : Perm α}
    (h : Relation.ReflTransGen (IsVertexSplit head) σ τ) : Relation.ReflTransGen IsSplit σ τ := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h.isSplit

/-- Such swaps preserve the condition that the successor starts where the previous edge ends. -/
theorem IsVertexSplit.incidence {tail head : α → V} {σ τ : Perm α} (h : IsVertexSplit head σ τ)
    (hσ : ∀ e, tail (σ e) = head e) : ∀ e, tail (τ e) = head e := by
  obtain ⟨x, y, _, _, heq, rfl⟩ := h
  intro e
  by_cases hx : e = x
  · subst e; rw [swapSucc_apply_left, hσ, heq]
  by_cases hy : e = y
  · subst e; rw [swapSucc_apply_right, hσ, heq]
  rw [swapSucc_apply_of_ne σ hx hy, hσ]

theorem incidence_of_vertexSplits {tail head : α → V} {σ τ : Perm α}
    (h : Relation.ReflTransGen (IsVertexSplit head) σ τ) (hσ : ∀ e, tail (σ e) = head e) :
    ∀ e, tail (τ e) = head e := by
  induction h with
  | refl => exact hσ
  | tail _ h ih => exact h.incidence ih

/-- No circuit visits the same head vertex twice. -/
def VertexSimple (head : α → V) (σ : Perm α) : Prop :=
  ∀ ⦃x y⦄, σ.SameCycle x y → head x = head y → x = y

/-- Splitting at repeated vertices terminates in vertex-simple circuits. -/
theorem exists_vertexSimple_refinement [Finite α] (head : α → V) (σ : Perm α) :
    ∃ τ, Relation.ReflTransGen (IsVertexSplit head) σ τ ∧ VertexSimple head τ := by
  let Reach := {τ : Perm α // Relation.ReflTransGen (IsVertexSplit head) σ τ}
  have : Nonempty Reach := ⟨⟨σ, .refl⟩⟩
  obtain ⟨⟨τ, hτ⟩, hmax⟩ := Finite.exists_max (fun q : Reach ↦ cycleCount q.val)
  refine ⟨τ, hτ, ?_⟩
  intro x y hs he
  by_contra hne
  have step : IsVertexSplit head τ (swapSucc τ x y) := ⟨x, y, hne, hs, he, rfl⟩
  have hm : cycleCount (swapSucc τ x y) ≤ cycleCount τ := hmax ⟨_, hτ.tail step⟩
  rw [cycleCount_swapSucc hne hs] at hm
  omega

/-- Any successor permutation compatible with directed edge endpoints refines to vertex-simple
circuits, compatibly with the endpoints and simultaneously non-increasing in every key's excess. -/
theorem exists_vertexSimple_circuits [Fintype α] (tail head : α → V) (σ : Perm α)
    (hσ : ∀ e, tail (σ e) = head e) :
    ∃ τ, Relation.ReflTransGen (IsVertexSplit head) σ τ ∧ VertexSimple head τ ∧
      (∀ e, tail (τ e) = head e) ∧ ∀ φ : α → ℕ, excess φ τ ≤ excess φ σ := by
  obtain ⟨τ, h, hs⟩ := exists_vertexSimple_refinement head σ
  exact ⟨τ, h, hs, incidence_of_vertexSplits h hσ, excess_le_of_splits (splits_of_vertexSplits h)⟩

end Vertices

end Erdos184.Circuit
