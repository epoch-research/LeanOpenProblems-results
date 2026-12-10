import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Local FIFO matching in a linear order

In pair `i` write `x i` for the incoming end and `y i` for the outgoing end.
`fifo x y` matches `x i` to `y (finRotate m i)`. If the outgoing key of the next
pair is at least the incoming key of this pair, only the wraparound can be a descent.
Keys may take values in any linear order (in particular, `ℕ`); they need not be injective.

* `card_descents_fifo_le_one` only needs the comparison between adjacent pairs.
* `sum_nonincrease_fifo_le_one` counts ties too, using strict separation at non-wrap steps.
* `exists_matching_of_ranks` uses bijective ranks on arbitrary endpoint types.
* `evenPairs` enumerates a finset by pair and side; `mate` exchanges the two sides.
* `exists_matching_of_even_finset` takes a predicate that splits every sorted pair and
  returns a bijection on the actual incoming/outgoing subtypes.
-/

namespace Erdos184.WindMatch

open scoped BigOperators

variable {α β κ : Type*} {m : ℕ}

/-- Incoming ends whose matched outgoing end has strictly smaller key. -/
def descents [Fintype α] [LinearOrder κ] (keyIn : α → κ) (keyOut : β → κ)
    (M : α ≃ β) : Finset α :=
  Finset.univ.filter fun a ↦ keyOut (M a) < keyIn a

@[simp] theorem mem_descents [Fintype α] [LinearOrder κ] {keyIn : α → κ} {keyOut : β → κ}
    {M : α ≃ β} {a : α} : a ∈ descents keyIn keyOut M ↔ keyOut (M a) < keyIn a := by
  simp [descents]

/-- The cyclic successor matching, transported along the two enumerations. -/
def fifo (x : Fin m ≃ α) (y : Fin m ≃ β) : α ≃ β :=
  x.symm.trans ((finRotate m).trans y)

@[simp] theorem fifo_apply (x : Fin m ≃ α) (y : Fin m ≃ β) (i : Fin m) :
    fifo x y (x i) = y (finRotate m i) := by
  simp only [fifo, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Any bad transition that is ruled out between consecutive rows can occur only in the
last row. The `ℕ` equation also works for `m = 0`, when there are no ends. -/
theorem rank_succ_eq_of_bad (x : Fin m ≃ α) (y : Fin m ≃ β) (bad : α → β → Prop)
    (hstep : ∀ i j : Fin m, i.val + 1 = j.val → ¬bad (x i) (y j))
    {a : α} (ha : bad a (fifo x y a)) : (x.symm a).val + 1 = m := by
  obtain ⟨i, rfl⟩ := x.surjective a
  rw [fifo_apply] at ha
  rw [x.symm_apply_apply]
  cases m with
  | zero => exact i.elim0
  | succ n =>
    by_cases hi : i = Fin.last n
    · subst i; rfl
    · exact (hstep _ _ (coe_finRotate_of_ne_last hi).symm ha).elim

/-- Relation variant: there is at most one bad match of any specified kind. -/
theorem card_bad_fifo_le_one [Fintype α] (x : Fin m ≃ α) (y : Fin m ≃ β)
    (bad : α → β → Prop) [DecidableRel bad]
    (hstep : ∀ i j : Fin m, i.val + 1 = j.val → ¬bad (x i) (y j)) :
    (Finset.univ.filter (fun a ↦ bad a (fifo x y a))).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' := rank_succ_eq_of_bad x y bad hstep (Finset.mem_filter.mp ha).2
  have hb' := rank_succ_eq_of_bad x y bad hstep (Finset.mem_filter.mp hb).2
  exact x.symm.injective (Fin.ext (Nat.add_right_cancel (ha'.trans hb'.symm)))

/-- A descent has the last rank. Only a weak comparison at non-wrap steps is needed. -/
theorem rank_succ_eq_of_descent [LinearOrder κ] (x : Fin m ≃ α) (y : Fin m ≃ β)
    (keyIn : α → κ) (keyOut : β → κ)
    (hstep : ∀ i j : Fin m, i.val + 1 = j.val → keyIn (x i) ≤ keyOut (y j))
    {a : α} (ha : keyOut (fifo x y a) < keyIn a) : (x.symm a).val + 1 = m :=
  rank_succ_eq_of_bad x y (fun a b ↦ keyOut b < keyIn a) (fun i j h ↦ (hstep i j h).not_gt) ha

/-- At most one descent on the entire ordered list, not one per pair. -/
theorem card_descents_fifo_le_one [Fintype α] [LinearOrder κ] (x : Fin m ≃ α) (y : Fin m ≃ β)
    (keyIn : α → κ) (keyOut : β → κ)
    (hstep : ∀ i j : Fin m, i.val + 1 = j.val → keyIn (x i) ≤ keyOut (y j)) :
    (descents keyIn keyOut (fifo x y)).card ≤ 1 :=
  card_bad_fifo_le_one x y (fun a b ↦ keyOut b < keyIn a) (fun i j h ↦ (hstep i j h).not_gt)

/-- Winding-cost variant: with *strict* separation between adjacent pairs, even ties
can be charged one. This uses the sum-of-indicators convention for non-increasing steps. -/
theorem sum_nonincrease_fifo_le_one [Fintype α] [LinearOrder κ] (x : Fin m ≃ α) (y : Fin m ≃ β)
    (keyIn : α → κ) (keyOut : β → κ)
    (hstep : ∀ i j : Fin m, i.val + 1 = j.val → keyIn (x i) < keyOut (y j)) :
    (∑ a, if keyOut (fifo x y a) ≤ keyIn a then 1 else 0 : ℕ) ≤ 1 := by
  rw [← Finset.card_filter]
  exact card_bad_fifo_le_one x y (fun a b ↦ keyOut b ≤ keyIn a) (fun i j h ↦ (hstep i j h).not_ge)

/-- For nonempty lists, membership in the descent set is exactly a test of the wrap pair. -/
theorem mem_descents_fifo_iff_last [Fintype α] [LinearOrder κ]
    (x : Fin (m + 1) ≃ α) (y : Fin (m + 1) ≃ β) (keyIn : α → κ) (keyOut : β → κ)
    (hstep : ∀ i j : Fin (m + 1), i.val + 1 = j.val → keyIn (x i) ≤ keyOut (y j)) {a : α} :
    a ∈ descents keyIn keyOut (fifo x y) ↔
      a = x (Fin.last m) ∧ keyOut (y 0) < keyIn (x (Fin.last m)) := by
  constructor
  · intro ha
    have hr := rank_succ_eq_of_descent x y keyIn keyOut hstep (mem_descents.mp ha)
    have hl : x.symm a = Fin.last m := Fin.ext (Nat.succ.inj hr)
    have he : a = x (Fin.last m) := x.symm_apply_eq.mp hl
    exact ⟨he, by simpa only [mem_descents, he, fifo_apply, finRotate_last] using ha⟩
  · rintro ⟨rfl, hw⟩
    simpa only [mem_descents, fifo_apply, finRotate_last] using hw

/-- Index-only version; no hypotheses on the relative order within an individual pair. -/
theorem card_descents_rotate_le_one [LinearOrder κ] (x y : Fin m → κ)
    (hstep : ∀ i j : Fin m, i.val + 1 = j.val → x i ≤ y j) :
    (descents x y (finRotate m)).card ≤ 1 :=
  card_descents_fifo_le_one (Equiv.refl _) (Equiv.refl _) x y hstep

/-- Rank API: pairs with smaller rank lie to the left of later pairs. The returned
bijection records its exact action on ranks as well as the descent bound. -/
theorem exists_matching_of_ranks [Fintype α] [LinearOrder κ] (rx : α ≃ Fin m) (ry : β ≃ Fin m)
    (keyIn : α → κ) (keyOut : β → κ)
    (h : ∀ a b, rx a < ry b → keyIn a ≤ keyOut b) :
    ∃ M : α ≃ β, (∀ a, ry (M a) = finRotate m (rx a)) ∧ (descents keyIn keyOut M).card ≤ 1 := by
  refine ⟨fifo rx.symm ry.symm, ?_, ?_⟩
  · intro a
    simp only [fifo, Equiv.symm_symm, Equiv.trans_apply, Equiv.apply_symm_apply]
  · apply card_descents_fifo_le_one
    intro i j hij
    apply h
    simp only [Equiv.apply_symm_apply, Fin.lt_def]
    omega

/-! ## Sorted consecutive pairs -/

/-- Consecutive pairs of an even-sized finset. The input `(i,b)` means pair `i`, side `b`;
this is an equivalence, so the pairs partition the entire finset without repetitions. -/
def sortedPairs [LinearOrder κ] (s : Finset κ) (h : s.card = 2 * m) : Fin m × Fin 2 ≃ s :=
  (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))).trans (s.orderIsoOfFin h).toEquiv

/-- Rank `2 * i` is paired with rank `2 * i + 1` in the increasing enumeration. -/
theorem sortedPairs_rank [LinearOrder κ] (s : Finset κ) (h : s.card = 2 * m) (i : Fin m)
    (b : Fin 2) : ((s.orderIsoOfFin h).symm (sortedPairs s h (i, b))).val = 2 * i.val + b.val := by
  simp only [sortedPairs, Equiv.trans_apply, RelIso.coe_fn_toEquiv, OrderIso.symm_apply_apply]
  exact Nat.add_comm _ _

/-- All endpoints of an earlier pair precede all endpoints of a later pair. -/
theorem sortedPairs_lt_of_lt [LinearOrder κ] (s : Finset κ) (h : s.card = 2 * m)
    {i j : Fin m} (hij : i < j) (b c : Fin 2) :
    (sortedPairs s h (i, b)).val < (sortedPairs s h (j, c)).val := by
  apply (s.orderIsoOfFin h).strictMono
  change b.val + 2 * i.val < c.val + 2 * j.val
  have hb := b.isLt
  have hij' : i.val < j.val := hij
  omega

theorem sortedPairs_zero_lt_one [LinearOrder κ] (s : Finset κ) (h : s.card = 2 * m) (i : Fin m) :
    (sortedPairs s h (i, 0)).val < (sortedPairs s h (i, 1)).val := by
  apply (s.orderIsoOfFin h).strictMono
  change 0 + 2 * i.val < 1 + 2 * i.val
  omega

/-- Use `Even s.card` directly, without choosing a half-cardinality witness. -/
abbrev evenPairs [LinearOrder κ] (s : Finset κ) (hs : Even s.card) : Fin (s.card / 2) × Fin 2 ≃ s :=
  sortedPairs s (Nat.two_mul_div_two_of_even hs).symm

/-- Sort by an external injective key (e.g. vertex rank), without imposing a global
`LinearOrder` instance on the underlying vertex type. -/
def sortedPairsBy [LinearOrder κ] (s : Finset α) (h : s.card = 2 * m) (key : α ↪ κ) :
    Fin m × Fin 2 ≃ s :=
  letI := LinearOrder.lift' key key.injective
  sortedPairs s h

theorem sortedPairsBy_lt_of_lt [LinearOrder κ] (s : Finset α) (h : s.card = 2 * m) (key : α ↪ κ)
    {i j : Fin m} (hij : i < j) (b c : Fin 2) :
    key (sortedPairsBy s h key (i, b)).val < key (sortedPairsBy s h key (j, c)).val := by
  let _ := LinearOrder.lift' key key.injective
  exact sortedPairs_lt_of_lt s h hij b c

/-! ## Orienting a family of pairs -/

variable {ι γ : Type*}

/-- Exchange the two ends of each pair. For sorted neighbors this can be used before
orienting any edges (e.g. as the initial transition at a vertex). -/
def mate (q : ι × Fin 2 ≃ γ) : Equiv.Perm γ :=
  q.symm.trans ((Equiv.prodCongr (Equiv.refl ι) Fin.revPerm).trans q)

@[simp] theorem mate_apply_pair (q : ι × Fin 2 ≃ γ) (i : ι) (b : Fin 2) :
    mate q (q (i, b)) = q (i, b.rev) := by
  simp [mate]

@[simp] theorem mate_mate (q : ι × Fin 2 ≃ γ) (a : γ) : mate q (mate q a) = a := by
  obtain ⟨⟨i, b⟩, rfl⟩ := q.surjective a
  simp only [mate_apply_pair, Fin.rev_rev]

theorem mate_ne_self (q : ι × Fin 2 ≃ γ) (a : γ) : mate q a ≠ a := by
  obtain ⟨⟨i, b⟩, rfl⟩ := q.surjective a
  rw [mate_apply_pair]
  intro h
  have hb := congrArg (fun t : ι × Fin 2 ↦ t.2.val) (q.injective h)
  change 2 - (b.val + 1) = b.val at hb
  omega

/-- The predicate `p` picks exactly one end in each pair (`p` means incoming). -/
def Splits (q : ι × Fin 2 ≃ γ) (p : γ → Prop) : Prop :=
  ∀ i, p (q (i, 0)) ↔ ¬p (q (i, 1))

theorem Splits.compl {q : ι × Fin 2 ≃ γ} {p : γ → Prop} (hp : Splits q p) :
    Splits q (fun a ↦ ¬p a) := fun i ↦ not_congr (hp i)

/-- Formulation of `Splits` in terms of the initial neighbor involution. -/
theorem splits_iff_mate (q : ι × Fin 2 ≃ γ) (p : γ → Prop) :
    Splits q p ↔ ∀ a, p a ↔ ¬p (mate q a) := by
  constructor
  · intro hp a
    obtain ⟨⟨i, b⟩, rfl⟩ := q.surjective a
    rw [mate_apply_pair]
    revert b
    rw [Fin.forall_fin_two]
    refine ⟨hp i, ?_⟩
    change p (q (i, 1)) ↔ ¬p (q (i, 0))
    simpa only [not_not] using (not_congr (hp i)).symm
  · intro hp i
    exact (hp (q (i, 0))).trans (by rw [mate_apply_pair]; rfl)

/-- Which side of pair `i` is incoming? -/
def chosenSide (q : ι × Fin 2 ≃ γ) (p : γ → Prop) [DecidablePred p] (i : ι) : Fin 2 :=
  if p (q (i, 0)) then 0 else 1

theorem Splits.iff_chosenSide {q : ι × Fin 2 ≃ γ} {p : γ → Prop} [DecidablePred p]
    (hp : Splits q p) (i : ι) (b : Fin 2) : p (q (i, b)) ↔ b = chosenSide q p i := by
  revert b
  rw [Fin.forall_fin_two]
  by_cases h0 : p (q (i, 0))
  · simp [chosenSide, h0, (hp i).mp h0]
  · have h1 : p (q (i, 1)) := by_contra fun hn ↦ h0 ((hp i).mpr hn)
    simp [chosenSide, h0, h1]

/-- Enumerate the actual subtype of incoming (or outgoing, using `hp.compl`) ends by
pair index. The inverse simply reads the pair index in `q.symm`. -/
def splitEnum (q : ι × Fin 2 ≃ γ) (p : γ → Prop) [DecidablePred p] (hp : Splits q p) :
    ι ≃ {a // p a} where
  toFun i := ⟨q (i, chosenSide q p i), (hp.iff_chosenSide i _).mpr rfl⟩
  invFun a := (q.symm a.val).1
  left_inv i := by simp only [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨a, ha⟩
    obtain ⟨⟨i, b⟩, rfl⟩ := q.surjective a
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply]
    exact congrArg (fun c ↦ q (i, c)) ((hp.iff_chosenSide i b).mp ha).symm

/-- The induced matching on actual incoming/outgoing subtypes, rather than pair indices. -/
def splitFifo (q : Fin m × Fin 2 ≃ γ) (p : γ → Prop) [DecidablePred p] (hp : Splits q p) :
    {a // p a} ≃ {a // ¬p a} :=
  fifo (splitEnum q p hp) (splitEnum q _ hp.compl)

/-- On pair indices `splitFifo` is exactly the cyclic successor. -/
@[simp] theorem splitFifo_rank (q : Fin m × Fin 2 ≃ γ) (p : γ → Prop) [DecidablePred p]
    (hp : Splits q p) (a : {a // p a}) :
    (q.symm (splitFifo q p hp a).val).1 = finRotate m (q.symm a.val).1 := by
  change (q.symm (q (finRotate m (q.symm a.val).1, _))).1 = _
  rw [q.symm_apply_apply]

/-- Deducing the descent bound directly from separated pair keys and opposite orientations. -/
theorem card_descents_splitFifo_le_one [LinearOrder κ] (q : Fin m × Fin 2 ≃ γ) (p : γ → Prop)
    [DecidablePred p] [Fintype {a // p a}] (hp : Splits q p) (key : γ → κ)
    (hstep : ∀ i j : Fin m, i.val + 1 = j.val → ∀ b c : Fin 2, key (q (i, b)) ≤ key (q (j, c))) :
    (descents (fun a ↦ key a.val) (fun a ↦ key a.val) (splitFifo q p hp)).card ≤ 1 := by
  apply card_descents_fifo_le_one
  intro i j hij
  exact hstep i j hij _ _

/-- For sorted pairs the needed separation is automatic. -/
theorem card_descents_sortedPairs_le_one [LinearOrder κ] (s : Finset κ) (h : s.card = 2 * m)
    (p : s → Prop) [DecidablePred p] (hp : Splits (sortedPairs s h) p) :
    (descents (fun a ↦ a.val.val) (fun a ↦ a.val.val) (splitFifo (sortedPairs s h) p hp)).card ≤ 1 := by
  apply card_descents_splitFifo_le_one _ p hp Subtype.val
  intro i j hij b c
  exact (sortedPairs_lt_of_lt s h (show i < j by omega) b c).le

/-- Same bound when the neighbor order comes from an external key. -/
theorem card_descents_sortedPairsBy_le_one [LinearOrder κ] (s : Finset α) (h : s.card = 2 * m)
    (key : α ↪ κ) (p : s → Prop) [DecidablePred p] (hp : Splits (sortedPairsBy s h key) p) :
    (descents (fun a ↦ key a.val.val) (fun a ↦ key a.val.val)
      (splitFifo (sortedPairsBy s h key) p hp)).card ≤ 1 := by
  apply card_descents_splitFifo_le_one _ p hp (fun a : s ↦ key a.val)
  intro i j hij b c
  exact (sortedPairsBy_lt_of_lt s h key (show i < j by omega) b c).le

/-- Tie-counting winding cost on a sorted neighborhood. -/
theorem sum_nonincrease_sortedPairsBy_le_one [LinearOrder κ] (s : Finset α) (h : s.card = 2 * m)
    (key : α ↪ κ) (p : s → Prop) [DecidablePred p] (hp : Splits (sortedPairsBy s h key) p) :
    (∑ a, if key (splitFifo (sortedPairsBy s h key) p hp a).val.val ≤ key a.val.val then 1 else 0 : ℕ)
      ≤ 1 := by
  apply sum_nonincrease_fifo_le_one (splitEnum _ p hp) (splitEnum _ _ hp.compl)
    (fun a ↦ key a.val.val) (fun b ↦ key b.val.val)
  intro i j hij
  exact sortedPairsBy_lt_of_lt s h key (show i < j by omega) _ _

/-- An even finset of neighbors with one incoming and one outgoing in each sorted pair has
an incoming-to-outgoing bijection with at most one descent in the original neighbor order. -/
theorem exists_matching_of_even_finset [LinearOrder κ] (s : Finset κ) (hs : Even s.card)
    (p : s → Prop) [DecidablePred p] (hp : Splits (evenPairs s hs) p) :
    ∃ M : {a : s // p a} ≃ {a : s // ¬p a},
      (descents (fun a ↦ a.val.val) (fun a ↦ a.val.val) M).card ≤ 1 :=
  ⟨splitFifo (evenPairs s hs) p hp, card_descents_sortedPairs_le_one s _ p hp⟩

end Erdos184.WindMatch
