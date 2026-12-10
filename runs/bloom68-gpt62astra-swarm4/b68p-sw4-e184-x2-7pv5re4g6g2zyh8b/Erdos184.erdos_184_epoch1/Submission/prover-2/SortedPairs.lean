import FormalConjecturesUtil

/-! # Matching the two colors of consecutive pairs in a finite linear order -/

namespace Erdos184.Turns

variable {E : Type*} [Fintype E] [LinearOrder E] {k : ℕ}

/-- Pair `i` consists of the elements at sorted ranks `2*i` and `2*i+1`,
indexed by `false` and `true` respectively (independently of any coloring). -/
def sortedPairEquiv (hk : Fintype.card E = 2 * k) : Fin k × Bool ≃ E :=
  ((Equiv.refl (Fin k)).prodCongr finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (Fintype.orderIsoFinOfCardEq E (hk.trans (Nat.mul_comm 2 k))).toEquiv)

/-- Every element of an earlier pair precedes every element of a later pair. -/
theorem sortedPairEquiv_lt (hk : Fintype.card E = 2 * k) {i j : Fin k} (hij : i < j)
    (s t : Bool) : sortedPairEquiv hk (i, s) < sortedPairEquiv hk (j, t) := by
  apply (Fintype.orderIsoFinOfCardEq E (hk.trans (Nat.mul_comm 2 k))).strictMono
  change (finTwoEquiv.symm s).val + 2 * i.val < (finTwoEquiv.symm t).val + 2 * j.val
  have hs := (finTwoEquiv.symm s).isLt
  change i.val < j.val at hij
  omega

/-- The permutation that interchanges the two elements of each sorted pair. -/
def sortedPairPerm (hk : Fintype.card E = 2 * k) : Equiv.Perm E :=
  (sortedPairEquiv hk).permCongr ((Equiv.refl (Fin k)).prodCongr Equiv.boolNot)

@[simp] theorem sortedPairPerm_apply (hk : Fintype.card E = 2 * k) (i : Fin k) (s : Bool) :
    sortedPairPerm hk (sortedPairEquiv hk (i, s)) = sortedPairEquiv hk (i, !s) := by
  simp [sortedPairPerm]

theorem sortedPairPerm_involutive (hk : Fintype.card E = 2 * k) :
    Function.Involutive (sortedPairPerm hk) := by
  intro x
  obtain ⟨⟨i, s⟩, rfl⟩ := (sortedPairEquiv hk).surjective x
  simp

theorem sortedPairPerm_ne_self (hk : Fintype.card E = 2 * k) (x : E) :
    sortedPairPerm hk x ≠ x := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (sortedPairEquiv hk).surjective x
  rw [sortedPairPerm_apply]
  exact fun h => s.not_ne_self (congrArg Prod.snd ((sortedPairEquiv hk).injective h))

-- A toggling map from the two slots to the two colors is its own inverse.
private theorem slot_involutive (f : Bool → Bool) (hf : f true = !(f false)) :
    Function.Involutive f := by
  intro s
  cases s <;> cases h : f false <;> simp [hf, h]

/-- Each pair has a unique representative of color `b`. The inverse map just reads
its pair index, the first coordinate in `e`. -/
private def colorRepEquiv {I : Type*} (e : I × Bool ≃ E) (c : E → Bool)
    (hc : ∀ i, c (e (i, true)) = !(c (e (i, false)))) (b : Bool) : I ≃ {x // c x = b} where
  toFun i := ⟨e (i, c (e (i, b))), slot_involutive (fun s => c (e (i, s))) (hc i) b⟩
  invFun x := (e.symm x.val).1
  left_inv i := by simp
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨⟨i, s⟩, rfl⟩ := e.surjective x
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply, ← hx]
    exact congrArg (fun u => e (i, u)) (slot_involutive (fun u => c (e (i, u))) (hc i) s)

/-- Send the true representative of each pair to the false representative of the
cyclically next pair. Only the step from the last pair to the first can descend. -/
theorem sortedPairPerm_matching (hk : Fintype.card E = 2 * k) (c : E → Bool)
    (hc : ∀ x, c (sortedPairPerm hk x) = !(c x)) :
    ∃ h : {x // c x = true} ≃ {x // c x = false},
      (Finset.univ.filter (fun i => (h i).val < i.val)).card ≤ 1 := by
  let e := sortedPairEquiv hk
  have ht (i : Fin k) : c (e (i, true)) = !(c (e (i, false))) := by
    simpa only [e, sortedPairPerm_apply, Bool.not_false] using hc (sortedPairEquiv hk (i, false))
  let t := colorRepEquiv e c ht true
  let f := colorRepEquiv e c ht false
  let h := (t.symm.trans (finRotate k)).trans f
  refine ⟨h, ?_⟩
  have forward (i : Fin k) (hi : i < finRotate k i) : (t i).val < (h (t i)).val := by
    change (t i).val < (f (finRotate k (t.symm (t i)))).val
    rw [t.symm_apply_apply]
    exact sortedPairEquiv_lt hk hi _ _
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨i, rfl⟩ := t.surjective x
  obtain ⟨j, rfl⟩ := t.surjective y
  -- Having an index rules out `k = 0`; now `-1 : Fin k` is the last index.
  have : NeZero k := i.neZero
  have last (r : Fin k) (hr : (h (t r)).val < (t r).val) : r = -1 := by
    by_contra hn
    exact hr.not_gt (forward r ((lt_finRotate_iff_ne_neg_one r).2 hn))
  exact congrArg t <|
    (last i (Finset.mem_filter.mp hx).2).trans (last j (Finset.mem_filter.mp hy).2).symm

/-- A fixed-point-free involution, chosen before the coloring, with an almost
increasing matching from true to false for every alternating coloring. -/
theorem exists_sorted_pairs (hk : Fintype.card E = 2 * k) :
    ∃ p : Equiv.Perm E, (∀ x, p (p x) = x) ∧ (∀ x, p x ≠ x) ∧
      ∀ c : E → Bool, (∀ x, c (p x) = !(c x)) →
        ∃ h : {x // c x = true} ≃ {x // c x = false},
          (Finset.univ.filter (fun i => (h i).val < i.val)).card ≤ 1 :=
  ⟨sortedPairPerm hk, sortedPairPerm_involutive hk, sortedPairPerm_ne_self hk,
    sortedPairPerm_matching hk⟩

end Erdos184.Turns
