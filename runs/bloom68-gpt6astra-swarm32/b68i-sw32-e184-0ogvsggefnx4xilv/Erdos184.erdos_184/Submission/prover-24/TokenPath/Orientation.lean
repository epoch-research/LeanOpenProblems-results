import Submission.TokenPath.Basic
import Submission.UniformCycleLift

/-!
# Orienting stored paths without changing their immutable metadata

An unordered endpoint key suffices to orient a stored token along a chosen
auxiliary edge. Reversal preserves its exact original edge set and its strict
interior vertices. The last section proves that the unordered edge keys of a
simple cyclic vertex sequence of length at least three are distinct.
-/

namespace TokenPath

variable {V : Type*} {T : Type*} {G : SimpleGraph V} {l n : ℕ}

namespace PathData

variable (D : PathData G T l)

/-- Keep a path if it already starts at `a`, and reverse it otherwise. -/
noncomputable def orientedPath (t : T) (a : V) (j : Fin (l + 1)) : V := by
  classical
  exact if D.path t 0 = a then D.path t j else D.path t j.rev

theorem orientedPath_injective (t : T) (a : V) :
    Function.Injective (D.orientedPath t a) := by
  classical
  intro i j hij
  unfold orientedPath at hij
  split_ifs at hij with h
  · exact D.injective t hij
  · exact Fin.rev_injective (D.injective t hij)

theorem orientedPath_adjacent (t : T) (a : V) (j : Fin l) :
    G.Adj (D.orientedPath t a j.castSucc) (D.orientedPath t a j.succ) := by
  classical
  by_cases h : D.path t 0 = a
  · simpa only [orientedPath, if_pos h] using D.adjacent t j
  · simpa only [orientedPath, if_neg h, Fin.rev_castSucc, Fin.rev_succ]
      using (D.adjacent t j.rev).symm

/-- An oriented path has the requested first endpoint when the unordered key matches. -/
theorem orientedPath_zero (t : T) {a b : V} (hkey : D.key t = s(a, b)) :
    D.orientedPath t a 0 = a := by
  classical
  unfold orientedPath
  split_ifs with h
  · exact h
  · rw [Fin.rev_zero]
    rcases Sym2.eq_iff.mp hkey with hf | hr
    · exact (h hf.1).elim
    · exact hr.2

/-- The other endpoint is also forced by the unordered key. -/
theorem orientedPath_last (t : T) {a b : V} (hkey : D.key t = s(a, b)) :
    D.orientedPath t a (Fin.last l) = b := by
  classical
  unfold orientedPath
  split_ifs with h
  · rcases Sym2.eq_iff.mp hkey with hf | hr
    · exact hf.2
    · exact hr.2.trans (h.symm.trans hr.1)
  · rw [Fin.rev_last]
    rcases Sym2.eq_iff.mp hkey with hf | hr
    · exact (h hf.1).elim
    · exact hr.1

/-- Orientation does not change even a single edge in the token's resource ledger. -/
theorem orientedPath_edges (t : T) (a : V) :
    Set.range (fun j : Fin l =>
      s(D.orientedPath t a j.castSucc, D.orientedPath t a j.succ)) =
        (D.resources t : Set (Sym2 V)) := by
  classical
  by_cases h : D.path t 0 = a
  · ext e
    simp only [Set.mem_range, Finset.mem_coe, D.mem_resources_iff,
      orientedPath, if_pos h]
  · ext e
    constructor
    · rintro ⟨j, hj⟩
      apply (D.mem_resources t e).mpr
      refine ⟨j.rev, ?_⟩
      calc
        D.edge t j.rev = s(D.path t j.rev.succ, D.path t j.rev.castSucc) :=
          Sym2.eq_swap
        _ = e := by
          simpa only [orientedPath, if_neg h, Fin.rev_castSucc, Fin.rev_succ] using hj
    · intro he
      obtain ⟨j, rfl⟩ := (D.mem_resources t e).mp he
      refine ⟨j.rev, ?_⟩
      simp only [orientedPath, if_neg h, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev, edge]
      exact Sym2.eq_swap

/-- Reorientation preserves the exact set of strict interior vertices. -/
theorem orientedPath_interior (t : T) (a : V) :
    {x | ∃ j : Fin (l + 1), 0 < j.val ∧ j.val < l ∧ D.orientedPath t a j = x} =
      (D.labels t : Set V) := by
  classical
  ext x
  rw [Finset.mem_coe, D.mem_labels]
  by_cases h : D.path t 0 = a
  · simp only [Set.mem_ofPred_eq, orientedPath, if_pos h]
  · constructor
    · rintro ⟨j, hj0, hjl, hj⟩
      refine ⟨j.rev, ?_, ?_, ?_⟩
      · simp only [Fin.val_rev]; omega
      · simp only [Fin.val_rev]; omega
      · simpa only [orientedPath, if_neg h] using hj
    · rintro ⟨j, hj0, hjl, hj⟩
      refine ⟨j.rev, ?_, ?_, ?_⟩
      · simp only [Fin.val_rev]; omega
      · simp only [Fin.val_rev]; omega
      · simpa only [orientedPath, if_neg h, Fin.rev_rev] using hj

end PathData

private theorem rotate_val (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  let := i.neZero
  simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- A cyclic index of size at least three cannot return after just two advances. -/
theorem rotate_rotate_ne (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [rotate_val, rotate_val] at hv
  have hi := i.isLt
  have hmod : (i.val + 1) % n = if i.val + 1 < n then i.val + 1 else 0 := by
    by_cases hlt : i.val + 1 < n
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · have heq : i.val + 1 = n := by omega
      simp [heq]
  rw [hmod] at hv
  split_ifs at hv with hi1
  · by_cases hi2 : i.val + 1 + 1 < n
    · rw [Nat.mod_eq_of_lt hi2] at hv
      omega
    · have heq : i.val + 1 + 1 = n := by omega
      rw [heq, Nat.mod_self] at hv
      omega
  · have h1 : 1 < n := by omega
    simp only [zero_add, Nat.mod_eq_of_lt h1] at hv
    omega

/-- The unordered edges around an injective cyclic vertex sequence are distinct.
The restriction `3 ≤ n` excludes the repeated unordered edge of a two-cycle. -/
theorem cyclicKey_injective (hn : 3 ≤ n) {q : Fin n → V}
    (hq : Function.Injective q) :
    Function.Injective (fun i => s(q i, q (finRotate n i))) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with h | h
  · exact hq h.1
  · have h₁ := hq h.1
    have h₂ := hq h.2
    have hbad : finRotate n (finRotate n i) = i := by rw [h₂, ← h₁]
    exact (rotate_rotate_ne hn i hbad).elim

/-- Cyclic key matching already implies distinct selected tokens. No injectivity
hypothesis on all stored tokens or on the complete metadata is needed. -/
theorem token_injective_of_cyclic_keys (D : PathData G T l) (hn : 3 ≤ n)
    {q : Fin n → V} (hq : Function.Injective q) (t : Fin n → T)
    (hkey : ∀ i, D.key (t i) = s(q i, q (finRotate n i))) :
    Function.Injective t := by
  intro i j hij
  apply cyclicKey_injective hn hq
  exact (hkey i).symm.trans ((congrArg D.key hij).trans (hkey j))

end TokenPath
