import Submission.QuadraticLower.RamseyBridge
import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal

/-!
# Finiteness of the 3-uniform Ramsey number

This is a coarse elementary finite Ramsey argument.  It exists to discharge
the nonempty-set hypothesis in `RamseyBridge`; it gives no new asymptotic
lower bound.
-/

namespace Erdos564Research.FiniteRamsey

open Erdos564Research.RamseyBridge

/-- Off-diagonal finite 3-uniform arrow property, on every sufficiently large
subset of every finite ambient order. -/
def OffProp (N s t : ℕ) : Prop :=
  ∀ {m : ℕ} (c : Finset (Fin m) → Bool) (V : Finset (Fin m)), N ≤ V.card →
    (∃ S ⊆ V, S.card = s ∧ ∀ e ⊆ S, e.card = 3 → c e = false) ∨
    (∃ S ⊆ V, S.card = t ∧ ∀ e ⊆ S, e.card = 3 → c e = true)

theorem zero_left (N t : ℕ) : OffProp N 0 t := by
  intro m c V _
  left
  refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
  intro e he hecard
  have he' : e = ∅ := Finset.subset_empty.mp he
  simp [he'] at hecard

theorem zero_right (N s : ℕ) : OffProp N s 0 := by
  intro m c V _
  right
  refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
  intro e he hecard
  have he' : e = ∅ := Finset.subset_empty.mp he
  simp [he'] at hecard

/-- If all pairs in `P` give the target color when joined with `v`, then a
monochromatic triple set in `P` remains monochromatic after adding `v`. -/
theorem extend_root {m : ℕ} (c : Finset (Fin m) → Bool) (P S : Finset (Fin m))
    (v : Fin m) (color : Bool) (hSP : S ⊆ P)
    (hpair : ∀ e ⊆ P, e.card = 2 → c (insert v e) = color)
    (htri : ∀ e ⊆ S, e.card = 3 → c e = color) :
    ∀ e ⊆ insert v S, e.card = 3 → c e = color := by
  classical
  intro e he hecard
  by_cases hv : v ∈ e
  · have herase : e.erase v ⊆ S := by
      intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hx' := he (Finset.mem_erase.mp hx).2
      rcases Finset.mem_insert.mp hx' with h | h
      · exact (hne h).elim
      · exact h
    have hpaircard : (e.erase v).card = 2 := by
      have hcount := Finset.card_erase_add_one hv
      omega
    have hh := hpair (e.erase v) (herase.trans hSP) hpaircard
    simpa only [Finset.insert_erase hv] using hh
  · apply htri e ?_ hecard
    intro x hx
    rcases Finset.mem_insert.mp (he hx) with h | h
    · subst x
      exact (hv hx).elim
    · exact h

/-- A coarse recursion obtained by applying graph Ramsey to the link of one vertex. -/
theorem step {NL NR s t : ℕ}
    (hleft : OffProp NL s (t + 1)) (hright : OffProp NR (s + 1) t) :
    OffProp (4 ^ max NL NR + 1) (s + 1) (t + 1) := by
  classical
  intro m c V hV
  let Q := max NL NR
  have hnon : V.Nonempty := Finset.card_pos.mp
    ((Nat.zero_lt_succ (4 ^ max NL NR)).trans_le hV)
  obtain ⟨v, hv⟩ := hnon
  have hdel : 4 ^ Q ≤ (V.erase v).card := by
    have hcount := Finset.card_erase_add_one hv
    dsimp [Q] at *
    omega
  have hbin : Nat.choose (Q + Q) Q ≤ 4 ^ Q := by
    simpa [Nat.centralBinom, two_mul] using Nat.centralBinom_le_four_pow Q
  have hg : Combinatorics.Diagonal.HasRamseyProperty (4 ^ Q) Q Q :=
    Combinatorics.Diagonal.HasRamseyProperty.mono hbin
      (Combinatorics.Diagonal.hasRamseyProperty_choose Q Q)
  let gc : Finset (Fin m) → Bool := fun e => c (insert v e)
  rcases hg gc (V.erase v) hdel with ⟨P, hPV, hcard, hpair⟩ | ⟨P, hPV, hcard, hpair⟩
  · have hsize : NL ≤ P.card := by rw [hcard]; exact le_max_left _ _
    rcases hleft c P hsize with ⟨S, hSP, hS, htri⟩ | ⟨S, hSP, hS, htri⟩
    · left
      have hvP : v ∉ P := by
        intro hvP
        exact (Finset.mem_erase.mp (hPV hvP)).1 rfl
      have hvS : v ∉ S := fun h => hvP (hSP h)
      refine ⟨insert v S, ?_, ?_, ?_⟩
      · exact Finset.insert_subset_iff.mpr ⟨hv, hSP.trans (hPV.trans (Finset.erase_subset _ _))⟩
      · simp [Finset.card_insert_of_notMem hvS, hS]
      · exact extend_root c P S v false hSP hpair htri
    · right
      exact ⟨S, hSP.trans (hPV.trans (Finset.erase_subset _ _)), hS, htri⟩
  · have hsize : NR ≤ P.card := by rw [hcard]; exact le_max_right _ _
    rcases hright c P hsize with ⟨S, hSP, hS, htri⟩ | ⟨S, hSP, hS, htri⟩
    · left
      exact ⟨S, hSP.trans (hPV.trans (Finset.erase_subset _ _)), hS, htri⟩
    · right
      have hvP : v ∉ P := by
        intro hvP
        exact (Finset.mem_erase.mp (hPV hvP)).1 rfl
      have hvS : v ∉ S := fun h => hvP (hSP h)
      refine ⟨insert v S, ?_, ?_, ?_⟩
      · exact Finset.insert_subset_iff.mpr ⟨hv, hSP.trans (hPV.trans (Finset.erase_subset _ _))⟩
      · simp [Finset.card_insert_of_notMem hvS, hS]
      · exact extend_root c P S v true hSP hpair htri

/-- Finite 3-uniform off-diagonal Ramsey's theorem. -/
theorem off_exists (s t : ℕ) : ∃ N, OffProp N s t := by
  have main : ∀ k, ∀ s t, s + t = k → ∃ N, OffProp N s t := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro s t hst
      cases s with
      | zero => exact ⟨0, zero_left 0 t⟩
      | succ s =>
        cases t with
        | zero => exact ⟨0, zero_right 0 (s + 1)⟩
        | succ t =>
          obtain ⟨NL, hleft⟩ := ih (s + (t + 1)) (by omega) s (t + 1) rfl
          obtain ⟨NR, hright⟩ := ih ((s + 1) + t) (by omega) (s + 1) t rfl
          exact ⟨_, step hleft hright⟩
  exact main (s + t) s t rfl

/-- The defining set for `hypergraphRamsey 3 n` really is nonempty. -/
theorem ramseySet_nonempty (n : ℕ) : (RamseySet 3 n).Nonempty := by
  classical
  obtain ⟨N, h⟩ := off_exists n n
  refine ⟨N, ?_⟩
  intro c
  have hv : N ≤ (Finset.univ : Finset (Fin N)).card := by simp
  rcases h c Finset.univ hv with ⟨S, _, hS, hmono⟩ | ⟨S, _, hS, hmono⟩
  · exact ⟨S, hS, false, hmono⟩
  · exact ⟨S, hS, true, hmono⟩

/-- Unconditional form of the coloring-to-Ramsey-number bridge. -/
theorem bad_three_coloring_lt {n m : ℕ} (c : Finset (Fin m) → Bool)
    (hbad : ¬ ∃ (S : Finset (Fin m)), S.card = n ∧
      ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → c e = color) :
    m < Combinatorics.hypergraphRamsey 3 n :=
  bad_coloring_lt (ramseySet_nonempty n) c hbad

/-- Exact finite equivalence between a clique-free coloring and `m < R₃(n)`. -/
theorem exists_bad_three_iff_lt (n m : ℕ) :
    (∃ c : Finset (Fin m) → Bool,
      ¬ ∃ (S : Finset (Fin m)), S.card = n ∧
        ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → c e = color) ↔
    m < Combinatorics.hypergraphRamsey 3 n := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    exact bad_three_coloring_lt c hc
  · intro hm
    have hn : m ∉ RamseySet 3 n := by
      apply Nat.notMem_of_lt_sInf
      exact hm
    change ¬ RamseyAt 3 n m at hn
    exact not_forall.mp hn

/-- The exact target follows from a hypothetical eventual family of finite
clique-free colorings of the stated size. -/
theorem target_from_clique_free (c : ℝ) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in Filter.atTop, ∃ (m : ℕ) (coloring : Finset (Fin m) → Bool),
      (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ m ∧
      ¬ ∃ (S : Finset (Fin m)), S.card = n ∧
        ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → coloring e = color) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ Combinatorics.hypergraphRamsey 3 n := by
  apply target_from_finite_colorings c hc
  filter_upwards [h] with n hn
  obtain ⟨m, coloring, hsize, hbad⟩ := hn
  exact ⟨m, coloring, ramseySet_nonempty n, hsize, hbad⟩

#print axioms off_exists
#print axioms ramseySet_nonempty
#print axioms bad_three_coloring_lt
#print axioms exists_bad_three_iff_lt
#print axioms target_from_clique_free

end Erdos564Research.FiniteRamsey
