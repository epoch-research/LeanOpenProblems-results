import FormalConjecturesUtil
import Mathlib

/-!
# A conditional bridge from finite colorings to the exact `hypergraphRamsey` target

The hypotheses include both a putative clique-free coloring and nonemptiness
of the defining Ramsey set.  They are not asserted without proof.  In
particular this module does not prove or disprove Erdős 564.
-/

namespace Erdos564Research.RamseyBridge

open Combinatorics Real Filter

def RamseyAt (r n m : ℕ) : Prop :=
  ∀ (c : Finset (Fin m) → Bool), ∃ (S : Finset (Fin m)), S.card = n ∧
    ∃ (color : Bool), ∀ (e : Finset (Fin m)), e ⊆ S → e.card = r → c e = color

def RamseySet (r n : ℕ) : Set ℕ := {m | RamseyAt r n m}

/-- Ramsey arrow properties are monotone under enlarging the ambient vertex set. -/
theorem ramseyAt_mono {r n m M : ℕ} (hm : m ≤ M) (h : RamseyAt r n m) :
    RamseyAt r n M := by
  classical
  intro c
  let emb : Fin m ↪ Fin M := Fin.castLEEmb hm
  obtain ⟨S, hcard, color, hmono⟩ := h (fun e => c (e.map emb))
  refine ⟨S.map emb, by simpa using hcard, color, ?_⟩
  intro e he hecard
  obtain ⟨e', he', rfl⟩ := Finset.subset_map_iff.mp he
  exact hmono e' he' (by simpa using hecard)

/-- A bad coloring on `m` vertices forces `m < R_r(n)`, provided the defining
set is nonempty. The nonemptiness cannot be silently discarded because `sInf ∅`
in `ℕ` is zero. -/
theorem bad_coloring_lt {r n m : ℕ} (hne : (RamseySet r n).Nonempty)
    (c : Finset (Fin m) → Bool)
    (hbad : ¬ ∃ (S : Finset (Fin m)), S.card = n ∧
      ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = r → c e = color) :
    m < hypergraphRamsey r n := by
  by_contra hnot
  have hm : hypergraphRamsey r n ≤ m := by omega
  have hat : RamseyAt r n (hypergraphRamsey r n) := by
    change sInf (RamseySet r n) ∈ RamseySet r n
    exact Nat.sInf_mem hne
  exact hbad (ramseyAt_mono hm hat c)

/-- If one supplies the required large clique-free finite colorings, the exact
real-valued eventual inequality in `Submission/Spec.lean` follows. -/
theorem target_from_finite_colorings (c : ℝ) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (coloring : Finset (Fin m) → Bool),
      (RamseySet 3 n).Nonempty ∧
      (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ m ∧
      ¬ ∃ (S : Finset (Fin m)), S.card = n ∧
        ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → coloring e = color) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ hypergraphRamsey 3 n := by
  refine ⟨c, hc, h.mono ?_⟩
  intro n hn
  obtain ⟨m, coloring, hne, hlower, hbad⟩ := hn
  have hlt := bad_coloring_lt hne coloring hbad
  have hcast : (m : ℝ) ≤ (hypergraphRamsey 3 n : ℝ) := by exact_mod_cast hlt.le
  exact hlower.trans hcast

#print axioms ramseyAt_mono
#print axioms bad_coloring_lt
#print axioms target_from_finite_colorings

end Erdos564Research.RamseyBridge
