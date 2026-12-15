import Submission.A.Case

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu

namespace CasesAux

/-- Edge tests take the intersection, the three centers, and their minimum gap. -/
abbrev Test := Pt → Pt → Pt → Pt → ℝ → Prop

def every (T : Test) (d : Draw) (E : System) :=
  ∀ e ∈ E, T (d.p e) (d.x e) (d.y e) (d.z e) (d.g e)

def fork (T U : Test) : Test := fun p a b c g => T p a b c g ∨ U p a b c g

def turn (T : Test) : Test := fun p a b c g => T p b c a g

def anyTurn (T : Test) := fork T (fork (turn T) (turn (turn T)))

lemma branch {T U : Test} (h : Dense (every (fork T U))) :
    Dense (every T) ∨ Dense (every U) := by
  apply h.either
  intro d E _ _ hp
  refine ⟨fun e => T (d.p e) (d.x e) (d.y e) (d.z e) (d.g e), ?_⟩
  intro F hs _
  exact ⟨fun ht => ht, fun ht e he => Or.resolve_left (hp e (hs he)) (ht e he)⟩

lemma rotate {T : Test} (h : Dense (every (turn T))) : Dense (every T) := by
  apply h.rot
  intro d E _ _ hp e he
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
  change T (d.p t) (d.y t) (d.z t) (d.x t) (gap (d.p t) (d.y t) (d.z t) (d.x t))
  have cyc (p a b c : Pt) : gap p b c a = gap p a b c := by
    simp only [gap, min_comm, min_left_comm]
  rw [cyc]
  exact hp t ht

lemma chooseTurn {T : Test} (h : Dense (every (anyTurn T))) : Dense (every T) := by
  unfold anyTurn at h
  rcases branch h with h | h
  · exact h
  rcases branch h with h | h
  · exact rotate h
  · exact rotate (rotate h)

def minimum : Test := fun p a b _ g => g = ang p a b

def near : Test := fun _ a b _ g => len (a-b) ≤ 10000*g

def opposite : Test := fun p a b c g => len (a+b-2•p) ≤ 2*g ∧
    1000*g ≤ ang p a c ∧ 1000*g ≤ ang p b c

lemma hasMinimum (p a b c : Pt) : anyTurn minimum p a b c (gap p a b c) := by
  change gap p a b c = ang p a b ∨ gap p a b c = ang p b c ∨ gap p a b c = ang p c a
  simp only [gap, min_def]
  split_ifs <;> simp

variable {p a b c : Pt} {g : ℝ}

lemma short_or_anti (ha : eqOne a p) (hb : eqOne b p) :
    len (a-b) ≤ 2 * ang p a b ∨ len (a+b-2•p) ≤ 2 * ang p a b := by
  rw [ang_prod ha hb]
  by_cases h : 1 ≤ len (a+b-2•p)
  · exact Or.inl (le_mul_of_one_le_right (len_nn _) h)
  · right
    apply le_mul_of_one_le_left (len_nn _)
    nlinarith only [chord ha hb, h, len_nn (a-b), len_nn (a+b-2•p)]

/-- If both b and c are almost antipodal to a, they are near one another. -/
lemma short_of_small (hg : 0 < g) (ha : eqOne a p) (hc : eqOne c p)
    (hab : len (a+b-2•p) ≤ 2*g) (hac : ang p a c < 1000*g) :
    len (a-c) ≤ 10000*g ∨ len (b-c) ≤ 10000*g := by
  rcases short_or_anti ha hc with h | h
  · left; linarith only [hg, hac, h]
  · right
    have ht := tri (a+b-2•p) 0 (a+c-2•p)
    rw [show a+b-2•p-(a+c-2•p) = b-c by abel, sub_zero, len_sub 0, sub_zero] at ht
    linarith only [hg, ht, hac, h, hab]

lemma classify (h : Regular p a b c) (hg : 0 < g) (hm : g = ang p a b) :
    fork (anyTurn near) opposite p a b c g := by
  by_cases hab : len (a-b) ≤ 10000*g
  · exact Or.inl (Or.inl hab)
  have anti : len (a+b-2•p) ≤ 2*g := by
    rcases short_or_anti h.ia h.ib with hs | ho
    · exfalso; apply hab; linarith only [hs, hg, hm]
    · rwa [hm]
  by_cases hac : 1000*g ≤ ang p a c
  · by_cases hbc : 1000*g ≤ ang p b c
    · exact Or.inr ⟨anti,hac,hbc⟩
    · rw [add_comm a b] at anti
      have hs := short_of_small hg h.ib h.ic anti (lt_of_not_ge hbc)
      rw [len_sub a c] at hs
      exact Or.inl (Or.inr hs)
  · have hs := short_of_small hg h.ia h.ic anti (lt_of_not_ge hac)
    rw [len_sub a c] at hs
    exact Or.inl (Or.inr hs.symm)

end CasesAux

open CasesAux in
theorem cases (h : Dense (fun _ _ => True)) : Dense (Same 10000) ∨ Dense Opp := by
  have hm : Dense (every minimum) := by
    apply chooseTurn
    apply h.imp
    intro d E _ _ _ e _
    exact hasMinimum (d.p e) (d.x e) (d.y e) (d.z e)
  have hc : Dense (every (fork (anyTurn near) opposite)) := by
    apply hm.imp
    intro d E hg _ hp e he
    exact classify (hg.reg e he) (gap_pos (hg.reg e he)) (hp e he)
  exact (branch hc).imp chooseTurn id

end Erdos104.A
