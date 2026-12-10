import Submission.SeamGeom

noncomputable section
namespace Erdos66.Geom
open Finset
namespace Layout
/-- Local ordered digit pair with incoming physical carry `c`, actual target digit `t`,
labels fixed on both endpoints. Outgoing physical carry left free. -/
def fiber (A : Layout) (f i j t c : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (A.M f)) ×ˢ (range (A.M f))).filter fun z =>
    (z.1+z.2+c) % A.M f = t ∧ A.allowed f i z.1 ∧ A.allowed f j z.2
/-- Codes, and carry to the next position. -/
def obs (A : Layout) (f i j c : ℕ) (z : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (A.code f i z.1,A.code f j z.2,(z.1+z.2+c) / A.M f)
def row (A : Layout) (f i j t c : ℕ) : Multiset (ℕ × ℕ × ℕ) :=
  (A.fiber f i j t c).val.map (A.obs f i j c)
/-- Local matching test. Only the *first* endpoint's code is fixed. -/
def reg (A : Layout) (f i j t c α : ℕ) : Prop :=
  ((A.fiber f i j t c).filter fun z => A.code f i z.1 = α).card ≤ 1
/-- Value suffices for all label pairs that can occur at this tag and physical digit. -/
def Compatible (A : Layout) (f h i j : ℕ) : Prop :=
  i < A.K f ∧ j < A.K f ∧ ∃ e ≤ 1, (i+j+e) % A.K f = h
/-- Two-label/carry table, cut down to legitimate label pairs at tag-target `h`.
Only O(K) entries can be nonempty; its range cardinality is the signature cost. -/
def tab (A : Layout) (f h t : ℕ) : ℕ → ℕ → ℕ → Multiset (ℕ × ℕ × ℕ) := by
  classical
  exact fun i j c => if A.Compatible f h i j ∧ c ≤ 1 then A.row f i j t c else 0
lemma mem_fiber {A : Layout} {f i j t c d e : ℕ} :
    (d,e) ∈ A.fiber f i j t c ↔ d<A.M f ∧ e<A.M f ∧ (d+e+c) % A.M f = t ∧
        A.allowed f i d ∧ A.allowed f j e := by
  classical
  simp [fiber, and_assoc]
end Layout
end Erdos66.Geom
