import FormalConjecturesUtil

/-! Immutable physical digit masks, stage windows, and thinned point keys. -/
namespace Erdos66.Geom
open Finset
/-- Prefix product of `q`; stages are zero based. -/
def P (q : ℕ → ℕ) (j : ℕ) : ℕ := ∏ i ∈ range j, q i
def digit (q : ℕ → ℕ) (i a : ℕ) : ℕ := a / P q i % q i
@[simp] theorem P_zero (q : ℕ → ℕ) : P q 0 = 1 := by simp [P]
@[simp] theorem P_succ (q : ℕ → ℕ) (i : ℕ) : P q (i+1) = P q i * q i := by
  simp [P, prod_range_succ]
lemma P_pos {q : ℕ → ℕ} (h : ∀ f, 0 < q f) (j : ℕ) : 0 < P q j :=
  Finset.prod_pos (fun _ _ => h _)
lemma P_dvd {q : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b) : P q a ∣ P q b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih => rw [P_succ]; exact dvd_mul_of_dvd_left ih _
/-- Local masks on `[0,M f)` with an immutable label digit in `[0,K f)`.
Codes in active factors remember any needed guard digits and the raw branch color. -/
structure Layout where
  M : ℕ → ℕ
  K : ℕ → ℕ
  hM : ∀ f, 0 < M f
  hK : ∀ f, 0 < K f
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  stage : ℕ → ℕ
  allowed : ℕ → ℕ → ℕ → Prop
  code : ℕ → ℕ → ℕ → ℕ
namespace Layout
variable (A : Layout)
def liveAt (t a : ℕ) : Prop := ∀ f, A.lo t ≤ f → f < A.hi t →
  A.allowed f (digit A.K f a) (digit A.M f a)
def live (a : ℕ) : Prop := A.liveAt (A.stage a) a
/-- The full bottom and top coordinates guard one extreme active factor on each side. -/
def lowEd (t : ℕ) := min (A.hi t) (A.lo t + 1)
def highEd (t : ℕ) := max (A.lo t) (A.hi t - 1)
structure Key where
  stage : ℕ
  bottom : ℕ
  top : ℕ
  code : ℕ → ℕ
/-- Record inactive cells by the same zero marker, even if their raw code is nonzero. -/
def keyAt (t a : ℕ) : Key where
  stage := t
  bottom := a % P A.M (A.lowEd t)
  top := a / P A.M (A.highEd t)
  code f := if A.lo t ≤ f ∧ f < A.hi t then
              A.code f (digit A.K f a) (digit A.M f a) else 0
def key (a : ℕ) : Key := A.keyAt (A.stage a) a
end Layout
end Erdos66.Geom
