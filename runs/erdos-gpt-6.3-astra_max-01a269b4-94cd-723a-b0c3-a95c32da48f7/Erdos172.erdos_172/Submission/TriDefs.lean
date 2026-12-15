import Submission.CouplingDefs

/-!
# Triangular sums of products

For the row at index `n`, we allow a translated product on `A ∪ {n}`.
Each summand translates by a product on a set `B` strictly between `A` and
`n`, with at least two more elements than `A`. Coefficients give room to
rescale earlier entries in the inductive step.
-/

namespace Erdos172.Tri
open Finset

def Allowed (n : ℕ) (A B : Finset ℕ) : Prop :=
  B ⊆ range n ∧ A.card + 2 ≤ B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a < b

def coeff (x : ℕ → ℤ) (A : Finset ℕ) (c : ℕ) : ℤ := (c:ℤ) * ∏ a ∈ A, x a

def Next {K : Type} (n C : ℕ) (χ : ℤ → K) (x : ℕ → ℤ) (y : ℤ) : Prop :=
  ∀ A ⊆ range n, ∀ c : ℕ, 0 < c → c ≤ C →
    ∀ T : Finset (Finset ℕ), (∀ B ∈ T, Allowed n A B) →
    ∀ d : Finset ℕ → ℕ, (∀ B ∈ T, d B ≤ C) →
      χ (coeff x A c * y + ∑ B ∈ T, coeff x B (d B)) = χ (coeff x A c * y)

def Good {K : Type} (n C : ℕ) (χ : ℤ → K) (x : ℕ → ℤ) : Prop :=
  ∀ i < n, Next i C χ x (x i)

/-- Cumulative product, *including* the current level. -/
def run (m : ℕ → ℕ) (i : ℕ) : ℕ := ∏ j ∈ range (i+1), m j

/-- The scalar coefficients `k` are rescaled by cumulative products of the steps. -/
def grow (k t : ℕ → ℕ) (i : ℕ) : ℕ := k i * run t i

/-- Our tuple is constructed from a common multiple `D`, bounded coefficients
`k i`, and the successive factors `m i` of one path in a prefix tree. -/
def pattern (D : ℕ) (k m : ℕ → ℕ) (i : ℕ) : ℤ :=
  (D:ℤ) * (k i:ℤ) * (run m i:ℤ)

/-- A direction records the anchor and one possible summand. -/
@[ext] structure Dir (n C : ℕ) where
  A : Finset ℕ
  B : Finset ℕ
  c : ℕ
  ha : A ⊆ range n
  hb : Allowed n A B
  hp : 0 < c
  hc : c ≤ C
  deriving DecidableEq

noncomputable instance {n C : ℕ} : Fintype (Dir n C) := by
  let e (x : Dir n C) : (range n).powerset × (range n).powerset × Fin (C+1) :=
    (⟨x.A, mem_powerset.mpr x.ha⟩, ⟨x.B, mem_powerset.mpr x.hb.1⟩, ⟨x.c, Nat.lt_succ_of_le x.hc⟩)
  apply Fintype.ofInjective e
  intro x y h
  exact Dir.ext (congrArg (fun p ↦ p.1.val) h) (congrArg (fun p ↦ p.2.1.val) h)
    (congrArg (fun p ↦ p.2.2.val) h)

noncomputable def shifts (n C : ℕ) : Finset (Dir n C → ℤ) :=
  Fintype.piFinset fun _ ↦ (range (C+1)).image (fun a : ℕ ↦ (a:ℤ))

variable {n C : ℕ}

def countFrom (i : ℕ) (A : Finset ℕ) : ℕ := (A.filter (i ≤ ·)).card

/-- Exponent of each cumulative-product factor in the quotient of products. -/
def weight (i : ℕ) (x : Dir n C) : ℕ := countFrom i x.B - countFrom i x.A

/-- Either `A` is exhausted by level `i`, or the whole of `B` still lies ahead. -/
private lemma separated (i : ℕ) (x : Dir n C) :
    countFrom i x.A = 0 ∨ countFrom i x.A < countFrom i x.B := by
  by_cases h : ∃ a ∈ x.A, i ≤ a
  · obtain ⟨a, ha, hia⟩ := h
    have hB : countFrom i x.B = x.B.card := congrArg card
      (filter_eq_self.mpr fun b hb ↦ hia.trans (x.hb.2.2 a ha b hb).le)
    right
    rw [hB]
    have hc : countFrom i x.A ≤ x.A.card := card_filter_le ..
    have := x.hb.2.1
    omega
  · left
    unfold countFrom
    rw [filter_eq_empty_iff.mpr (fun a ha hle ↦ h ⟨a,ha,hle⟩), card_empty]

lemma count_weight (i : ℕ) (x : Dir n C) :
    countFrom i x.A + weight i x = countFrom i x.B := by
  apply Nat.add_sub_of_le
  rcases separated i x with h|h <;> omega

lemma weight_le (i : ℕ) (x : Dir n C) : weight i x ≤ n := by
  have h : countFrom i x.B ≤ n :=
    (card_filter_le _ _).trans ((card_le_card x.hb.1).trans (card_range n).le)
  exact (Nat.sub_le ..).trans h

lemma active (i : ℕ) (x : Dir n C) : weight i x ≠ 0 ↔ ∃ b ∈ x.B, i ≤ b := by
  have he : (∃ b ∈ x.B, i ≤ b) ↔ 0 < countFrom i x.B := by
    simp [countFrom, card_pos, Finset.Nonempty]
  rw [he]
  unfold weight
  rcases separated i x with h|h <;> omega

lemma inactive (i j : ℕ) (h : i ≤ j) (x : Dir n C) (hx : weight i x = 0) :
    weight j x = 0 := by
  by_contra hj
  obtain ⟨b, hb, hjb⟩ := (active j x).mp hj
  exact (active i x).mpr ⟨b,hb,h.trans hjb⟩ hx

end Erdos172.Tri
