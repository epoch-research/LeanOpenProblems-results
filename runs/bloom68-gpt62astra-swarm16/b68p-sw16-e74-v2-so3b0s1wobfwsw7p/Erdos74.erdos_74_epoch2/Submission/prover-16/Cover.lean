import FormalConjecturesUtil

/-! # Two-coloring a set covered by finitely many balls -/
open SimpleGraph
namespace E74

/-- Universal size of a witness to failure of a 2-coloring for a union of `s` balls of radius `r`. -/
def coverBound (r s : ℕ) : ℕ := 2^s * (2*r+2)

private def turn : ℕ → Bool → Bool
  | 0, b => b
  | n + 1, b => !(turn n b)

private theorem turn_walk {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {W : Finset V} {c : V → Bool}
    (hc : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → c x ≠ c y)
    (hW : ∀ x ∈ p.support, x ∈ W) : c u = turn p.length (c v) := by
  induction p with
  | nil => rfl
  | @cons x y z h p ih =>
    have hx : x ∈ W := hW x (by simp)
    have hsub : ∀ w ∈ p.support, w ∈ W := fun w hw => hW w (by simp [hw])
    have hxy := hc x hx y (hsub _ p.start_mem_support) h
    have hv : c x = !(c y) := by cases h₁ : c x <;> cases h₂ : c y <;> simp_all
    simpa only [Walk.length_cons, turn, ← ih hsub] using hv

/-- A set covered by `s` balls has a 2-coloring as soon as all vertex sets up to a size
depending only on `s` and the common radius have one. The balls may be arbitrarily large. -/
theorem coverColor {V : Type*} (G : SimpleGraph V) (S : Set V) (T : Finset V) (r : ℕ)
    (hcov : ∀ x ∈ S, ∃ t ∈ T, ∃ p : G.Walk x t, p.length ≤ r)
    (hsmall : ∀ W : Finset V, W.card ≤ coverBound r T.card →
      ∃ c : V → Bool, ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → c x ≠ c y) :
    ∃ c : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
  classical
  by_contra! hbad
  have hr : ∀ x : S, ∃ t : T, ∃ p : G.Walk x.val t.val, p.length ≤ r := by
    intro x
    rcases hcov x x.property with ⟨t, ht, p, hp⟩
    exact ⟨⟨t, ht⟩, p, hp⟩
  choose t p hp using hr
  let C := (T → Bool)
  let base (a : C) (x : V) : Bool :=
    if hx : x ∈ S then turn (p ⟨x,hx⟩).length (a (t ⟨x,hx⟩)) else false
  have hb (a : C) : ∃ x y : S, G.Adj x.val y.val ∧ base a x.val = base a y.val := by
    rcases hbad (base a) with ⟨x, hx, y, hy, hxy, he⟩
    exact ⟨⟨x,hx⟩, ⟨y,hy⟩, hxy, he⟩
  choose x y hxy he using hb
  let A (a : C) : Finset V := (p (x a)).support.toFinset ∪ (p (y a)).support.toFinset
  let W := Finset.univ.biUnion A
  have hA (a : C) : (A a).card ≤ 2*r+2 := by
    have hx := (p (x a)).support.toFinset_card_le
    have hy := (p (y a)).support.toFinset_card_le
    rw [Walk.length_support] at hx hy
    calc
      (A a).card ≤ (p (x a)).support.toFinset.card + (p (y a)).support.toFinset.card := Finset.card_union_le _ _
      _ ≤ 2*r+2 := by have := hp (x a); have := hp (y a); omega
  have hW : W.card ≤ coverBound r T.card := by
    calc
      W.card ≤ ∑ a : C, (A a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : C, (2*r+2) := Finset.sum_le_sum fun a _ => hA a
      _ = coverBound r T.card := by simp [coverBound, C]
  obtain ⟨c, hc⟩ := hsmall W hW
  let a : C := fun u => c u.val
  have hAW (a : C) : A a ⊆ W := Finset.subset_biUnion_of_mem A (Finset.mem_univ a)
  have hpx : ∀ u ∈ (p (x a)).support, u ∈ W := fun u hu => hAW a <| Finset.mem_union_left _ (List.mem_toFinset.mpr hu)
  have hpy : ∀ u ∈ (p (y a)).support, u ∈ W := fun u hu => hAW a <| Finset.mem_union_right _ (List.mem_toFinset.mpr hu)
  apply hc (x a) (hpx _ (p _).start_mem_support) (y a) (hpy _ (p _).start_mem_support) (hxy a)
  calc
    c (x a) = base a (x a) := by simpa [base, (x a).property, a] using turn_walk (p (x a)) hc hpx
    _ = base a (y a) := he a
    _ = c (y a) := by symm; simpa [base, (y a).property, a] using turn_walk (p (y a)) hc hpy

end E74
