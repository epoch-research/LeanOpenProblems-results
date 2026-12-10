import Submission.Core

/-!
# Finite trees with large accepted mass at a prescribed positive height

Grafting a tree onto every accepted leaf adds heights and multiplies masses.
A self-grafting construction produces height-one trees whose masses tend to
one with an elementary explicit bound; no infinite probability space is used.
-/

namespace DSSCounterexample

open DecisionTree

/-- Replace every accepted leaf of the first tree by the second tree. -/
private def graft : DecisionTree → DecisionTree → DecisionTree
  | .leaf false, _ => .leaf false
  | .leaf true, s => s
  | .fork p m, s => .fork (graft p s) (graft m s)

private theorem tree_mass_bounds (t : DecisionTree) : 0 ≤ t.mass ∧ t.mass ≤ 1 := by
  induction t with
  | leaf b => cases b <;> norm_num [mass]
  | fork p m hp hm =>
    simp only [mass]
    constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]

private theorem graft_good (t s : DecisionTree) (h k : ℤ)
    (ht : t.Good h) (hs : s.Good k) : (graft t s).Good (h + k) := by
  induction t generalizing h with
  | leaf b =>
    cases b with
    | false => simp [graft, Good]
    | true =>
      have hh : h = 0 := ht rfl
      simpa [graft, hh] using hs
  | fork p m hp hm =>
    change (graft p s).Good ((h + k) - 1) ∧ (graft m s).Good ((h + k) + 1)
    constructor
    · convert hp (h - 1) ht.1 using 1
      ring
    · convert hm (h + 1) ht.2 using 1
      ring

private theorem graft_mass (t s : DecisionTree) :
    (graft t s).mass = t.mass * s.mass := by
  induction t with
  | leaf b => cases b <;> simp [graft, mass]
  | fork p m hp hm =>
    simp only [graft, mass, hp, hm]
    ring

private theorem graft_mass_lower (t s : DecisionTree) :
    t.mass + s.mass - 1 ≤ (graft t s).mass := by
  rw [graft_mass]
  nlinarith [mul_nonneg (sub_nonneg.mpr (tree_mass_bounds t).2)
    (sub_nonneg.mpr (tree_mass_bounds s).2)]

/-- One positive step succeeds immediately; after one negative step, two
independent copies of the previous tree supply the two missing positive steps. -/
private def unitTree : ℕ → DecisionTree
  | 0 => .leaf false
  | n + 1 => .fork (.leaf true) (graft (unitTree n) (unitTree n))

private theorem unitTree_good (n : ℕ) : (unitTree n).Good 1 := by
  induction n with
  | zero => simp [unitTree, Good]
  | succ n ih =>
    change (.leaf true : DecisionTree).Good (1 - 1) ∧
      (graft (unitTree n) (unitTree n)).Good (1 + 1)
    exact ⟨by simp [Good], graft_good _ _ 1 1 ih ih⟩

private theorem unitTree_mass_succ (n : ℕ) :
    (unitTree (n + 1)).mass = (1 + (unitTree n).mass ^ 2) / 2 := by
  simp [unitTree, mass, graft_mass, pow_two]

private theorem unitTree_mass_lower (n : ℕ) :
    (n : ℚ) / (n + 2) ≤ (unitTree n).mass := by
  induction n with
  | zero => norm_num [unitTree, mass]
  | succ n ih =>
    have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have hd : (0 : ℚ) < (n : ℚ) + 2 := by positivity
    have hb : (0 : ℚ) ≤ (n : ℚ) / (n + 2) := by positivity
    have hs : ((n : ℚ) / (n + 2)) ^ 2 ≤ (unitTree n).mass ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ih)
        (add_nonneg (tree_mass_bounds (unitTree n)).1 hb)]
    have heq :
        ((1 + ((n : ℚ) / (n + 2)) ^ 2) / 2) * ((n : ℚ) + 3) -
          ((n : ℚ) + 1) = 2 / ((n : ℚ) + 2) ^ 2 := by
      field_simp
      ring
    have hstep : ((n : ℚ) + 1) / ((n : ℚ) + 3) ≤
        (1 + ((n : ℚ) / (n + 2)) ^ 2) / 2 := by
      apply (div_le_iff₀ (by positivity : (0 : ℚ) < (n : ℚ) + 3)).mpr
      have hpos : (0 : ℚ) ≤ 2 / ((n : ℚ) + 2) ^ 2 := by positivity
      linarith
    rw [unitTree_mass_succ]
    push_cast
    rw [show (n : ℚ) + 1 + 2 = (n : ℚ) + 3 by ring]
    linarith only [hs, hstep]

/-- Concatenate a fixed number of height-one trees. -/
private def repeatTree (t : DecisionTree) : ℕ → DecisionTree
  | 0 => .leaf true
  | n + 1 => graft (repeatTree t n) t

private theorem repeatTree_good (t : DecisionTree) (ht : t.Good 1) (n : ℕ) :
    (repeatTree t n).Good (n : ℤ) := by
  induction n with
  | zero => simp [repeatTree, Good]
  | succ n ih =>
    simpa only [repeatTree, Nat.cast_add, Nat.cast_one] using
      graft_good (repeatTree t n) t (n : ℤ) 1 ih ht

private theorem repeatTree_mass_lower (t : DecisionTree) (n : ℕ) :
    1 - (n : ℚ) * (1 - t.mass) ≤ (repeatTree t n).mass := by
  induction n with
  | zero => simp [repeatTree, mass]
  | succ n ih =>
    have hg := graft_mass_lower (repeatTree t n) t
    simp only [repeatTree, Nat.cast_add, Nat.cast_one]
    linarith

/-- Every positive integral height is realized by a finite fair binary tree
whose accepted leaves have total mass strictly greater than one half. -/
theorem exists_good_tree (L : ℤ) (hL : 0 < L) :
    ∃ t : DecisionTree, t.Good L ∧ (1 / 2 : ℚ) < t.mass := by
  let m := L.toNat
  have hmL : (m : ℤ) = L := Int.toNat_of_nonneg (le_of_lt hL)
  refine ⟨repeatTree (unitTree (4 * m)) m, ?_, ?_⟩
  · simpa only [hmL] using repeatTree_good (unitTree (4 * m)) (unitTree_good _) m
  · have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    have hu := unitTree_mass_lower (4 * m)
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hu
    have hr := repeatTree_mass_lower (unitTree (4 * m)) m
    have hmul := mul_le_mul_of_nonneg_left hu hm
    have heq :
        1 - (m : ℚ) * (1 - (4 * (m : ℚ)) / (4 * (m : ℚ) + 2)) =
          1 / 2 + 1 / (4 * (m : ℚ) + 2) := by
      field_simp
      ring
    have hpos : (0 : ℚ) < 1 / (4 * (m : ℚ) + 2) := by positivity
    linarith

end DSSCounterexample
