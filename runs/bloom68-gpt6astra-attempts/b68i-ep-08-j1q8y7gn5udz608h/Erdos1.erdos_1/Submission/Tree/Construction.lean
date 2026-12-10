import Submission.Tree.Sequence
import Submission.Tree.Lifting

/-!
# Bounded averaging representatives at square heights

The auxiliary tree's roots at a height-`r` cut satisfy a division-free bound:
multiplying by `mass r` bounds them by `codeSize r * mass (r + d)`.
The larger child scale is `2 * mass (r + d)`, which matches the recurrence
for `mass`. The square-height sequence comparison then gives a cut bound of
`2 * r * codeSize (r * r)`, sufficient for the bounded integer averaging lift.
-/

namespace ErdosTree

namespace CutRootBound

/-- Increasing the bound preserves a cut-root bound. -/
theorem mono {r d : ℕ} {A B : ℤ} {w : Tree (r + d) ℤ}
    (hw : CutRootBound r d A w) (hAB : A ≤ B) : CutRootBound r d B w := by
  induction d with
  | zero => exact hw.trans hAB
  | succ d ih => exact ⟨ih hw.1, ih hw.2⟩

/-- Nonnegative scaling preserves a cut-root bound. -/
theorem map_mul {r d : ℕ} {B c : ℤ} {w : Tree (r + d) ℤ}
    (hw : CutRootBound r d B w) (hc : 0 ≤ c) :
    CutRootBound r d (c * B) (Tree.map (c * ·) w) := by
  induction d with
  | zero =>
    change (Tree.map (c * ·) w).root ≤ c * B
    rw [Tree.root_map]
    exact mul_le_mul_of_nonneg_left hw hc
  | succ d ih => exact ⟨ih hw.1, ih hw.2⟩

/-- A strictly positive common scale can be canceled from a cut-root bound. -/
theorem of_map_mul {r d : ℕ} {B c : ℤ} {w : Tree (r + d) ℤ}
    (hw : CutRootBound r d (c * B) (Tree.map (c * ·) w)) (hc : 0 < c) :
    CutRootBound r d B w := by
  induction d with
  | zero =>
    change (Tree.map (c * ·) w).root ≤ c * B at hw
    rw [Tree.root_map] at hw
    exact le_of_mul_le_mul_left hw hc
  | succ d ih => exact ⟨ih hw.1, ih hw.2⟩

end CutRootBound

/-- Division-free form of the auxiliary cut bound: each height-`r` subtree
root, multiplied by `mass r`, is at most `codeSize r * mass (r + d)`. -/
theorem auxiliary_cutRootBound_cross (r d : ℕ) :
    CutRootBound r d ((codeSize r : ℤ) * mass (r + d))
      (Tree.map ((mass r : ℤ) * ·) (auxiliary (r + d))) := by
  induction d with
  | zero =>
    simp only [Nat.add_zero, cutRootBound_zero, Tree.root_map, auxiliary_root]
    exact le_of_eq (mul_comm _ _)
  | succ d ih =>
    have hm : (0 : ℤ) < mass (r + d) := by exact_mod_cast mass_pos (r + d)
    have hqm : (codeSize (r + d) : ℤ) < mass (r + d) := by
      exact_mod_cast codeSize_lt_mass (r + d)
    have hL : 0 ≤ 2 * ((mass (r + d) : ℤ) - codeSize (r + d)) := by omega
    have hR : 0 ≤ 2 * (mass (r + d) : ℤ) := by positivity
    have hLR : 2 * ((mass (r + d) : ℤ) - codeSize (r + d)) ≤
        2 * (mass (r + d) : ℤ) := by
      have hq : (0 : ℤ) ≤ codeSize (r + d) := by positivity
      omega
    have hB : 0 ≤ (codeSize r : ℤ) * mass (r + d) := by positivity
    have hmass : (mass (r + (d + 1)) : ℤ) = 2 * (mass (r + d) : ℤ) ^ 2 := by
      exact_mod_cast mass_succ (r + d)
    have hright : (2 * (mass (r + d) : ℤ)) *
        ((codeSize r : ℤ) * mass (r + d)) =
        (codeSize r : ℤ) * mass (r + (d + 1)) := by
      rw [hmass]
      ring
    have hleft : (2 * ((mass (r + d) : ℤ) - codeSize (r + d))) *
        ((codeSize r : ℤ) * mass (r + d)) ≤
        (codeSize r : ℤ) * mass (r + (d + 1)) := by
      calc
        _ ≤ (2 * (mass (r + d) : ℤ)) *
            ((codeSize r : ℤ) * mass (r + d)) := mul_le_mul_of_nonneg_right hLR hB
        _ = _ := hright
    change
      CutRootBound r d ((codeSize r : ℤ) * mass (r + (d + 1)))
        (Tree.map ((mass r : ℤ) * ·)
          (Tree.map (2 * ((mass (r + d) : ℤ) - codeSize (r + d)) * ·)
            (auxiliary (r + d)))) ∧
      CutRootBound r d ((codeSize r : ℤ) * mass (r + (d + 1)))
        (Tree.map ((mass r : ℤ) * ·)
          (Tree.map (2 * (mass (r + d) : ℤ) * ·) (auxiliary (r + d))))
    constructor
    · simpa only [Tree.map_map, Function.comp_def, mul_left_comm] using
        (ih.map_mul hL).mono hleft
    · simpa only [Tree.map_map, Function.comp_def, mul_left_comm] using
        (ih.map_mul hR).mono hright.le

/-- Any cross-multiplied sequence comparison gives an unscaled cut bound. -/
theorem auxiliary_cutRootBound_of_comparison (r d : ℕ) (D : ℤ)
    (hcomp : (codeSize r : ℤ) * mass (r + d) ≤
      D * codeSize (r + d) * mass r) :
    CutRootBound r d (D * codeSize (r + d)) (auxiliary (r + d)) := by
  apply CutRootBound.of_map_mul (c := (mass r : ℤ))
    ((auxiliary_cutRootBound_cross r d).mono ?_)
    (by exact_mod_cast mass_pos r)
  calc
    _ ≤ D * codeSize (r + d) * mass r := hcomp
    _ = _ := by ring

/-- The square-height cut bound in the dependent `r + d` form required by
`bounded_integer_averaging_lift`. -/
theorem auxiliary_square_cutRootBound (r : ℕ) (hr : 1 ≤ r) :
    CutRootBound r (r * r - r)
      (2 * (r : ℤ) * codeSize (r + (r * r - r)))
      (auxiliary (r + (r * r - r))) := by
  apply auxiliary_cutRootBound_of_comparison
  have hh : r + (r * r - r) = r * r := by
    have := square_sub_add r
    omega
  rw [hh]
  exact_mod_cast codeSize_square_comparison r hr

/-- At every positive square height there is a positive, bounded integer
averaging tree with the auxiliary root and the auxiliary residues at all nodes.
The height in the public interface is exactly `r * r`. -/
theorem exists_bounded_auxiliary_square (r : ℕ) (hr : 1 ≤ r) :
    ∃ β : Tree (r * r) ℤ, β.Averaging ∧ β.root = (codeSize (r * r) : ℤ) ∧
      Tree.All (fun b => 0 < b ∧ b < (3 * (r : ℤ) + 3) * codeSize (r * r)) β ∧
      Tree.Rel (fun b a => (codeSize (r * r) : ℤ) ∣ b - a) β (auxiliary (r * r)) := by
  have lift {h : ℕ} (hh : h = r + (r * r - r)) :
      ∃ β : Tree h ℤ, β.Averaging ∧ β.root = (codeSize h : ℤ) ∧
        Tree.All (fun b => 0 < b ∧ b < (3 * (r : ℤ) + 3) * codeSize h) β ∧
        Tree.Rel (fun b a => (codeSize h : ℤ) ∣ b - a) β (auxiliary h) := by
    subst h
    exact bounded_integer_averaging_lift (r := r) (d := r * r - r)
      (D := 2 * (r : ℤ)) (C := 3 * (r : ℤ) + 3)
      (auxiliary (r + (r * r - r)))
      (by exact_mod_cast codeSize_pos (r + (r * r - r)))
      (auxiliary_averaging _) (auxiliary_positive _) (auxiliary_root _)
      (by positivity) (auxiliary_square_cutRootBound r hr) (by omega) (by omega)
  apply lift
  have := square_sub_add r
  omega

end ErdosTree
