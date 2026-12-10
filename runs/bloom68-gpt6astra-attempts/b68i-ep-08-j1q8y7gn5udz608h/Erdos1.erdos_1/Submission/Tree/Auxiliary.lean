import Submission.Tree.Basic
import Submission.Tree.Sequence

/-!
# Auxiliary subset sums cover every code residue

The positive carry normal form is proved recursively, carrying from the left
block into the leftmost path of the right block.  A least nonnegative represented
integer in each residue class modulo `codeSize h` then has no mass carry.
Neither uniqueness of subset sums nor the full Apéry-set description is needed.
-/

namespace ErdosTree

namespace Aux

/-- The empty subset of a complete tree. -/
def emptyBits : (h : ℕ) → Tree h Bool
  | 0 => false
  | h + 1 => (false, emptyBits h, emptyBits h)

/-- The leftmost root-to-leaf path. -/
def leftPath : (h : ℕ) → Tree h Bool
  | 0 => true
  | h + 1 => (true, leftPath h, emptyBits h)

/-- Regard a subset as a tree of nonnegative coefficients. -/
def bitCoeffs {h : ℕ} (x : Tree h Bool) : Tree h ℕ :=
  Tree.map (fun b => if b then 1 else 0) x

/-- Pointwise addition of coefficient trees. -/
def addCoeffs : {h : ℕ} → Tree h ℕ → Tree h ℕ → Tree h ℕ
  | 0, x, y => x + y
  | _ + 1, x, y =>
      (x.1 + y.1, addCoeffs x.2.1 y.2.1, addCoeffs x.2.2 y.2.2)

/-- Increase only the root coefficient. -/
def addRoot : {h : ℕ} → Tree h ℕ → ℕ → Tree h ℕ
  | 0, x, k => x + k
  | _ + 1, x, k => (x.1 + k, x.2.1, x.2.2)

@[simp] theorem sum_empty {h : ℕ} (w : Tree h ℤ) :
    Tree.sum w (emptyBits h) = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [emptyBits, Tree.sum, ih]

@[simp] theorem coeffSum_bits {h : ℕ} (w : Tree h ℤ) (x : Tree h Bool) :
    Tree.coeffSum w (bitCoeffs x) = Tree.sum w x := by
  induction h with
  | zero => cases x <;> simp [bitCoeffs, Tree.map, Tree.coeffSum, Tree.sum]
  | succ h ih =>
    rcases x with ⟨x, xl, xr⟩
    cases x <;> simp [bitCoeffs, Tree.map, Tree.coeffSum, Tree.sum,
      bitCoeffs, Tree.map] at *
    · exact congrArg₂ (· + ·) (ih w.2.1 xl) (ih w.2.2 xr)
    · rw [ih, ih]

@[simp] theorem coeffSum_add {h : ℕ} (w : Tree h ℤ) (x y : Tree h ℕ) :
    Tree.coeffSum w (addCoeffs x y) = Tree.coeffSum w x + Tree.coeffSum w y := by
  induction h with
  | zero => simp [addCoeffs, Tree.coeffSum, add_mul]
  | succ h ih =>
    simp only [addCoeffs, Tree.coeffSum, Nat.cast_add, add_mul, ih]
    ring

@[simp] theorem coeffSum_addRoot {h : ℕ} (w : Tree h ℤ) (x : Tree h ℕ) (k : ℕ) :
    Tree.coeffSum w (addRoot x k) = Tree.coeffSum w x + (k : ℤ) * w.root := by
  cases h with
  | zero => simp [addRoot, Tree.coeffSum, Tree.root, add_mul]
  | succ h => simp [addRoot, Tree.coeffSum, Tree.root, add_mul]; ring

@[simp] theorem coeffSum_scale_weights {h : ℕ} (w : Tree h ℤ) (x : Tree h ℕ) (a : ℤ) :
    Tree.coeffSum (Tree.map (a * ·) w) x = a * Tree.coeffSum w x := by
  induction h with
  | zero => simp [Tree.coeffSum, Tree.map]; ring
  | succ h ih => simp only [Tree.coeffSum, Tree.map, ih]; ring

@[simp] theorem coeffSum_scale_coeffs {h : ℕ} (w : Tree h ℤ) (x : Tree h ℕ) (a : ℕ) :
    Tree.coeffSum w (Tree.map (a * ·) x) = (a : ℤ) * Tree.coeffSum w x := by
  induction h with
  | zero => simp [Tree.coeffSum, Tree.map, mul_assoc]
  | succ h ih => simp only [Tree.coeffSum, Tree.map, Nat.cast_mul, ih]; ring

/-- Every natural coefficient is a bit plus a nonnegative even carry. -/
theorem bit_decomposition (n : ℕ) :
    ∃ b : Bool, (n : ℤ) = (if b then 1 else 0) + 2 * (n / 2 : ℕ) := by
  have hd := Nat.mod_add_div n 2
  have hr := Nat.mod_lt n (by decide : 0 < 2)
  by_cases hz : n % 2 = 0
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    omega
  · refine ⟨true, ?_⟩
    simp only [if_true]
    omega

end Aux

/-- The leftmost path realizes the positive gap between mass and root. -/
theorem auxiliary_leftPath_sum (h : ℕ) :
    Tree.sum (auxiliary h) (Aux.leftPath h) = (mass h : ℤ) - codeSize h := by
  induction h with
  | zero => norm_num [auxiliary, Aux.leftPath, Tree.sum]
  | succ h ih =>
    simp only [auxiliary, Aux.leftPath, Tree.sum, if_true, Tree.sum_map_mul,
      Aux.sum_empty, add_zero, ih]
    rw [codeSize_succ_int, mass_succ]
    push_cast
    ring

/-- Positive binary carrying: every nonnegative combination of auxiliary
weights is a subset sum plus a nonnegative multiple of the mass. -/
theorem auxiliary_coeffSum_normalForm (h : ℕ) (c : Tree h ℕ) :
    ∃ x : Tree h Bool, ∃ k : ℕ,
      Tree.coeffSum (auxiliary h) c = Tree.sum (auxiliary h) x + (k : ℤ) * mass h := by
  induction h with
  | zero =>
    obtain ⟨b, hb⟩ := Aux.bit_decomposition c
    refine ⟨b, c / 2, ?_⟩
    cases b <;> simp only [auxiliary, Tree.coeffSum, Tree.sum, mass_zero,
      Nat.cast_ofNat, mul_one, Bool.false_eq_true, if_false, if_true] at * <;> omega
  | succ h ih =>
    obtain ⟨b, hb⟩ := Aux.bit_decomposition c.1
    obtain ⟨xl, kl, hl⟩ := ih (Aux.addRoot c.2.1 (c.1 / 2))
    obtain ⟨xr, kr, hr⟩ := ih (Aux.addCoeffs (Aux.addRoot c.2.2 (c.1 / 2))
      (Tree.map (kl * ·) (Aux.bitCoeffs (Aux.leftPath h))))
    simp only [Aux.coeffSum_addRoot, auxiliary_root] at hl
    simp only [Aux.coeffSum_add, Aux.coeffSum_addRoot, auxiliary_root,
      Aux.coeffSum_scale_coeffs, Aux.coeffSum_bits, auxiliary_leftPath_sum] at hr
    refine ⟨(b, xl, xr), kr, ?_⟩
    simp only [auxiliary, Tree.coeffSum, Tree.sum, Aux.coeffSum_scale_weights,
      Tree.sum_map_mul]
    rw [codeSize_succ_int, mass_succ]
    push_cast
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hb ⊢ <;>
      linear_combination
        (codeSize h : ℤ) * (2 * (mass h : ℤ) - codeSize h) * hb +
        (2 * ((mass h : ℤ) - codeSize h)) * hl + (2 * (mass h : ℤ)) * hr

/-- Subset sums of the positive auxiliary weights are nonnegative. -/
theorem auxiliary_sum_nonneg (h : ℕ) (x : Tree h Bool) :
    0 ≤ Tree.sum (auxiliary h) x := by
  have general : ∀ {j : ℕ} (w : Tree j ℤ), Tree.All (fun z => 0 < z) w →
      ∀ y : Tree j Bool, 0 ≤ Tree.sum w y := by
    intro j
    induction j with
    | zero =>
      intro w hw y
      cases y <;> simp only [Tree.sum, Bool.false_eq_true, if_false, if_true]
      · exact le_rfl
      · exact le_of_lt hw
    | succ j ih =>
      intro w hw y
      simp only [Tree.sum]
      exact add_nonneg
        (add_nonneg (by split <;> first | exact le_of_lt hw.1 | exact le_rfl)
          (ih _ hw.2.1 _)) (ih _ hw.2.2 _)
  exact general _ (auxiliary_pos h) x

namespace Aux

/-- Coprimality makes nonnegative multiples of the mass meet every residue. -/
theorem exists_mass_multiple (h : ℕ) (r : ZMod (codeSize h)) :
    ∃ k : ℕ, ((k * mass h : ℕ) : ZMod (codeSize h)) = r := by
  let : NeZero (codeSize h) := ⟨ne_of_gt (codeSize_pos h)⟩
  let u : (ZMod (codeSize h))ˣ :=
    ZMod.unitOfCoprime (mass h) (codeSize_coprime_mass h).symm
  have hu : (u : ZMod (codeSize h)) = (mass h : ZMod (codeSize h)) :=
    ZMod.coe_unitOfCoprime _ _
  refine ⟨(r * (↑(u⁻¹) : ZMod (codeSize h))).val, ?_⟩
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one]

end Aux

/-- The auxiliary subset sums cover every residue modulo the root code size.

Choose the least nonnegative normal form in the residue. If its mass carry is
positive, adding the leftmost-path subset in place of one mass subtracts exactly
the positive root, contradicting minimality. -/
theorem auxiliary_sum_surjective (h : ℕ) :
    Function.Surjective
      (fun x : Tree h Bool => (Tree.sum (auxiliary h) x : ZMod (codeSize h))) := by
  classical
  intro r
  let P : ℕ → Prop := fun n =>
    (∃ x : Tree h Bool, ∃ k : ℕ,
      (n : ℤ) = Tree.sum (auxiliary h) x + (k : ℤ) * mass h) ∧
      (n : ZMod (codeSize h)) = r
  have hex : ∃ n : ℕ, P n := by
    obtain ⟨k, hk⟩ := Aux.exists_mass_multiple h r
    refine ⟨k * mass h, ⟨Aux.emptyBits h, k, ?_⟩, hk⟩
    simp only [Nat.cast_mul, Aux.sum_empty, zero_add]
  obtain ⟨⟨x, k, hn⟩, hnres⟩ := Nat.find_spec hex
  cases k with
  | zero =>
    refine ⟨x, ?_⟩
    simp only [Nat.cast_zero, zero_mul, add_zero] at hn
    change (Tree.sum (auxiliary h) x : ZMod (codeSize h)) = r
    rw [← hn, Int.cast_natCast]
    exact hnres
  | succ k =>
    obtain ⟨y, l, hl⟩ := auxiliary_coeffSum_normalForm h
      (Aux.addCoeffs (Aux.bitCoeffs x) (Aux.bitCoeffs (Aux.leftPath h)))
    simp only [Aux.coeffSum_add, Aux.coeffSum_bits, auxiliary_leftPath_sum] at hl
    let z : ℤ := Tree.sum (auxiliary h) y + ((l + k : ℕ) : ℤ) * mass h
    have hz : 0 ≤ z := by
      have hs := auxiliary_sum_nonneg h y
      dsimp [z]
      positivity
    have hzNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
    have hzEq : z = (Nat.find hex : ℤ) - codeSize h := by
      dsimp [z]
      push_cast at hn ⊢
      linear_combination -hl - hn
    have hzres : (z.toNat : ZMod (codeSize h)) = r := by
      have hc := congrArg (fun a : ℤ => (a : ZMod (codeSize h)))
        (hzNat.trans hzEq)
      simp only [Int.cast_natCast, Int.cast_sub, ZMod.natCast_self, sub_zero] at hc
      exact hc.trans hnres
    have hzP : P z.toNat := ⟨⟨y, l + k, hzNat⟩, hzres⟩
    have hlt : z.toNat < Nat.find hex := by
      have hq : (0 : ℤ) < codeSize h := by exact_mod_cast codeSize_pos h
      omega
    exact False.elim (Nat.find_min hex hlt hzP)

/-- An alias emphasizing that the codomain is the cyclic residue space. -/
theorem auxiliary_residue_surjective (h : ℕ) :
    Function.Surjective
      (fun x : Tree h Bool => (Tree.sum (auxiliary h) x : ZMod (codeSize h))) :=
  auxiliary_sum_surjective h

end ErdosTree
