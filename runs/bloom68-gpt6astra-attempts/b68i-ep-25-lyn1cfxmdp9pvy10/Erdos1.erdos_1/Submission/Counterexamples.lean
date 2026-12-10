import Submission.Encoding
import Submission.TreeBasic
import Submission.TreeKernel
import Submission.TreeDet
import Submission.TreeHeight

/-!
# Arbitrarily small normalized maxima for distinct-subset-sum sets

Finite tree codes are assembled with successively separated integer charges.
Each additional tree reduces the code order relative to its binary input cube
by a factor of at most `3/4`. The finite-abelian encoding bridge then gives
actual finite sets of positive natural numbers with distinct subset sums.

This module is independent of `Submission.Spec`.
-/

namespace Erdos1.Counterexamples

open scoped BigOperators
open Erdos1.Encoding Erdos1.TreeCodes

noncomputable section

/-- A finite output code with an exactly compatible, separated kernel charge.
The bound is imposed on all ternary vectors, not just kernel vectors. -/
structure GoodSystem where
  I : Type
  J : Type
  G : Type
  [fintypeI : Fintype I]
  [fintypeJ : Fintype J]
  [groupG : AddCommGroup G]
  [finiteG : Finite G]
  P : Matrix I J ℤ
  φ : (I → ℤ) →+ G
  hinj : ∀ x y, (∀ j, IsBit (x j)) → (∀ j, IsBit (y j)) →
    φ (P.mulVec x) = φ (P.mulVec y) → P.mulVec x = P.mulVec y
  charge : (J → ℤ) → ℤ
  hcharge : ∀ e, P.mulVec e = 0 → (∑ j, e j) = -2 * charge e
  hsep : ∀ e, (∀ j, |e j| ≤ 1) → P.mulVec e = 0 → e ≠ 0 → 2 ≤ |charge e|
  B : ℕ
  hbound : ∀ e, (∀ j, |e j| ≤ 1) → |charge e| ≤ (B : ℤ)

attribute [instance] GoodSystem.fintypeI GoodSystem.fintypeJ
  GoodSystem.groupG GoodSystem.finiteG

namespace GoodSystem

/-- Code order normalized by the number of binary inputs. -/
def ratio (s : GoodSystem) : ℝ :=
  (Nat.card s.G : ℝ) / 2 ^ Fintype.card s.J

lemma ratio_nonneg (s : GoodSystem) : 0 ≤ s.ratio := by
  unfold ratio
  positivity

/-- The initial system has no rows or inputs, and a trivial code group. -/
def empty : GoodSystem where
  I := Empty
  J := Empty
  G := ZMod 1
  P := 0
  φ := 0
  hinj := by
    intro x y hx hy hxy
    funext i
    exact nomatch i
  charge := fun _ => 0
  hcharge := by intros; simp
  hsep := by
    intro e he hout hne
    exact False.elim (hne (funext fun j => nomatch j))
  B := 0
  hbound := by intros; simp

@[simp] lemma ratio_empty : empty.ratio = 1 := by
  change (Nat.card (ZMod 1) : ℝ) / 2 ^ Fintype.card Empty = 1
  norm_num [Fintype.card_empty]

private lemma block_mulVec_inl {I J I' J' : Type*} [Fintype J] [Fintype J']
    (P : Matrix I J ℤ) (Q : Matrix I' J' ℤ) (e : J ⊕ J' → ℤ) (i : I) :
    (Matrix.fromBlocks P 0 0 Q).mulVec e (.inl i) =
      P.mulVec (fun j => e (.inl j)) i := by
  simp [Matrix.fromBlocks_mulVec, Function.comp_def]

private lemma block_mulVec_inr {I J I' J' : Type*} [Fintype J] [Fintype J']
    (P : Matrix I J ℤ) (Q : Matrix I' J' ℤ) (e : J ⊕ J' → ℤ) (i : I') :
    (Matrix.fromBlocks P 0 0 Q).mulVec e (.inr i) =
      Q.mulVec (fun j => e (.inr j)) i := by
  simp [Matrix.fromBlocks_mulVec, Function.comp_def]

/-- Product code on the disjoint union of the old and new output coordinates. -/
def extendHom (s : GoodSystem) (t : Tree) :
    (s.I ⊕ Internal t → ℤ) →+ s.G × CodeGroup t where
  toFun z := (s.φ (fun i => z (.inl i)), codeHom t (fun i => z (.inr i)))
  map_zero' := by
    change (s.φ 0, codeHom t 0) = (0, 0)
    simp
  map_add' := by
    intro z w
    change (s.φ ((fun i => z (.inl i)) + (fun i => w (.inl i))),
        codeHom t ((fun i => z (.inr i)) + (fun i => w (.inr i)))) = _
    simp only [map_add, Prod.mk_add_mk]

/-- Adding a tree whose charge scale exceeds the old uniform bound preserves
all kernel-charge conditions. -/
def extend (s : GoodSystem) (t : Tree) (K : ℕ) (hK : s.B + 2 ≤ K)
    (ht : AllHeight t (2 * (K : ℤ) + 1)) : GoodSystem where
  I := s.I ⊕ Internal t
  J := s.J ⊕ Vertex t
  G := s.G × CodeGroup t
  P := Matrix.fromBlocks s.P 0 0 (outputMatrix t)
  φ := extendHom s t
  hinj := by
    intro x y hx hy hxy
    have hxyl : s.φ (s.P.mulVec (fun j => x (.inl j))) =
        s.φ (s.P.mulVec (fun j => y (.inl j))) := by
      simpa only [extendHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, block_mulVec_inl] using
        congrArg Prod.fst hxy
    have hxyr : codeHom t ((outputMatrix t).mulVec (fun j => x (.inr j))) =
        codeHom t ((outputMatrix t).mulVec (fun j => y (.inr j))) := by
      simpa only [extendHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, block_mulVec_inr] using
        congrArg Prod.snd hxy
    have hl := s.hinj _ _ (fun j => hx (.inl j)) (fun j => hy (.inl j)) hxyl
    have hr := codeHom_output_injective t _ _
      (fun j => hx (.inr j)) (fun j => hy (.inr j)) hxyr
    funext i
    cases i with
    | inl i => simpa only [block_mulVec_inl] using congrFun hl i
    | inr i => simpa only [block_mulVec_inr] using congrFun hr i
  charge e := s.charge (fun j => e (.inl j)) + (K : ℤ) * leafSum t (fun j => e (.inr j))
  hcharge := by
    intro e hout
    have hl : s.P.mulVec (fun j => e (.inl j)) = 0 := by
      funext i
      simpa only [block_mulVec_inl, Pi.zero_apply] using congrFun hout (.inl i)
    have hr : output t (fun j => e (.inr j)) = 0 := by
      funext i
      simpa only [block_mulVec_inr, outputMatrix_mulVec, Pi.zero_apply] using
        congrFun hout (.inr i)
    rw [Fintype.sum_sum_type, s.hcharge _ hl, sum_eq_height_leafSum t _ _ ht hr]
    ring
  hsep := by
    intro e he hout hne
    have hl : s.P.mulVec (fun j => e (.inl j)) = 0 := by
      funext i
      simpa only [block_mulVec_inl, Pi.zero_apply] using congrFun hout (.inl i)
    have hr : output t (fun j => e (.inr j)) = 0 := by
      funext i
      simpa only [block_mulVec_inr, outputMatrix_mulVec, Pi.zero_apply] using
        congrFun hout (.inr i)
    by_cases hs : leafSum t (fun j => e (.inr j)) = 0
    · have her := kernel_leafSum_zero t _ (fun j => he (.inr j)) hr hs
      have hel : (fun j => e (.inl j)) ≠ 0 := by
        intro hel
        apply hne
        funext j
        cases j with
        | inl j => exact congrFun hel j
        | inr j => exact congrFun her j
      simpa only [hs, mul_zero, add_zero] using
        s.hsep _ (fun j => he (.inl j)) hl hel
    · have hb := s.hbound (fun j => e (.inl j)) (fun j => he (.inl j))
      have hs1 : 1 ≤ |leafSum t (fun j => e (.inr j))| := by
        have := abs_pos.mpr hs
        omega
      have hK0 : (0 : ℤ) ≤ K := Int.natCast_nonneg K
      have hbig : (K : ℤ) ≤ |(K : ℤ) * leafSum t (fun j => e (.inr j))| := by
        rw [abs_mul, abs_of_nonneg hK0]
        exact le_mul_of_one_le_right hK0 hs1
      have htri := abs_add_le
        (-(s.charge (fun j => e (.inl j))))
        (s.charge (fun j => e (.inl j)) + (K : ℤ) * leafSum t (fun j => e (.inr j)))
      simp only [neg_add_cancel_left, abs_neg] at htri
      have hK' : (s.B : ℤ) + 2 ≤ K := by exact_mod_cast hK
      omega
  B := s.B + K * Fintype.card (Leaf t)
  hbound := by
    intro e he
    have hb := s.hbound (fun j => e (.inl j)) (fun j => he (.inl j))
    have hs := abs_leafSum_le t (fun j => e (.inr j)) (fun j => he (.inr j))
    calc
      |s.charge (fun j => e (.inl j)) + (K : ℤ) * leafSum t (fun j => e (.inr j))| ≤
          |s.charge (fun j => e (.inl j))| + |(K : ℤ) * leafSum t (fun j => e (.inr j))| :=
        abs_add_le _ _
      _ = |s.charge (fun j => e (.inl j))| + (K : ℤ) * |leafSum t (fun j => e (.inr j))| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg K)]
      _ ≤ (s.B : ℤ) + (K : ℤ) * (Fintype.card (Leaf t) : ℤ) :=
        add_le_add hb (mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg K))
      _ = ((s.B + K * Fintype.card (Leaf t) : ℕ) : ℤ) := by push_cast; rfl

/-- Independent code orders multiply, while the binary input counts add. -/
lemma ratio_extend (s : GoodSystem) (t : Tree) (K : ℕ) (hK : s.B + 2 ≤ K)
    (ht : AllHeight t (2 * (K : ℤ) + 1)) :
    (extend s t K hK ht).ratio = s.ratio * (1 - mass t / 2) := by
  change (Nat.card (s.G × CodeGroup t) : ℝ) /
    2 ^ Fintype.card (s.J ⊕ Vertex t) = _
  rw [Nat.card_prod, Nat.cast_mul, Fintype.card_sum, pow_add, mul_div_mul_comm,
    laplacian_quotient_card_ratio]
  rfl

/-- A tree of sufficiently large odd signed height supplies a new separated
charge and reduces normalized code order by at least a factor of `3/4`. -/
lemma exists_extension (s : GoodSystem) :
    ∃ s' : GoodSystem, s'.ratio ≤ s.ratio * (3 / 4 : ℝ) := by
  let K := s.B + 2
  obtain ⟨t, ht, hm⟩ := exists_allHeight_mass_ge_half (2 * K + 1)
  have ht' : AllHeight t (2 * (K : ℤ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using ht
  refine ⟨extend s t K le_rfl ht', ?_⟩
  rw [ratio_extend]
  exact mul_le_mul_of_nonneg_left (by linarith) (ratio_nonneg s)

/-- Iterating the finite code construction makes normalized order geometric. -/
theorem exists_ratio_le_pow (n : ℕ) :
    ∃ s : GoodSystem, s.ratio ≤ (3 / 4 : ℝ) ^ n := by
  induction n with
  | zero => exact ⟨empty, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨s', hs'⟩ := exists_extension s
    refine ⟨s', hs'.trans ?_⟩
    simpa only [pow_succ] using
      mul_le_mul_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 3 / 4)

end GoodSystem

/-- The finite-abelian bridge turns the code profiles into actual natural
sum-distinct sets. Taking its approximation parameter to be one cancels the
extra physical-lift bit exactly. -/
theorem exists_sumDistinct_ratio_lt_pow (n : ℕ) :
    ∃ (N : ℕ) (A : Finset ℕ),
      0 < N ∧ A ⊆ Finset.Icc 1 N ∧ N ∈ A ∧
      Function.Injective (fun S : A.powerset => S.val.sum id) ∧
      (N : ℝ) / 2 ^ A.card < (3 / 4 : ℝ) ^ n := by
  obtain ⟨s, hs⟩ := GoodSystem.exists_ratio_le_pow n
  obtain ⟨N, A, hN, hA, hmax, hinj, _, hupp⟩ :=
    finite_abelian_to_sumDistinct s.P s.φ s.hinj s.charge s.hcharge s.hsep
      (η := 1) (by norm_num)
  have hcancel : (1 + (1 : ℝ)) * (Nat.card s.G : ℝ) /
      2 ^ (Fintype.card s.J + 1) = s.ratio := by
    rw [GoodSystem.ratio, pow_succ]
    ring
  rw [hcancel] at hupp
  exact ⟨N, A, hN, hA, hmax, hinj, hupp.trans_le hs⟩

/-- For every positive real constant there is a positive-natural set with
injective subset sums whose normalized maximum is smaller than that constant.
The maximum `N` is an element of the constructed set. -/
theorem exists_sumDistinct_ratio_lt (C : ℝ) (hC : 0 < C) :
    ∃ (N : ℕ) (A : Finset ℕ),
      0 < N ∧ A ⊆ Finset.Icc 1 N ∧ N ∈ A ∧
      Function.Injective (fun S : A.powerset => S.val.sum id) ∧
      (N : ℝ) / 2 ^ A.card < C := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hC (by norm_num : (3 / 4 : ℝ) < 1)
  obtain ⟨N, A, hN, hA, hmax, hinj, hratio⟩ := exists_sumDistinct_ratio_lt_pow n
  exact ⟨N, A, hN, hA, hmax, hinj, hratio.trans hn⟩

end

end Erdos1.Counterexamples
