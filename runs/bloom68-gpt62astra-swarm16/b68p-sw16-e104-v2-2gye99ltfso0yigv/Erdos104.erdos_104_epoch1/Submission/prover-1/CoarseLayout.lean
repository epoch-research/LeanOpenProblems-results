import Submission.MatchingMotion
import Submission.CoarseSigns
import Submission.ThinPortions
import Submission.PacketInduct
namespace Erdos104.Coarse
open Filter Topology Function MvPolynomial CircleRadChart CoarseSigns MatchingWall E104Partition
open scoped BigOperators
attribute [local instance low] Classical.propDecidable
noncomputable section
structure Atom where
  b : CP
  d : CP
  k : Branch
  l : Branch
def Atom.graph (s : Atom) (P Q : CP →ₗ[ℝ] ℝ) (x : RP) : RP := (P (G s.b s.k x), Q (G s.d s.l x))
def vec (x : RP) : Fin 2 → ℝ := ![x.1,x.2]
structure Layout (E U V : Type*) where
  anchor : E → RP
  row : E → U
  col : E → V
  ucode : U → Atom
  vcode : V → Atom
  P : CP →ₗ[ℝ] ℝ
  Q : CP →ₗ[ℝ] ℝ
  du : ∀ e, ContDiffAt ℝ 1 ((ucode (row e)).graph P Q) (anchor e)
  dv : ∀ e, ContDiffAt ℝ 1 ((vcode (col e)).graph P Q) (anchor e)
  root : ∀ e, (ucode (row e)).graph P Q (anchor e) = (vcode (col e)).graph P Q (anchor e)
  transverse : ∀ e, Bijective (fderiv ℝ ((ucode (row e)).graph P Q - (vcode (col e)).graph P Q) (anchor e))
variable {E U V : Type*}
namespace Layout
def Fibers [DecidableEq U] [DecidableEq V] (D : Layout E U V) (S : Finset E) (K : ℕ) : Prop :=
  ∀ i j, (S.filter fun e ↦ D.row e = i ∧ D.col e = j).card ≤ K
structure Fits [DecidableEq U] [DecidableEq V] (D : Layout E U V) (S : Finset E)
    (W : Finset RP) (n : ℕ) : Prop where
  mem : ∀ e ∈ S, D.anchor e ∈ W
  width : W.card ≤ n
  rows : (S.image D.row).card ≤ n
  cols : (S.image D.col).card ≤ n
def child (B : Bisector) (R : ℕ) (W : Finset RP) (x : RP) : Finset RP :=
  let P := unary B R vec W
  let signAt (y : RP) (i : Idx 2 R) := SignType.sign (eval (vec y) (P i))
  if ∀ i, signAt x i ≠ 0 then W.filter fun y ↦ signAt y = signAt x else ∅
theorem child_size (B : Bisector) (R : ℕ) (W : Finset RP) (x : RP) :
    R^2 * (child B R W x).card ≤ W.card := by
  dsimp only [child]
  split_ifs with hx
  · exact (unary_spec B R vec W).2.2 _ hx
  · simp
def lists (B : Bisector) (R : ℕ) (init : Finset RP) : ℕ → RP → Finset RP
  | 0, _ => init
  | n+1, x => child B R (lists B R init n x) x
theorem lists_size (B : Bisector) (R : ℕ) (init : Finset RP) (n : ℕ) (x : RP) :
    R^(2*n) * (lists B R init n x).card ≤ init.card := by
  induction n with
  | zero => simp [lists]
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ (child_size B R _ _)) ih
def SmallWall (D : Layout E U V) (S : Finset E) (R : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 → f.totalDegree ≤ 16 * (R-1) →
    4 * (S.filter fun e ↦ eval (vec (D.anchor e)) f = 0).card ≤ S.card
def coarseC (K : ℕ) : ℕ := 331^4 + 2 * (4*70^8*6+7)^2 * 80^2 + K
theorem Atom_flat (u : Atom) (P Q : CP →ₗ[ℝ] ℝ) (t x : RP) :
    planePairHomeomorphFin4 (x, u.graph P Q x + t) = sheet u.b u.d u.k u.l P Q t (vec x) := by
  ext j
  fin_cases j <;> simp [sheet,jointCoords,vec,Atom.graph,unpack]
structure RawCut [DecidableEq E] [DecidableEq U] [DecidableEq V]
    (D : Layout E U V) (B : Bisector) (S : Finset E) (W : Finset RP) (R p L K : ℕ) where
  t : Finset (JointIdx R → SignType)
  portion : (JointIdx R → SignType) → Finset E
  window : (JointIdx R → SignType) → Finset RP
  sub : ∀ i ∈ t, portion i ⊆ S
  disj : (t : Set _).PairwiseDisjoint portion
  hom : ∀ i ∈ t, ∀ e ∈ portion i, D.anchor e ∈ window i ∧ child B R W (D.anchor e) = window i
  width : ∀ i ∈ t, (window i).card ≤ L*R^p
  pass : S.card ≤ 2 * ∑ i ∈ t, (portion i).card
  count : t.card ≤ coarseC K * R^4
  mass : ∀ i ∈ t, (portion i).card ≤ coarseC K * L^2 * R^(2*p)
  load : (∑ i ∈ t, (((portion i).image D.row).card + ((portion i).image D.col).card)) ≤
    coarseC K * L * R^(p+4)
end Layout
end
end Erdos104.Coarse
