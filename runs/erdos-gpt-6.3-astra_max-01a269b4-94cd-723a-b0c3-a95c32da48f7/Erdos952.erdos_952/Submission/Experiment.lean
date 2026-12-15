import Submission.Blocks
import Submission.Entropy
import Submission.Projection

/-! Predicting the position of one coordinate from a group of preceding ones. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators

abbrev Path := ℕ → GaussianInt
abbrev Mask := SP → ℕ → Bool
abbrev Pref := SP → Finset SP
abbrev Pred := (i : SP) → ℕ → F i → ℝ
abbrev FieldFun := (i : SP) → F i → ℝ

def clear : Mask := fun _ _ ↦ false

def pos (z : Path) (i : SP) (t : ℕ) := red i (z t)

def obs (z : Path) (M : Mask) (i : SP) (t : ℕ) := (pos z i t, M i t)

def prior (z : Path) (M : Mask) (J : Finset SP) (t : ℕ) : (i : J) → F i × Bool :=
  fun i ↦ obs z M i t

def part (l : ℕ) (z : Path) (M : Mask) (J : Finset SP) (t : ℕ) : Finset ℕ :=
  cell (times l) (prior z M J) t

def freq (S : Finset ℕ) (z : Path) (i : SP) : F i → ℝ := law S (pos z i)

/-- Conditional subprobability, keeping only the unmasked values. -/
def raw (l : ℕ) (z : Path) (M : Mask) (J : Finset SP) (i : SP) (t : ℕ) (a : F i) :=
  law (part l z M J t) (obs z M i) (a,false)

/-- Centering at the actual position makes the predictions almost invariant. -/
def predict (l : ℕ) (z : Path) (M : Mask) (D : Pref) : Pred :=
  fun i t a ↦ raw l z M (D i) i t (a + pos z i t)

/-- D is a prefix assignment on C if C is obtained by successive appends. -/
inductive Chain (D : Pref) : Finset SP → Prop
  | empty : Chain D ∅
  | push {J : Finset SP} {i : SP} : Chain D J → i ∉ J → D i = J → Chain D (insert i J)

/-- Groups forming a partition with few parts. -/
def Groups (I : Finset SP) (m : ℕ) (D : Pref) : Prop :=
  ∃ Cs : Finset (Finset SP), (∀ J ∈ Cs, Chain D J) ∧
   (↑Cs : Set (Finset SP)).PairwiseDisjoint id ∧ Cs.biUnion id = I ∧
   Cs.card * m ≤ I.card + m

/-- The average squared change within a block of log-length u. -/
def cost (l u : ℕ) (g : Pred) (i : SP) :=
  𝔼 t ∈ times l, 𝔼 s ∈ blk u t, hell (g i t) (g i s)

theorem cost_nn (l u : ℕ) (g : Pred) (i : SP) : 0 ≤ cost l u g i := by
  exact expect_nonneg (fun _ _ ↦ expect_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ sq_nonneg _)))

def changes (I : Finset SP) (M : Mask) (s t : ℕ) :=
  (I.filter fun i ↦ M i s ≠ M i t).card

def sparse (I : Finset SP) (l : ℕ) (M : Mask) (d : ℝ) :=
  ∀ t ∈ times l, ((I.filter fun i ↦ M i t = true).card:ℝ) ≤ I.card * d

def regular (I : Finset SP) (l : ℕ) (M : Mask) (m : ℕ) :=
  ∀ u ≤ l, ∀ t ∈ times l, ∀ s ∈ blk u t,
    (changes I M s t : ℝ) * (m:ℝ) ≤ I.card * ((u:ℝ)+1)

/-- Nonnegative subprobabilities at each point. -/
def Good (l : ℕ) (g : Pred) : Prop :=
  ∀ (i : SP), ∀ t ∈ times l, (∀ x, 0 ≤ g i t x) ∧ (∑ x, g i t x) ≤ 1

/-- Translation average with a subprobability. -/
def mix {i : SP} (g f : F i → ℝ) (x : F i) := ∑ a, g a * f (a+x)

def Test.mean {i : SP} {b : ℕ} (f : Test i b) : ℝ := (∑ a, f a) / i.p

def mass {b : ℕ} (I : Finset SP) (f : Tests b) : ℝ := 𝔼 i ∈ I, (f i).mean

def score {b : ℕ} (I : Finset SP) (l : ℕ) (z : Path) (f : Tests b) (M : Mask) :=
  𝔼 i ∈ I, 𝔼 t ∈ times l, if M i t then 0 else f i (pos z i t)

def R {b : ℕ} (I : Finset SP) (l u : ℕ) (z : Path) (f : Tests b) (g : Pred) (M : Mask) :=
  𝔼 i ∈ I, 𝔼 t ∈ times l, 𝔼 s ∈ blk u t,
    if M i s then 0 else mix (g i t) (f i) (pos z i s)

/-- Highest value of a test on a translated block. -/
def peak {b : ℕ} (u : ℕ) (z : Path) (f : Tests b) (i : SP) (t : ℕ) : ℝ :=
  univ.sup' univ_nonempty (fun x : F i ↦ 𝔼 s ∈ blk u t, f i (x + pos z i s))

variable {K j h b l : ℕ} {I J : Finset SP} {i : SP} {z : Path} {M : Mask}

theorem prior_eq {s t : ℕ} : prior z M J s = prior z M J t ↔
    ∀ i ∈ J, obs z M i s = obs z M i t := by
  simp only [funext_iff, prior, Subtype.forall]

theorem prior_insert {s t : ℕ} : prior z M (insert i J) s = prior z M (insert i J) t ↔
    (prior z M J s, obs z M i s) = (prior z M J t, obs z M i t) := by
  simp [Prod.mk.injEq, prior_eq, and_comm]

theorem part_mem {t : ℕ} (ht : t ∈ times l) (z : Path) (M : Mask) (J : Finset SP) :
    t ∈ part l z M J t := cell_mem ht _

theorem part_sub (l : ℕ) (z : Path) (M : Mask) (J : Finset SP) (t : ℕ) :
    part l z M J t ⊆ times l := cell_sub ..

theorem raw_le (l : ℕ) (z : Path) (M : Mask) (J : Finset SP) (i : SP) (t : ℕ) (a : F i) :
    raw l z M J i t a ≤ freq (part l z M J t) z i a := by
  unfold raw freq law
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro s hs
  exact mem_filter.mpr ⟨(mem_filter.mp hs).1, congrArg Prod.fst (mem_filter.mp hs).2⟩

theorem raw_nn (l : ℕ) (z : Path) (M : Mask) (J : Finset SP) (i : SP) (t : ℕ) (a : F i) :
    0 ≤ raw l z M J i t a := law_nn ..

theorem predict_good (l : ℕ) (z : Path) (M : Mask) (D : Pref) : Good l (predict l z M D) := by
  intro i t ht
  refine ⟨fun x ↦ raw_nn .., ?_⟩
  unfold predict
  refine le_trans (Equiv.sum_comp (Equiv.addRight (pos z i t)) (raw l z M (D i) i t)).le ?_
  refine (sum_le_sum (fun a _ ↦ raw_le l z M (D i) i t a)).trans ?_
  exact (law_total (cell_ne ht (prior z M (D i))) (pos z i)).le

theorem raw_sum (l : ℕ) (z : Path) (M : Mask) (J : Finset SP) (i : SP) (f : F i → ℝ) :
    (𝔼 t ∈ times l, ∑ a, raw l z M J i t a * f a) =
    (𝔼 t ∈ times l, if M i t then 0 else f (pos z i t)) := by
  rw [← avg_cell (times l) (prior z M J) (fun t ↦ if M i t then 0 else f (pos z i t))]
  refine expect_congr rfl fun t _ ↦ ?_
  have ht := law_sum (part l z M J t) (obs z M i) (fun p ↦ if p.2 then 0 else f p.1)
  rw [Fintype.sum_prod_type] at ht
  simp [obs] at ht
  exact ht

theorem predict_score (I : Finset SP) (l : ℕ) (z : Path) (f : Tests b) (M : Mask) (D : Pref) :
    R I l 0 z f (predict l z M D) clear = score I l z f M := by
  unfold R score
  refine expect_congr rfl fun i hi ↦ ?_
  rw [← raw_sum l z M (D i) i (f i)]
  refine expect_congr rfl fun t ht ↦ ?_
  simp only [blk_zero, expect_singleton, clear, Bool.false_eq_true, ↓reduceIte, mix, predict]
  exact Equiv.sum_comp (Equiv.addRight (pos z i t)) (fun a ↦ raw l z M (D i) i t a * f i a)

end Moat
