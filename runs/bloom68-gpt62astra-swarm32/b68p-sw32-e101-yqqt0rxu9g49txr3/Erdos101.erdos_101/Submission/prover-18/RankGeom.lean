import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Lower ranks of lines at points in the plane -/

namespace RankLoc

abbrev Line := ℝ × ℝ
abbrev Pt := ℝ × ℝ

def hits (l : Line) (p : Pt) : Prop := l.1 * p.1 + l.2 = p.2

noncomputable def rank (A : Finset Line) (p : Pt) : ℕ :=
  (A.filter (fun l => l.1 * p.1 + l.2 < p.2)).card

/-- If the displacement from `p` to `q` rises strictly faster than every line
of `A`, even a line hitting `p` is strictly below `q`. -/
private theorem rank_lt_of_rise {A : Finset Line} {p q : Pt}
    (hp : ∃ a ∈ A, hits a p)
    (h : ∀ a ∈ A, a.1 * (q.1 - p.1) < q.2 - p.2) : rank A p < rank A q := by
  classical
  have below (a : Line) (ha : a ∈ A) (hle : a.1 * p.1 + a.2 ≤ p.2) :
      a.1 * q.1 + a.2 < q.2 := by linarith only [h a ha, hle]
  unfold rank
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).2 ?_
  · intro a ha
    obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha, below a ha hlt.le⟩
  · obtain ⟨a, ha, he⟩ := hp
    change a.1 * p.1 + a.2 = p.2 at he
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, below a ha he.le⟩,
      fun hmem => (Finset.mem_filter.mp hmem).2.ne he⟩

/-- For two strictly slope-separated families, the pair of lower ranks
identifies every common point of their levels, including ties within a family. -/
theorem rankPair_injOn {A B : Finset Line} (hsep : ∀ a ∈ A, ∀ b ∈ B, a.1 < b.1) :
    Set.InjOn (fun p => (rank A p, rank B p))
      {p : Pt | (∃ a ∈ A, hits a p) ∧ (∃ b ∈ B, hits b p)} := by
  classical
  obtain ⟨γ, hAγ, hγB⟩ : ∃ γ : ℝ, (∀ a ∈ A, a.1 < γ) ∧ (∀ b ∈ B, γ < b.1) := by
    simpa using Finset.exists_between' (A.image Prod.fst) (B.image Prod.fst) (by simpa using hsep)
  -- When moving right, compare the vertical displacement with `γ` times the horizontal one.
  have no_right {p q : Pt} (hp : ∃ a ∈ A, hits a p) (hq : ∃ b ∈ B, hits b q)
      (hA : rank A p = rank A q) (hB : rank B p = rank B q) (hx : p.1 < q.1) : False := by
    rcases le_total (γ * (q.1 - p.1)) (q.2 - p.2) with h | h
    · apply (rank_lt_of_rise (q := q) hp ?_).ne hA
      intro a ha
      exact (mul_lt_mul_of_pos_right (hAγ a ha) (sub_pos.mpr hx)).trans_le h
    · apply (rank_lt_of_rise (q := p) hq ?_).ne hB.symm
      intro b hb
      have hbγ := mul_lt_mul_of_pos_right (hγB b hb) (sub_pos.mpr hx)
      linarith only [hbγ, h]
  have no_up {p q : Pt} (hx : p.1 = q.1) (hp : ∃ a ∈ A, hits a p)
      (hA : rank A p = rank A q) (hy : p.2 < q.2) : False := by
    apply (rank_lt_of_rise (q := q) hp ?_).ne hA
    intro a _
    rwa [hx, sub_self, mul_zero, sub_pos]
  intro p hp q hq he
  have hA : rank A p = rank A q := congrArg Prod.fst he
  have hB : rank B p = rank B q := congrArg Prod.snd he
  have hx : p.1 = q.1 := le_antisymm (le_of_not_gt (no_right hq.1 hp.2 hA.symm hB.symm))
    (le_of_not_gt (no_right hp.1 hq.2 hA hB))
  exact Prod.ext hx (le_antisymm (le_of_not_gt (no_up hx.symm hq.1 hA.symm))
    (le_of_not_gt (no_up hx hp.1 hA)))

/-- A single line's contribution to the lower rank. -/
private noncomputable def below (a : Line) (p : Pt) : ℕ :=
  if a.1 * p.1 + a.2 < p.2 then 1 else 0

private theorem rank_eq_sum (A : Finset Line) (p : Pt) :
    rank A p = ∑ a ∈ A, below a p := by simp [rank, below]

/-- The triangle inequality for sums of natural-valued observables. -/
private theorem dist_sum_le {ι : Type*} (s : Finset ι) (f g : ι → ℕ) :
    Nat.dist (∑ a ∈ s, f a) (∑ a ∈ s, g a) ≤ ∑ a ∈ s, Nat.dist (f a) (g a) := by
  classical
  have hadd (x y z w : ℕ) : Nat.dist (x + y) (z + w) ≤ Nat.dist x z + Nat.dist y w := by
    simpa only [Nat.dist_add_add_right, Nat.dist_add_add_left] using
      Nat.dist.triangle_inequality (x + y) (z + y) (z + w)
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hadd _ _ _ _).trans (Nat.add_le_add_left ih _)

/-- Telescoping adjacent differences: a monotone or antitone sequence with
values in `{0,1}` spends at most one unit of total variation. -/
private theorem variation_le_one {k : ℕ} (f : Fin (k + 1) → ℕ)
    (hf : ∀ i, f i ≤ 1) (hm : Monotone f ∨ Antitone f) :
    ∑ i : Fin k, Nat.dist (f i.castSucc) (f i.succ) ≤ 1 := by
  have htel := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rcases hm with hm | hm
  · have h : (∑ i : Fin k, Nat.dist (f i.castSucc) (f i.succ)) +
          (∑ i : Fin k, f i.castSucc) = ∑ i : Fin k, f i.succ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hi := hm (Fin.castSucc_le_succ i)
      rw [Nat.dist_eq_sub_of_le hi, Nat.sub_add_cancel hi]
    have hend := hf (Fin.last k)
    omega
  · have h : (∑ i : Fin k, Nat.dist (f i.castSucc) (f i.succ)) +
          (∑ i : Fin k, f i.succ) = ∑ i : Fin k, f i.castSucc := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hi := hm (Fin.castSucc_le_succ i)
      rw [Nat.dist_eq_sub_of_le_right hi, Nat.sub_add_cancel hi]
    have hstart := hf 0
    omega

/-- On `l`, as `x` increases, the gap above `a` has slope `l.1 - a.1`.
Consequently the strict below-indicator is monotone in one direction. -/
private theorem below_mono_or_anti (a l : Line) {k : ℕ} (p : Fin (k + 1) → Pt)
    (hL : ∀ i, hits l (p i)) (hm : Monotone (fun i => (p i).1)) :
    Monotone (fun i => below a (p i)) ∨ Antitone (fun i => below a (p i)) := by
  change ∀ i, l.1 * (p i).1 + l.2 = (p i).2 at hL
  rcases le_total a.1 l.1 with h | h
  · left
    intro i j hij
    by_cases hi : a.1 * (p i).1 + a.2 < (p i).2
    · have hprod := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm hij))
      have hj : a.1 * (p j).1 + a.2 < (p j).2 := by linarith only [hprod, hi, hL i, hL j]
      simp [below, hi, hj]
    · simp [below, hi]
  · right
    intro i j hij
    by_cases hj : a.1 * (p j).1 + a.2 < (p j).2
    · have hprod := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm hij))
      have hi : a.1 * (p i).1 + a.2 < (p i).2 := by linarith only [hprod, hj, hL i, hL j]
      simp [below, hi, hj]
    · simp [below, hj]

/-- Along an abscissa-ordered list of points on a line, total rank variation is
at most the number of generating lines. -/
theorem rank_variation (A : Finset Line) (l : Line) {k : ℕ} (p : Fin (k + 1) → Pt)
    (hL : ∀ i, hits l (p i)) (hm : Monotone (fun i => (p i).1)) :
    ∑ i : Fin k, Nat.dist (rank A (p i.castSucc)) (rank A (p i.succ)) ≤ A.card := by
  calc
    _ ≤ ∑ i : Fin k, ∑ a ∈ A, Nat.dist (below a (p i.castSucc)) (below a (p i.succ)) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [rank_eq_sum]
      exact dist_sum_le A _ _
    _ = ∑ a ∈ A, ∑ i : Fin k, Nat.dist (below a (p i.castSucc)) (below a (p i.succ)) :=
      Finset.sum_comm
    _ ≤ ∑ _a ∈ A, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro a _
      apply variation_le_one (fun i => below a (p i)) _ (below_mono_or_anti a l p hL hm)
      intro i
      unfold below
      split <;> decide
    _ = A.card := by simp

end RankLoc
