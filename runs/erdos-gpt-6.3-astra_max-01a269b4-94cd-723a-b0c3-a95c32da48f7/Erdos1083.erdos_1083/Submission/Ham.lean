import FormalConjecturesUtil
import Submission.HamSphere

/-!
# A discrete ham sandwich theorem for homogeneous hyperplanes

A strict majority on a specified side is an open condition on the normal.
If there were no bisecting normal, the strict majorities and their antipodes
would cover the sphere. A Lebesgue number for this cover would give precisely
the labeling ruled out by the mod-two cochain argument in `HamSphere`.
-/

open Finset Metric

namespace Erdos1083

namespace Ham

variable {I J E : Type} [Fintype I] [Fintype J]

/-- Fewer than `card J` antipodal pairs of open sets cannot cover the sphere
if the two sets in each pair are disjoint. -/
theorem avoid (hc : Fintype.card I < Fintype.card J)
    (U : I → Set (J → ℝ)) (hopen : ∀ i, IsOpen (U i))
    (hdisj : ∀ i x, x ∈ U i → -x ∉ U i) :
    ∃ x ∈ shell J, ∀ i, x ∉ U i ∧ -x ∉ U i := by
  classical
  by_contra hn
  have cover : ∀ x ∈ shell J, ∃ i, x ∈ U i ∨ -x ∈ U i := by
    intro x hx
    by_contra he
    apply hn
    exact ⟨x, hx, fun i => ⟨fun h => he ⟨i, Or.inl h⟩, fun h => he ⟨i, Or.inr h⟩⟩⟩
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
  have hj : Pi.single j 1 ∈ shell J := by
    simp [shell, Pi.single_apply, apply_ite abs]
  obtain ⟨i₀, _⟩ := cover _ hj
  let _ : Nonempty I := ⟨i₀⟩
  let V : I × Bool → Set (J → ℝ) :=
    fun a => if a.2 then U a.1 else Neg.neg ⁻¹' U a.1
  have ho : ∀ a, IsOpen (V a) := by
    rintro ⟨i, _ | _⟩
    · exact (hopen i).preimage continuous_neg
    · exact hopen i
  have hcov : shell J ⊆ ⋃ a, V a := by
    intro x hx
    apply Set.mem_iUnion.mpr
    obtain ⟨i, hi | hi⟩ := cover x hx
    · exact ⟨(i, true), hi⟩
    · exact ⟨(i, false), hi⟩
  obtain ⟨r, hr, hball⟩ := lebesgue_number_lemma_of_metric compact_shell ho hcov
  let P := fun (x : J → ℝ) (i : I) => ball x r ⊆ U i
  have hP : ∀ x ∈ shell J, ∃ i, P x i ∨ P (-x) i := by
    intro x hx
    obtain ⟨⟨i, _ | _⟩, hi⟩ := hball x hx
    · refine ⟨i, Or.inr ?_⟩
      intro y hy
      have hny : -y ∈ ball x r := by
        rw [mem_ball, ← dist_neg_neg (-y) x, neg_neg]
        exact mem_ball.mp hy
      have he : - -y ∈ U i := hi hny
      rwa [neg_neg] at he
    · exact ⟨i, Or.inl hi⟩
  -- Choose the color from a predicate unchanged by negation, then take the
  -- unique sign witnessing membership in that pair of open sets.
  let c := fun x => Classical.epsilon fun i => P x i ∨ P (-x) i
  have heven : ∀ x, c (-x) = c x := by
    intro x
    have e : (fun i => P (-x) i ∨ P (- -x) i) = (fun i => P x i ∨ P (-x) i) := by
      funext i
      rw [neg_neg, or_comm]
    exact congrArg Classical.epsilon e
  have hs : ∀ x ∈ shell J, P x (c x) ∨ P (-x) (c x) :=
    fun x hx => Classical.epsilon_spec (hP x hx)
  let lab := fun x => (c x, decide (x ∈ U (c x)))
  apply no_label hc lab hr
  · intro x hx
    apply Prod.ext (heven x)
    change decide (-x ∈ U (c (-x))) = !decide (x ∈ U (c x))
    rw [heven]
    rcases hs x hx with h | h
    · have hp := h (mem_ball_self hr)
      simp [hp, hdisj _ _ hp]
    · have hm := h (mem_ball_self hr)
      have hp : x ∉ U (c x) := fun he => hdisj _ _ he hm
      simp [hp, hm]
  · intro x hx y _ hxy he
    change c x = c y at he
    apply Prod.ext he
    change decide (x ∈ U (c x)) = decide (y ∈ U (c y))
    rw [← he]
    have hyx := (dist_comm y x).trans_lt hxy
    rcases hs x hx with h | h
    · have hp := h (mem_ball_self hr)
      have hq := h (mem_ball.mpr hyx)
      simp [hp, hq]
    · have hm := h (mem_ball_self hr)
      have hn' := h (mem_ball.mpr ((dist_neg_neg y x).trans_lt hyx))
      have hp : x ∉ U (c x) := fun he => hdisj _ _ he hm
      have hq : y ∉ U (c x) := fun he => hdisj _ _ he hn'
      simp [hp, hq]

private def majority (s : Finset E) (v : E → J → ℝ) : Set (J → ℝ) :=
  {x | s.card < 2 * (s.filter (fun e => 0 < ∑ j, x j * v e j)).card}

private lemma majority_open (s : Finset E) (v : E → J → ℝ) : IsOpen (majority s v) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let t := s.filter (fun e => 0 < ∑ j, x j * v e j)
  have ht : s.card < 2 * t.card := hx
  let O := fun e => {y : J → ℝ | 0 < ∑ j, y j * v e j}
  have ho : ∀ e, IsOpen (O e) := by
    intro e
    apply isOpen_lt continuous_const
    fun_prop
  have hm : x ∈ ⋂ e ∈ t, O e := by
    exact Set.mem_iInter.mpr fun e => Set.mem_iInter.mpr fun he => (mem_filter.mp he).2
  have hopen : IsOpen (⋂ e ∈ t, O e) := isOpen_biInter_finset fun e _ => ho e
  apply Filter.mem_of_superset (hopen.mem_nhds hm)
  intro y hy
  have hsub : t ⊆ s.filter (fun e => 0 < ∑ j, y j * v e j) := by
    intro e he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, Set.mem_iInter.mp (Set.mem_iInter.mp hy e) he⟩
  exact ht.trans_le (Nat.mul_le_mul_left _ (card_le_card hsub))

private lemma filter_neg (s : Finset E) (v : E → J → ℝ) (x : J → ℝ) :
    s.filter (fun e => 0 < ∑ j, (-x) j * v e j) =
      s.filter (fun e => ∑ j, x j * v e j < 0) := by
  apply filter_congr
  intro e _
  simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, neg_pos]

private lemma majority_disj (s : Finset E) (v : E → J → ℝ) (x : J → ℝ)
    (hp : x ∈ majority s v) : -x ∉ majority s v := by
  classical
  intro hm
  let a := s.filter (fun e => 0 < ∑ j, x j * v e j)
  let b := s.filter (fun e => ∑ j, x j * v e j < 0)
  have hd : Disjoint a b := by
    apply disjoint_left.mpr
    intro e ha hb
    exact (mem_filter.mp ha).2.not_gt (mem_filter.mp hb).2
  have hle : a.card + b.card ≤ s.card := by
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h₁ : s.card < 2 * a.card := hp
  have h₂ : s.card < 2 * b.card := by
    simpa only [majority, Set.mem_ofPred_eq, filter_neg] using hm
  omega

end Ham

/-- A nonzero homogeneous hyperplane normal simultaneously bisects the
finite collections `s i`, counting the two strict halfspaces separately. -/
theorem ham {I J E : Type} [Fintype I] [Fintype J]
    (h : Fintype.card I < Fintype.card J) (s : I → Finset E) (v : E → J → ℝ) :
    ∃ w : J → ℝ, w ≠ 0 ∧ ∀ i,
      2 * ((s i).filter (fun e => 0 < ∑ j, w j * v e j)).card ≤ (s i).card ∧
      2 * ((s i).filter (fun e => ∑ j, w j * v e j < 0)).card ≤ (s i).card := by
  obtain ⟨w, hw, hb⟩ := Ham.avoid h (fun i => Ham.majority (s i) v)
    (fun i => Ham.majority_open _ _) (fun i => Ham.majority_disj _ _)
  refine ⟨w, Ham.shell_ne_zero hw, fun i => ?_⟩
  obtain ⟨hp, hm⟩ := hb i
  simp only [Ham.majority, Set.mem_ofPred_eq, Ham.filter_neg] at hp hm
  exact ⟨not_lt.mp hp, not_lt.mp hm⟩

end Erdos1083
