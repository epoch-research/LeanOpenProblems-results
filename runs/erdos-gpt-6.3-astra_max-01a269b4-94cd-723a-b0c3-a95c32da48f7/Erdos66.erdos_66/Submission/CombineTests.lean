import Submission.Trial
import Submission.MeanBounds

/-! Combining the six graph tests with the bound for the distant pool. -/
namespace Erdos66.Book
open Finset

variable {B : Book} {q : Params} {b : ℕ} {τ u : Table} {ω : Key → Bool}

/-- First separate the near range from the whole tail `G`. Only for the actual
counts do we need the finer splitting of `G` into middle, outer and distant. -/
private lemma test_partition (hR : (q.R : ℝ) ≤ 3/2*q.α*b) (b₀ : ℕ) :
    ∃ N G M O : Finset ℕ, Near q b N ∧ Middle q b M ∧ Outer q b O ∧
      (∀ a ∈ G, a ≤ b ∧ q.R < b - a) ∧
      (∀ f : ℕ → ℝ, ∑ a ∈ Icc b₀ b, f a = (∑ a ∈ N, f a) + ∑ a ∈ G, f a) ∧
      (∀ f : ℕ → ℝ, ∑ a ∈ G, f a =
        (∑ a ∈ M, f a) + (∑ a ∈ O, f a) + ∑ a ∈ farSet q b₀ b, f a) := by
  classical
  let N := (Icc b₀ b).filter fun a ↦ b - a ≤ q.R
  let G := (Icc b₀ b).filter fun a ↦ ¬ b - a ≤ q.R
  let C := G.filter fun a ↦ q.Close a b
  let P := fun a : ℕ ↦ (b : ℝ) - a ≤ q.c*b
  have hN : Near q b N := by
    refine ⟨?_, fun _ ha ↦ (mem_filter.mp ha).2⟩
    intro a ha
    obtain ⟨ha, h⟩ := mem_filter.mp ha
    have hab := (mem_Icc.mp ha).2
    refine mem_neighborhood.mpr ⟨hab, le_trans ?_ hR⟩
    rw [← Nat.cast_sub hab]
    exact Nat.cast_le.mpr h
  have hG : ∀ a ∈ G, a ≤ b ∧ q.R < b - a := by
    intro a ha
    obtain ⟨ha, h⟩ := mem_filter.mp ha
    exact ⟨(mem_Icc.mp ha).2, lt_of_not_ge h⟩
  have hC : C ⊆ neighborhood q b := fun _ ha ↦ mem_neighborhood.mpr (mem_filter.mp ha).2
  have gap (a : ℕ) (ha : a ∈ C) := (hG a (mem_filter.mp ha).1).2
  have hD : G.filter (fun a ↦ ¬q.Close a b) = farSet q b₀ b := by
    ext a
    simp only [G, farSet, mem_filter]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
    exact fun hg ↦ h.2 (mem_neighborhood.mp (hN.1 (mem_filter.mpr ⟨h.1, hg⟩)))
  refine ⟨N, G, C.filter P, C.filter (fun a ↦ ¬P a), hN,
    ⟨(filter_subset ..).trans hC, ?_⟩, ⟨(filter_subset ..).trans hC, ?_⟩, hG,
    fun f ↦ (sum_filter_add_sum_filter_not (Icc b₀ b) (fun a ↦ b - a ≤ q.R) f).symm, ?_⟩
  · intro a ha
    obtain ⟨ha, hp⟩ := mem_filter.mp ha
    exact ⟨gap a ha, hp⟩
  · intro a ha
    obtain ⟨ha, hp⟩ := mem_filter.mp ha
    exact ⟨gap a ha, lt_of_not_ge hp⟩
  · intro f
    rw [sum_filter_add_sum_filter_not, ← hD]
    exact (sum_filter_add_sum_filter_not G (fun a ↦ q.Close a b) f).symm

/-- Reunite the ordinary and exceptional edges for each padding, then squeeze
between the contraction and the enlargement. -/
private lemma near_actual {I : Finset ℕ} {n : ℤ} (s : B.Sites q b) (m : B.MeanOK q b q.ε)
    (hI : Near q b I) (h : ∀ p f : Bool, B.Accurate τ u ω q (some p) (some f) I b n) :
    |(∑ a ∈ I, actual (B.chosen τ u ω) a b n) - b * ∑ a ∈ I, ideal a b n| ≤ 5*q.ε*b := by
  have pad (p : Bool) :
      |B.estimate τ u q (some p) none I b n (draw ω) - b * ∑ a ∈ I, ideal a b n| ≤
        5*q.ε*b := by
    refine (abs_sub_le _ (B.estimate τ u q (some p) none I b n B.prob) _).trans ?_
    rw [show 5*q.ε*b = (2*q.ε*b + 2*q.ε*b) + q.ε*b by ring]
    refine add_le_add ?_ (m.near τ u (some p) I n hI)
    rw [estimate_split, estimate_split, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (h p false) (h p true))
  obtain ⟨hlo, hhi⟩ := s.sand_estimate hI.1 τ u ω n
  rw [← s.actual_eq hI.1 τ u ω n, abs_le]
  exact ⟨(abs_le.mp (pad false)).1.trans (sub_le_sub hlo le_rfl),
    (sub_le_sub hhi le_rfl).trans (abs_le.mp (pad true)).2⟩

/-- The middle and outer tests each need only a one-sided estimate. -/
private lemma actual_upper {I : Finset ℕ} {n : ℤ} (s : B.Sites q b) (hI : I ⊆ neighborhood q b)
    (hm : B.estimate τ u q none none I b n B.prob ≤ q.ε*b)
    (h : B.Accurate τ u ω q none none I b n) :
    ∑ a ∈ I, actual (B.chosen τ u ω) a b n ≤ 3*q.ε*b := by
  rw [← s.actual_eq hI τ u ω n]
  linarith only [(abs_le.mp h).2, hm]

/-- The four padded near tests and the two unpadded tail tests suffice uniformly
in the target, once the distant pool is controlled. -/
theorem finish_tests : FinishTests := by
  intro B q b τ u π hR s m t b₀
  obtain ⟨N, G, M, O, hN, hM, hO, hG, splitNG, splitG⟩ := test_partition hR b₀
  let pass (i : (Bool × Bool) ⊕ Bool) (ω : Key → Bool) (n : ℤ) : Prop :=
    match i with
    | .inl (p, f) => B.Accurate τ u ω q (some p) (some f) N b n
    | .inr false => B.Accurate τ u ω q none none M b n
    | .inr true => B.Accurate τ u ω q none none O b n
  let fail (i : (Bool × Bool) ⊕ Bool) (ω : Key → Bool) := ∃ n ∈ targets b, ¬pass i ω n
  calc
    _ ≤ π.prob (fun ω ↦ ∃ i ∈ univ, fail i ω) := by
      refine π.prob_mono ?_
      rintro ω ⟨hpool, hfail⟩
      by_contra h
      apply hfail
      intro n hn
      have ok (i : (Bool × Bool) ⊕ Bool) : pass i ω n :=
        not_not.mp fun hi ↦ h ⟨i, mem_univ i, n, hn, hi⟩
      have hn' := near_actual s m hN (fun p f ↦ ok (.inl (p, f)))
      have hb := Nat.cast_nonneg (α := ℝ) b
      rw [splitNG, splitNG, mul_add, abs_le]
      constructor
      · have ha : 0 ≤ ∑ a ∈ G, actual (B.chosen τ u ω) a b n :=
          sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith only [(abs_le.mp hn').1, ha, mul_nonneg q.he.le hb,
          mul_le_mul_of_nonneg_left (ideal_tail G n hG) hb]
      · have hm := actual_upper s hM.1
          ((m.middle τ u M n hM).trans (mul_le_mul_of_nonneg_right q.hv' hb)) (ok (.inr false))
        have ho := actual_upper s hO.1 (m.outer τ u O n hO) (ok (.inr true))
        have hi : 0 ≤ (b : ℝ) * ∑ a ∈ G, ideal a b n :=
          mul_nonneg hb (sum_nonneg fun a _ ↦ ideal_nonneg a b n)
        rw [splitG]
        linarith only [(abs_le.mp hn').2, hm, ho, hpool n hn, hi]
    _ ≤ ∑ i, π.prob (fail i) := π.prob_union_le univ fail
    _ ≤ ∑ _i : (Bool × Bool) ⊕ Bool, 1/(b:ℝ)^3 := by
      refine sum_le_sum fun i _ ↦ ?_
      rcases i with ⟨p, f⟩ | (_ | _)
      · exact t.near p f N hN
      · exact t.middle M hM
      · exact t.outer O hO
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
        nsmul_eq_mul]
      push_cast
      ring

end Erdos66.Book
