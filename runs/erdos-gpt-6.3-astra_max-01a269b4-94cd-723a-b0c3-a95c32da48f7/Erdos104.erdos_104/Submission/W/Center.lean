import Submission.W.Win

noncomputable section
namespace Erdos104.W
open Erdos104 D A M

namespace CenterAux
variable {α : Type}

/-- Take a largest remaining ball, discarding the labels whose centers it covers. -/
lemma select (a : Finset α) (p : α → Pt) (r : α → ℝ) (hr : ∀ i ∈ a, 0 < r i)
    (s : Finset α) (hs : s ⊆ a) :
    ∃ t ⊆ s, (∀ i ∈ t, ∀ j ∈ t, i ≠ j → max (r i) (r j) < dist (p i) (p j)) ∧
      (s.card : ℝ) ≤ ∑ i ∈ t, mass a p (Metric.closedBall (p i) (r i)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp⟩
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s r hne
    let B := cut a p (Metric.closedBall (p x) (r x))
    have hxB : x ∈ B := mem_cut.mpr ⟨hs hx, Metric.mem_closedBall_self (hr x (hs hx)).le⟩
    have hss : s \ B ⊂ s :=
      ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h hx)).2 hxB⟩
    obtain ⟨t, ht, hsep, hmass⟩ := ih (s \ B) hss (Finset.sdiff_subset.trans hs)
    have hxt : x ∉ t := fun h => (Finset.mem_sdiff.mp (ht h)).2 hxB
    have gap : ∀ y ∈ t, max (r y) (r x) < dist (p y) (p x) := by
      intro y hy
      obtain ⟨hys, hyB⟩ := Finset.mem_sdiff.mp (ht hy)
      rw [max_eq_right (hmax y hys)]
      exact lt_of_not_ge fun h => hyB (mem_cut.mpr ⟨hs hys, Metric.mem_closedBall.mpr h⟩)
    refine ⟨insert x t, Finset.insert_subset hx (ht.trans Finset.sdiff_subset), ?_, ?_⟩
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hit
      · rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact (hij rfl).elim
        · rw [max_comm, dist_comm]
          exact gap _ hjt
      · rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact gap _ hit
        · exact hsep _ hit _ hjt hij
    · rw [Finset.sum_insert hxt, add_comm]
      have hcard : (s.card : ℝ) ≤ ((s \ B).card : ℝ) + B.card := by
        exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := s) (t := B))
      exact hcard.trans (add_le_add hmass le_rfl)

lemma coord {x y z u v : ℝ} (h : z ≤ x ↔ z ≤ y) (hx : |z - x| ≤ u) (hy : |z - y| ≤ v) :
    |x - y| ≤ max u v := by
  rw [abs_le] at hx hy ⊢
  by_cases hzx : z ≤ x
  · have hzy := h.mp hzx
    constructor <;> linarith [le_max_left u v, le_max_right u v]
  · have hzy := mt h.mpr hzx
    constructor <;> linarith [le_max_left u v, le_max_right u v]

open scoped Classical in
/-- At a point common to several selected balls, their centers occupy distinct quadrants. -/
lemma overlap (p : α → Pt) (r : α → ℝ) (t : Finset α)
    (hsep : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → max (r i) (r j) < dist (p i) (p j)) (z : Pt) :
    (t.filter fun i => z ∈ Metric.closedBall (p i) (r i)).card ≤ 4 := by
  let f : α → Bool × Bool := fun i => (decide (z.1 ≤ (p i).1), decide (z.2 ≤ (p i).2))
  rw [show (4 : ℕ) = (Finset.univ : Finset (Bool × Bool)).card by simp]
  refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
  intro i hi j hj heq
  obtain ⟨hit, hzi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjt, hzj⟩ := Finset.mem_filter.mp hj
  simp only [f, Prod.mk.injEq, decide_eq_decide] at heq
  simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff] at hzi hzj
  by_contra hij
  apply (hsep i hit j hjt hij).not_ge
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  exact ⟨coord heq.1 hzi.1 hzj.1, coord heq.2 hzi.2 hzj.2⟩

end CenterAux
theorem center {α β : Type} (a : Finset α) (p : α → Pt) (b : Finset β) (q : β → Pt)
    (C : β → ℝ) (hc : ∀ j ∈ b, 0 ≤ C j) (ha : a.Nonempty) :
    ∃ e ∈ a, ∀ r : ℝ, 0 < r →
      a.card * price b q C (Metric.closedBall (p e) r) ≤
        16 * (∑ j ∈ b, C j) * mass a p (Metric.closedBall (p e) r) := by
  classical
  by_contra! h
  choose! r hr hbad using h
  obtain ⟨t, ht, hsep, hmass⟩ := CenterAux.select a p r hr a (Finset.Subset.refl _)
  have htne : t.Nonempty := by
    have ha' : (0 : ℝ) < a.card := by exact_mod_cast ha.card_pos
    apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    simpa using ha'.trans_le hmass
  have hcost : (∑ i ∈ t, price b q C (Metric.closedBall (p i) (r i))) ≤
      16 * ∑ j ∈ b, C j := by
    unfold price cut
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hc j hj)
    exact_mod_cast (CenterAux.overlap p r t hsep (q j)).trans (by decide : (4 : ℕ) ≤ 16)
  have hstrict := Finset.sum_lt_sum_of_nonempty htne fun i hi => hbad i (ht hi)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hstrict
  have hC : 0 ≤ ∑ j ∈ b, C j := Finset.sum_nonneg hc
  apply hstrict.not_ge
  calc
    _ ≤ (a.card : ℝ) * (16 * ∑ j ∈ b, C j) :=
      mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
    _ = 16 * (∑ j ∈ b, C j) * a.card := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

end Erdos104.W
