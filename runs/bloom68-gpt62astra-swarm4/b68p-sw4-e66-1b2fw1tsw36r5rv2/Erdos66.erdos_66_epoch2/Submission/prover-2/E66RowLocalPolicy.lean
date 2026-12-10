import Submission.E66RowLocalCaps
import Submission.E66RowLocalFrame

/-! # One close/far monitor cut

Use twelve among the thirty-two active old monitors. The numerical inequality defining
`few` includes equality, and it implies the required right top slab. For every
identical/successive ordered pair it holds without any lower bound on the old number
of links (in particular in a singleton round). -/
noncomputable section
namespace E66RowLocal.Policy
open E66Calendar E66Layout E66Layout.SitePlan E66Incidence E66PhysicalGraph E66Far E66NearCaps

/-- One target-independent predicate, for both the medium and complementary far family. -/
def few (L : ℕ → Layout) (s t : ℕ) : Prop :=
  (L t).half ≤ (L s).half + ∑ l ∈ firstLinks (L s) 12, l.bits

def span (C : Shape) (t : ℕ) := 128*C.w (C.roundOf t)
def closeDel (L : ℕ → Layout) (d e : Address) := promoted (L d.1) (L e.1)
def farDel (L : ℕ → Layout) (d _e : Address) := firstLinks (L d.1) 12

private theorem rounds {C : Shape} {s t : ℕ} (h : s ≤ t) : C.roundOf s ≤ C.roundOf t := by
  by_contra! bad
  have hut := ((C.roundOf_eq_iff t _).1 rfl).2
  have hls := ((C.roundOf_eq_iff s _).1 rfl).1
  have k : C.first (C.roundOf t+1) ≤ C.first (C.roundOf s) := C.first_strictMono.monotone bad; omega

private theorem width_lo {C : Shape} {s : ℕ} {l : Link} (hl : l ∈ (C.layout s).links) :
    C.w (C.roundOf s) ≤ l.bits := by
  rcases C.layout_width hl with eq | eq <;> rw [eq]
  exact C.w_monotone (Nat.le_succ _)

private theorem width_hi {C : Shape} {s t : ℕ} (ord : s ≤ t) {l : Link} (hl : l ∈ (C.layout s).links) :
    l.bits ≤ 2*C.w (C.roundOf t) := by
  have h := C.w_monotone (rounds (C := C) ord)
  have j : C.w (C.roundOf s+1) ≤ 2*C.w (C.roundOf s) := by
    rcases C.step (C.roundOf s) with a | a
    · exact (C.fixed_axes a).2.le
    · rw [(C.rising_axes a).2]; omega
  rcases C.layout_width hl with eq | eq <;> omega

/-- A top slab of size 48 right base widths suffices; the installed span 128 has slack. -/
theorem few_slab {C : Shape} {s t : ℕ} (ord : s ≤ t) (h : few C.layout s t) :
    2*(C.layout t).half ≤ 2*(C.layout s).half + 48*C.w (C.roundOf t) := by
  change (C.layout t).half ≤ _ at h
  have H := Finset.sum_le_sum (s := firstLinks (C.layout s) 12) (g := fun _ => 2*C.w (C.roundOf t))
    (fun _ hl => width_hi ord (Finset.mem_filter.mp hl).1)
  rw [Finset.sum_const,nsmul_eq_mul,card_firstLinks (C.layout_regular s)] at H
  change (∑ l ∈ firstLinks (C.layout s) 12, l.bits) ≤ min 12 (C.layout s).links.card*(2*C.w (C.roundOf t)) at H
  have K := Nat.mul_le_mul_right (2*C.w (C.roundOf t)) (min_le_left 12 (C.layout s).links.card)
  omega

theorem few_top {C : Shape} {s t : ℕ} (ord : s ≤ t) (h : few C.layout s t) :
    2*(C.layout t).half - span C t ≤ 2*(C.layout s).half := by
  have := few_slab ord h; unfold span; omega

/-- No artificial exception when there are fewer than twelve monitors: take every
old physical link, and a single promotion is never beyond the whole old top. -/
theorem near_few (C : Shape) {s t : ℕ} (ord : s ≤ t) (step : t ≤ s+1) : few C.layout s t := by
  rcases (show t=s ∨ t=s+1 by omega) with rfl | rfl
  · exact Nat.le_add_right ..
  have reg := C.layout_regular s
  by_cases enough : 12 ≤ (C.layout s).links.card
  · have H := Finset.sum_le_sum (s := firstLinks (C.layout s) 12) (f := fun _ => C.w (C.roundOf s))
      (fun _ hl => width_lo (Finset.mem_filter.mp hl).1)
    rw [Finset.sum_const,nsmul_eq_mul,card_firstLinks reg,min_eq_left enough] at H
    unfold few; rw [C.layout_half_succ]
    rcases C.jump_choice (C.roundOf s) with j | j <;> rw [j] <;> split_ifs <;> omega
  · have full : firstLinks (C.layout s) 12 = (C.layout s).links :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset ..) (by rw [card_firstLinks reg,min_eq_right (by omega)])
    have clip : (C.layout (s+1)).half ≤ 2*(C.layout s).half := by
      by_cases g : C.stepOf s + 1 < C.count (C.roundOf s)
      · rw [C.layout_next_within g]; exact ((C.snapshot_half_bounds ..).2).trans (Nat.mul_le_mul_left _ (C.layout_half_bounds s).1)
      · rw [← C.layout_seam (Nat.le_of_not_gt g)]; omega
    unfold few; rw [full]
    exact (ordered_promoted_bits C (Nat.le_succ s) clip).trans (Nat.add_le_add_left
      (Finset.sum_le_sum_of_subset (f := Link.bits) (Finset.filter_subset ..)) _)

private theorem active12 {P : SitePlan} {s : ℕ} (active : firstLinks (P.layout s) 32 ⊆ P.active s) :
    firstLinks (P.layout s) 12 ⊆ P.active s := by
  intro l hl; have ⟨hm,j⟩ := Finset.mem_filter.mp hl
  exact active (Finset.mem_filter.mpr ⟨hm,lt_of_lt_of_le j (by decide : 12 ≤ 32)⟩)

/-- Units/products and the two numerical reference-width checks. This is all the
per-address native input to the three local cap fields. -/
structure NativeAt (P : SitePlan) (C : Shape) (d e : Address) (U : ℕ) : Prop extends Arith P d e U where
  pos : 0 < U
  base : wrappers P (C.w (C.roundOf e.1)) ≤ U
  out : wrappers P (C.w (C.roundOf e.1+1)) ≤ U

variable {P : SitePlan} {C : Shape} {d e : Address} {U : ℕ}

/-- The `Pair` constructors below plug directly into `cap_sparse` for the actual
central, close and far site sets respectively. `sched` may be reflexivity. -/
theorem NativeAt.central (N : NativeAt P C d e U) (sched : P.layout = C.layout) (ord : d.1 ≤ e.1) :
    Pair P d e ∅ U :=
  ⟨N.toArith,Frame.of_ordered C (congrFun sched _) (congrFun sched _) ord N.base N.out,N.pos,by simp [Erasable]⟩

theorem NativeAt.close (N : NativeAt P C d e U) (sched : P.layout = C.layout) (ord : d.1 ≤ e.1) :
    Pair P d e (closeDel P.layout d e) U :=
  ⟨N.toArith,(N.central sched ord).frame,N.pos,promoted_erasable (congrFun sched _ ▸ C.layout_regular _)⟩

theorem NativeAt.far (N : NativeAt P C d e U) (sched : P.layout = C.layout) (ord : d.1 ≤ e.1)
    (far : ¬few P.layout d.1 e.1) : Pair P d e (farDel P.layout d e) U := by
  refine ⟨N.toArith,(N.central sched ord).frame,N.pos,?_⟩
  unfold farDel; rw [sched] at far ⊢
  exact (early_of_large_gap C ord (Nat.lt_of_not_ge far)).erasable (C.layout_regular _)

/-- The tested field for all close windows, with the 32-monitor activation policy. -/
theorem NativeAt.close_tested (N : NativeAt P C d e U) (sched : P.layout = C.layout) (ord : d.1 ≤ e.1)
    (h : few P.layout d.1 e.1) (active : firstLinks (P.layout d.1) 32 ⊆ P.active d.1) :
    rootQ P e.1 / ((U:ℝ)^12 * rootQ P d.1) ≤ testedProduct P d.1 (closeDel P.layout d e) :=
  tested_small_gap C (congrFun sched _) (congrFun sched _) ord h (active12 active) (fun _ hl => hl)
    N.pos (fun l hl => (N.native.left l hl).2)

/-- For a near `t≤s+1` the few test is discharged by the shape, including the first epoch. -/
theorem NativeAt.near_tested (N : NativeAt P C d e U) (sched : P.layout = C.layout) (ord : d.1 ≤ e.1)
    (step : e.1 ≤ d.1+1) (active : firstLinks (P.layout d.1) 32 ⊆ P.active d.1) :
    rootQ P e.1 / ((U:ℝ)^12 * rootQ P d.1) ≤ testedProduct P d.1 (closeDel P.layout d e) :=
  N.close_tested sched ord (sched ▸ near_few C ord step) active

/-- Far tested field at an occupied cell. The old native budget does not need to
bound any new widths. No upper bound on the ratio of the two epoch ages. -/
theorem far_tested (C : Shape) {P : SitePlan} (s : ℕ) (hs : P.layout s = C.layout s) {U : ℕ}
    (active : firstLinks (P.layout s) 32 ⊆ P.active s) (nr : 12 ≤ (P.layout s).links.card)
    (pos : 0<U) (wrap : ∀ l ∈ firstLinks (P.layout s) 12, wrappers P l.bits ≤ U)
    (cost : U^2 ≤ 2^(C.w (C.roundOf s))) :
    (2:ℝ)^(6*C.w (C.roundOf s)) ≤ testedProduct P s (firstLinks (P.layout s) 12) := by
  apply tested_six (hs ▸ C.layout_regular s) nr pos (active12 active) (fun _ h => h) _ wrap cost
  intro l hl; apply width_lo; rw [← hs]; exact (Finset.mem_filter.mp hl).1

end E66RowLocal.Policy
