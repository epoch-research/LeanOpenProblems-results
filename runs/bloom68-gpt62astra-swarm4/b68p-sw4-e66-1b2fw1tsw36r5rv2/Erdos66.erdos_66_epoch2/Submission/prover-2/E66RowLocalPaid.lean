import Submission.E66RowLocal

/-! # Which old tests pay for the promoted bits?

`promoted` uses full old upper slots. At *every* ordered pair of calendar epochs the
new half is on the grid of every old native width. Hence there is no unpaid
straddling slot. `not_early` shows that, on the complement of the early-prefix cut,
all these links are among the monitored prefix, and the whole half gap is covered.
-/
noncomputable section
namespace E66RowLocal
open E66Layout E66Calendar E66Incidence

def promoted (L R : Layout) := L.links.filter fun e => e.ys.stop ≤ R.half

theorem promoted_erasable {L R : Layout} (reg : L.Regular) : Erasable L R (promoted L R) := by
  intro e he h
  have pos := (reg.ypos.1 e.ys (Finset.mem_image_of_mem _ he)).1
  have stop := (Finset.mem_filter.mp h).2
  change 0 < e.bits at pos; change e.y + e.bits ≤ R.half at stop; omega

private theorem base_dvd_half (m : Mode) (w v : ℕ) : w ∣ (m.snapshot w v).half := by
  rw [Mode.snapshot_half]; apply dvd_add (dvd_mul_left ..)
  exact dvd_mul_of_dvd_right (by cases m <;> simp [Mode.jump]) _

/-- Across a partial merge a wide native slot cannot straddle a later half boundary.
This includes the singleton-width jump when advancing to its sorted state. -/
private theorem width_dvd_within {m : Mode} {w u v : ℕ} {e : Link}
    (huv : u ≤ v) (he : e ∈ (m.snapshot w u).links) : e.bits ∣ (m.snapshot w v).half := by
  rcases Mode.snapshot_width he with eq | eq
  · rw [eq]; exact base_dvd_half ..
  cases m with
  | grow q => rw [eq]; exact base_dvd_half ..
  | merge q =>
    rw [eq, Mode.snapshot_half]; change 2*w ∣ 2*q*w + min v q*(2*w)
    use q+min v q; ring
  | single =>
    by_cases hz : u = 0
    · rw [hz,Mode.snapshot_zero] at he
      rw [uniform_width he]; exact base_dvd_half ..
    · have hv : Mode.single.promotions ≤ v := by change 1 ≤ v; omega
      rw [eq,Mode.snapshot_sort w hv]; exact dvd_mul_left ..

/-- Actual width divisibility for distant epochs as well: no assumption about gaps
between level changes and no requirement that the number of slots be constant. -/
theorem ordered_width_dvd_half (C : Shape) {s t : ℕ} (ord : s ≤ t) {e : Link}
    (he : e ∈ (C.layout s).links) : e.bits ∣ (C.layout t).half := by
  have hround : C.roundOf s ≤ C.roundOf t := by
    by_contra! bad
    have h := ((C.roundOf_eq_iff t _).1 rfl).2
    have j := ((C.roundOf_eq_iff s _).1 rfl).1
    have k : C.first (C.roundOf t+1) ≤ C.first (C.roundOf s) := C.first_strictMono.monotone bad; omega
  rcases hround.eq_or_lt with eq | lt
  · change e ∈ ((C.mode (C.roundOf s)).snapshot (C.w (C.roundOf s)) (C.stepOf s)).links at he
    rw [eq] at he
    apply width_dvd_within _ he
    have h := (C.coordinates s).2; rw [eq] at h; have := (C.coordinates t).2; omega
  · have dvd {i j : ℕ} (le : i ≤ j) : C.w i ∣ C.w j :=
      pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (C.w_monotone le))
    have H := base_dvd_half (C.mode (C.roundOf t)) (C.w (C.roundOf t)) (C.stepOf t)
    rcases C.layout_width he with h | h <;> rw [h] <;> exact (dvd (by omega)).trans H

/-- Full old upper slots contained below the new half cover the entire promotable
interval. The clipping by the old top is necessary at widely separated epochs. -/
theorem gap_le_promoted {L R : Layout} (reg : L.Regular)
    (aligned : ∀ e ∈ L.links, e.bits ∣ R.half) :
    min (2*L.half) R.half - L.half ≤ ∑ e ∈ promoted L R, e.bits := by
  classical
  let W (e : Link) := Finset.Ico e.y e.ys.stop
  have sub : Finset.Ico L.half (min (2*L.half) R.half) ⊆ (promoted L R).biUnion W := by
    intro b hb
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hb
    obtain ⟨s,⟨hs,hl,hr⟩,_⟩ := reg.ypos.2 b lo (hi.trans_le (min_le_left ..))
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
    have lt : e.y < R.half := hl.trans_lt (hi.trans_le (min_le_right ..))
    have dvd : e.bits ∣ R.half-e.y := Nat.dvd_sub (aligned _ he) (reg.align e he).2
    have small := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dvd
    apply Finset.mem_biUnion.mpr; refine ⟨e,Finset.mem_filter.mpr ⟨he,?_⟩,Finset.mem_Ico.mpr ⟨hl,hr⟩⟩
    change e.y+e.bits ≤ R.half; omega
  have cnt := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  simpa only [Nat.card_Ico,W,Link.ys,Slot.stop,Nat.add_sub_cancel_left] using cnt

/-- If even one monitored upper slot is not yet below the new half then the entire
new half-gap comes *before* that monitor. Thus every fully promoted test is active
as soon as the first `r` physical links are active. -/
theorem not_early {L R : Layout} (reg : L.Regular) {r : ℕ} (h : ¬Early L R r) :
    R.half < 2*L.half ∧ promoted L R ⊆ firstLinks L r := by
  unfold Early at h; push Not at h; obtain ⟨e,he,h⟩ := h
  have le := Finset.mem_filter.mp he
  have top := (reg.ypos.1 _ (Finset.mem_image_of_mem _ le.1)).2.2
  refine ⟨h.trans_le top,?_⟩
  intro f hf; obtain ⟨hf,stop⟩ := Finset.mem_filter.mp hf
  have y : f.y ≤ e.y := by
    by_contra! hy
    have p := (reg.ypos.1 _ (Finset.mem_image_of_mem _ hf)).1
    have before : f.y < e.ys.stop := by change 0 < f.bits at p; change f.y+f.bits ≤ R.half at stop; omega
    have fr := reg.y_range hf
    obtain ⟨s,_,uniq⟩ := reg.ypos.2 f.y fr.1 fr.2
    have eq := (uniq _ ⟨Finset.mem_image_of_mem _ le.1,hy.le,before⟩).trans
      (uniq _ ⟨Finset.mem_image_of_mem _ hf,le_rfl,Nat.lt_add_of_pos_right p⟩).symm
    exact hy.ne (congrArg Slot.start eq)
  refine Finset.mem_filter.mpr ⟨hf,lt_of_le_of_lt ?_ le.2⟩
  exact Finset.card_le_card fun k hk => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,((Finset.mem_filter.mp hk).2).trans_le y⟩

theorem ordered_promoted_bits (C : Shape) {s t : ℕ} (ord : s ≤ t)
    (clip : (C.layout t).half ≤ 2*(C.layout s).half) :
    (C.layout t).half ≤ (C.layout s).half + ∑ e ∈ promoted (C.layout s) (C.layout t), e.bits := by
  have h := gap_le_promoted (C.layout_regular s) (fun _ he => ordered_width_dvd_half C ord he)
  rw [min_eq_right clip] at h; omega

/-- The strict complement of the numerical few cutoff really permits erasing the
first `r` native tests. No rank-availability hypothesis is needed at seams. -/
theorem early_of_large_gap (C : Shape) {s t r : ℕ} (ord : s ≤ t)
    (many : (C.layout s).half + ∑ e ∈ firstLinks (C.layout s) r, e.bits < (C.layout t).half) :
    Early (C.layout s) (C.layout t) r := by
  by_contra h
  obtain ⟨clip,sub⟩ := not_early (C.layout_regular s) h
  have bits := ordered_promoted_bits C ord clip.le
  have le := Finset.sum_le_sum_of_subset (f := Link.bits) sub
  omega

end E66RowLocal
