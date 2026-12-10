import Submission.SplitTourWords
import Submission.SplitTourSwap

/-! Split a bipartite closed trail into simple cycles, charging the splits against its
cyclic stride-two descents. -/

namespace EG
namespace SplitTourAux

variable {E : ES} {A : VS} {w : List ℕ}

/-- The edge hypothesis in either traversal direction, regardless of the sorted edge code. -/
private theorem flip_side (hb : ∀ e ∈ E, e.1 ∈ A ↔ e.2 ∉ A) {x y : ℕ} (he : ed x y ∈ E) :
    x ∈ A ↔ y ∉ A := by
  have hc := hb _ he
  rcases le_total x y with h | h
  · simpa [ed, h] using hc
  · have : y ∈ A ↔ x ∉ A := by simpa [ed, h] using hc
    tauto

/-- The successor bijection interchanges the two classes, so their occurrence counts
are equal and the length of the closed word is even. -/
private theorem counts_and_length (hb : ∀ e ∈ E, e.1 ∈ A ↔ e.2 ∉ A) (he : we w ⊆ E) :
    w.countP (fun x => decide (x ∈ A)) = w.countP (fun x => decide (x ∉ A)) ∧
      w.length = 2 * w.countP (fun x => decide (x ∈ A)) := by
  let z := w.zip (w.rotate 1)
  have hf : z.map Prod.fst = w := List.map_fst_zip (by simp)
  have hs : z.map Prod.snd = w.rotate 1 := List.map_snd_zip (by simp)
  have hop (ab : ℕ × ℕ) (hab : ab ∈ z) : ab.1 ∈ A ↔ ab.2 ∉ A := by
    apply flip_side hb (he ?_)
    change ed ab.1 ab.2 ∈ (pel (closeW w)).toFinset
    rw [List.mem_toFinset, pel_close_zip, ← List.map_uncurry_zip_eq_zipWith]
    exact List.mem_map_of_mem (f := Function.uncurry ed) hab
  have hc : w.countP (fun x => decide (x ∈ A)) = w.countP (fun x => decide (x ∉ A)) := calc
    _ = (z.map Prod.fst).countP (fun x => decide (x ∈ A)) := by rw [hf]
    _ = (z.map Prod.snd).countP (fun x => decide (x ∉ A)) := by
      simp only [List.countP_map]
      exact List.countP_congr fun ab hab => by simpa using hop ab hab
    _ = _ := by rw [hs]; exact (List.rotate_perm _ _).countP_eq _
  have hl := List.length_eq_countP_add_countP (l := w) (fun x => decide (x ∈ A))
  simp only [decide_eq_true_eq] at hl
  exact ⟨hc, by omega⟩

private theorem front_three (hw : 3 ≤ w.length) {x : ℕ} (hx : x ∈ w) :
    ∃ k y z t, w.rotate k = x :: y :: z :: t := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  have ht : 2 ≤ (t ++ s).length := by simp only [List.length_append, List.length_cons] at *; omega
  cases hts : t ++ s with
  | nil => simp [hts] at ht
  | cons y u =>
    cases u with
    | nil => simp [hts] at ht
    | cons z u => exact ⟨s.length, y, z, u, by simp [hts]⟩

/-- Every occurrence of `x` has a stride-two successor different from `x` on the
same side: otherwise the intervening steps would immediately reuse an edge. -/
private theorem stride_witness (hb : ∀ e ∈ E, e.1 ∈ A ↔ e.2 ∉ A) (hw : TrailW w)
    (he : we w ⊆ E) {x : ℕ} (hx : x ∈ w) :
    ∃ z ∈ w, (x ∈ A ↔ z ∈ A) ∧ x ≠ z ∧ (z < x → (x, z) ∈ falls w) := by
  obtain ⟨k, y, z, t, hrot⟩ := front_three hw.1 hx
  have hsub : we (x :: y :: z :: t) ⊆ E := by simpa only [← hrot, we_rotate] using he
  have hxy := flip_side hb (hsub (show ed x y ∈ we (x :: y :: z :: t) by simp [we, pe, pel, closeW]))
  have hyz := flip_side hb (hsub (show ed y z ∈ we (x :: y :: z :: t) by simp [we, pe, pel, closeW]))
  have hn : (pel (closeW (x :: y :: z :: t))).Nodup := hrot ▸ (trail_rotate hw k).2
  have hne : x ≠ z := by
    rintro rfl
    change (ed x y :: ed y x :: _).Nodup at hn
    exact (List.nodup_cons.mp hn).1 (List.mem_cons.mpr (Or.inl (ed_comm _ _)))
  have hz : z ∈ w.rotate k := by simp [hrot]
  refine ⟨z, List.mem_rotate.mp hz, by tauto, hne, fun hlt => ?_⟩
  apply (falls_rotate w k).subset
  rw [hrot]
  simp [falls, hlt]

/-- At the largest visited vertex in a side, the stride-two step must descend. -/
private theorem fall_in_side (hb : ∀ e ∈ E, e.1 ∈ A ↔ e.2 ∉ A) (hw : TrailW w)
    (he : we w ⊆ E) {v : ℕ} (hv : v ∈ w) :
    ∃ ab ∈ falls w, ab.1 ∈ A ↔ v ∈ A := by
  classical
  let s := w.toFinset.filter (fun x => x ∈ A ↔ v ∈ A)
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, Iff.rfl⟩⟩
  let m := s.max' hs
  obtain ⟨hmw, hmc⟩ := Finset.mem_filter.mp (s.max'_mem hs)
  obtain ⟨z, hzw, hzc, hne, hf⟩ := stride_witness hb hw he (List.mem_toFinset.mp hmw)
  have hzs : z ∈ s := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hzw, hzc.symm.trans hmc⟩
  exact ⟨(m, z), hf (lt_of_le_of_ne (s.le_max' z hzs) hne.symm), hmc⟩

/-- The two side maxima give *distinct* descents. This works even if vertices repeat. -/
private theorem two_le_drops (hb : ∀ e ∈ E, e.1 ∈ A ↔ e.2 ∉ A) (hw : TrailW w)
    (he : we w ⊆ E) : 2 ≤ drops w := by
  obtain ⟨hc, hl⟩ := counts_and_length hb he
  have hlen := hw.1
  have hin : ∃ x ∈ w, x ∈ A := by
    simpa using (show 0 < w.countP (fun x => decide (x ∈ A)) by omega)
  have hout : ∃ y ∈ w, y ∉ A := by
    simpa using (show 0 < w.countP (fun y => decide (y ∉ A)) by omega)
  obtain ⟨x, hx, hxA⟩ := hin
  obtain ⟨y, hy, hyA⟩ := hout
  obtain ⟨p, hp, hpx⟩ := fall_in_side hb hw he hx
  obtain ⟨q, hq, hqy⟩ := fall_in_side hb hw he hy
  have hpq : p ≠ q := by rintro rfl; exact hyA (hqy.mp (hpx.mpr hxA))
  have hcard : 1 < (falls w).toFinset.card := Finset.one_lt_card.mpr
    ⟨p, List.mem_toFinset.mpr hp, q, List.mem_toFinset.mpr hq, hpq⟩
  exact hcard.trans_le (falls w).toFinset_card_le

private theorem simple_piece (hw : TrailW w) (hn : w.Nodup) : Piece (we w) := by
  cases w with
  | nil => have := hw.1; simp at this
  | cons x t => exact Or.inr ⟨closeW (x :: t), ⟨x, t, by simp [closeW], hn, hw.1⟩, rfl⟩

private theorem drops_cut_trails {x : ℕ} {l r : List ℕ}
    (hl : TrailW (x :: l)) (hr : TrailW (x :: r)) :
    drops (x :: l) + drops (x :: r) ≤ drops ((x :: l) ++ (x :: r)) + 1 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (show l ≠ [] by
    rintro rfl; have := hl.1; simp at this)
  obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil (show r ≠ [] by
    rintro rfl; have := hr.1; simp at this)
  exact drops_cut x a b l r

end SplitTourAux

open SplitTourAux in
/-- A bipartite cyclic trail has a cycle cover charged to its stride-two descents,
with one descent to spare. No assumptions on how the trail was constructed are needed. -/
theorem splitTour {E : ES} {S A : VS} {w : List ℕ} (h : On E S)
    (hb : ∀ e ∈ E, (e.1 ∈ A) ↔ (e.2 ∉ A)) (hw : TrailW w) (he : we w ⊆ E) :
    Cov (we w) (drops w - 1) := by
  induction w using (measure (List.length (α := ℕ))).wf.induction with
  | _ w ih =>
    by_cases hs : w.Nodup
    · apply (Cov.one (simple_piece hw hs)).mono
      have := two_le_drops hb hw he
      omega
    obtain ⟨k, x, l, r, hrot⟩ := rotate_to_cut hs
    have hwe : we w = we (x :: l) ∪ we (x :: r) := by rw [← we_rotate w k, hrot, we_cut]
    obtain ⟨hel, her⟩ := Finset.union_subset_iff.mp (hwe ▸ he)
    have hnd := (trail_rotate hw k).2
    rw [hrot, pel_cut] at hnd
    obtain ⟨hnl, hnr, hd⟩ := List.nodup_append'.mp hnd
    have hl : TrailW (x :: l) := ⟨cut_length h hnl hel, hnl⟩
    have hr : TrailW (x :: r) := ⟨cut_length h hnr her, hnr⟩
    have hlen := congrArg List.length hrot
    simp only [List.length_rotate, List.length_append] at hlen
    have ltL : (x :: l).length < w.length := by have := hr.1; omega
    have ltR : (x :: r).length < w.length := by have := hl.1; omega
    have left := ih (x :: l) ltL hl hel
    have right := ih (x :: r) ltR hr her
    have hcost := drops_cut_trails hl hr
    rw [← hrot, drops_rotate] at hcost
    have hdl := two_le_drops hb hl hel
    have hdr := two_le_drops hb hr her
    rw [hwe]
    exact (left.union right (List.disjoint_toFinset_iff_disjoint.mpr hd)).mono (by omega)

end EG
