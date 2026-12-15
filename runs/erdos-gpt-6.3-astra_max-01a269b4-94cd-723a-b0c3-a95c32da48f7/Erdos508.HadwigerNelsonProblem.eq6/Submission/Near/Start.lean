import Submission.Near.Grid

namespace Near508
open Finset
noncomputable section

private def pt (i j : ℕ) : Grid := (i,j)

private theorem pt_ex (i j : ℕ) : pt i j + ex = pt (i+1) j := by simp [pt, ex]
private theorem pt_ey (i j : ℕ) : pt i j + ey = pt i (j+1) := by simp [pt, ey]

private theorem cancel_path (n : ℕ) (g : ℕ → K) :
    ∑ i ∈ range n, (g i + g (i+1)) = g 0 + g n := by
  induction n with
  | zero => rw [sum_range_zero, twice]
  | succ n ih => rw [sum_range_succ, ih, ← add_assoc, add_assoc (g 0) (g n) (g n), twice, add_zero]

/-- If all cells have zero parity, the horizontal crossing count is constant
between rows, since neither vertical side has a 0-1 edge. -/
private theorem square_parity (n : ℕ) (u : Grid → C)
    (hl : ∀ j ≤ n, u (pt 0 j) ≠ 1) (hr : ∀ j ≤ n, u (pt n j) ≠ 0)
    (ht : ∀ i ≤ n, u (pt i n) = 2) (hb : ∀ i ≤ n, u (pt i 0) = 0 ∨ u (pt i 0) = 1)
    (hc : ∀ i < n, ∀ j < n, cell (fun x y => edge 0 1 (u x) (u y)) (pt i j) = 0) : False := by
  let H (i j : ℕ) := edge 0 1 (u (pt i j)) (u (pt (i+1) j))
  let V (i j : ℕ) := edge 0 1 (u (pt i j)) (u (pt i (j+1)))
  let row (j : ℕ) := ∑ i ∈ range n, H i j
  have step (j : ℕ) (hj : j < n) : row j = row (j+1) := by
    apply add_pair
    unfold row
    rw [← sum_add_distrib]
    calc
      _ = ∑ i ∈ range n, (V i j + V (i+1) j) := by
        refine sum_congr rfl fun i hi => add_pair ?_
        simpa only [cell, pt_ex, pt_ey, H, V, ← add_assoc] using hc i (mem_range.mp hi) j hj
      _ = V 0 j + V n j := cancel_path n (fun i => V i j)
      _ = 0 := by
        simp [V, edge, hl j hj.le, hl (j+1) hj, hr j hj.le, hr (j+1) hj]
  have eq (j : ℕ) (hj : j ≤ n) : row 0 = row j := by
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (Nat.le_of_succ_le hj)).trans (step j hj)
  have top : row n = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    unfold H
    rw [ht i hi'.le, ht (i+1) hi']
    decide
  let g (i : ℕ) : K := if u (pt i 0) = 0 then 1 else 0
  have bot : row 0 = 1 := by
    calc
      _ = ∑ i ∈ range n, (g i + g (i+1)) := by
        refine sum_congr rfl fun i h => ?_
        have hi' := mem_range.mp h
        unfold H g
        rcases hb i hi'.le with hi | hi <;> rcases hb (i+1) hi' with hj | hj <;>
          rw [hi, hj] <;> decide
      _ = g 0 + g n := cancel_path n g
      _ = 1 := by simp [g, (hb 0 (Nat.zero_le n)).resolve_right (hl 0 (Nat.zero_le n)), hr 0 (Nat.zero_le n)]
  exact one_ne_zero (bot.symm.trans ((eq n le_rfl).trans top))

/-- Test for a nearby same-color witness on a specified side. -/
private def touch (f : ℂ → C) (r : ℝ) (side : Grid → Prop) (p : Grid) : Prop :=
  ∃ q, side q ∧ f (pos q) = f (pos p) ∧ dist (pos p) (pos q) < r

private theorem norm_via (p q : ℂ) : ‖q‖ ≤ dist p q + ‖p‖ := by
  simpa only [dist_zero_right, dist_comm q p] using dist_triangle q p 0

private theorem touch_step {f : ℂ → C} {r : ℝ} (hr : 100 < r) (hf : Avoids f r)
    (side : Grid → Prop) {p z : Grid} (hz : ‖pos z‖ ≤ 5*r)
    (h : f (pos p) = f (pos z)) (hd : dist (pos p) (pos z) ≤ 4) :
    touch f r side p → touch f r side z := by
  rintro ⟨q, hq, he, hnear⟩
  refine ⟨q, hq, he.trans h, ?_⟩
  by_contra! hfar
  rw [dist_comm] at hd
  have hdist := dist_triangle (pos z) (pos p) (pos q)
  refine hf (pos z) (pos q) (by linarith) ?_ ?_ (he.trans h).symm
  · linarith [norm_via (pos z) (pos q)]
  · rw [abs_lt]
    constructor <;> linarith

open scoped Classical in
private def paint (f : ℂ → C) (r : ℝ) (n : ℕ) (p : Grid) : C :=
  if touch f r (fun q => q.2 = n) p then 2
  else if touch f r (fun q => q.1 = 0) p then 0 else 1

private theorem paint_tri {f : ℂ → C} {r : ℝ} (hr : 100 < r) (hf : Avoids f r)
    (n : ℕ) (x : Face) (hbase : ‖pos x.1‖ ≤ 4*r)
    (hx : (lab (paint f r n) x).card = 3) : (tri f x).card = 3 := by
  have hv : (verts x).card ≤ 3 := by
    unfold verts
    exact (card_insert_le _ _).trans <| Nat.succ_le_succ <| card_le_two
  have he : (lab (paint f r n) x).card = (verts x).card :=
    le_antisymm card_image_le (by rw [hx]; exact hv)
  have hinj : Set.InjOn (paint f r n) (verts x) := card_image_iff.mp he
  rw [tri, lab, card_image_of_injOn]
  · exact he.symm.trans hx
  intro p hp z hz h
  apply hinj hp hz
  have hd : dist (pos p) (pos z) ≤ 4 := by
    have h' := dist_triangle (pos p) (pos x.1) (pos z)
    rw [dist_comm (pos x.1)] at h'
    linarith [pos_face x hp, pos_face x hz]
  have bound {v : Grid} (hv : v ∈ verts x) : ‖pos v‖ ≤ 5*r := by
    have hdv := pos_face x hv
    rw [dist_comm] at hdv
    linarith [norm_via (pos x.1) (pos v)]
  have same (side : Grid → Prop) : touch f r side p ↔ touch f r side z :=
    ⟨touch_step hr hf side (bound hz) h hd,
     touch_step hr hf side (bound hp) h.symm (by rwa [dist_comm])⟩
  classical
  unfold paint
  exact if_congr (same _) rfl (if_congr (same _) rfl rfl)

theorem exists_face {r : ℝ} (hr : 100 < r) {f : ℂ → C} (hf : Avoids f r)
    (ci : ∀ (u : Grid → C) (a b : C), a ≠ b → ∀ (p : Grid),
      cell (fun x y => edge a b (u x) (u y)) p = ∑ i : Bool,
        if (lab u (p,i)).card = 3 ∧ a ∈ lab u (p,i) ∧ b ∈ lab u (p,i)
        then (1 : K) else 0) : ∃ x : Face, (tri f x).card = 3 ∧ ‖pos x.1‖ ≤ 4*r := by
  classical
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, r < n ∧ (n : ℝ) < r + 2 := by
    refine ⟨⌊r⌋₊ + 1, ?_, ?_⟩
    · simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one r
    · rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (show 0 ≤ r by linarith)]
  have self (side : Grid → Prop) (p : Grid) (hp : side p) : touch f r side p :=
    ⟨p, hp, rfl, by rw [dist_self]; linarith⟩
  by_contra bad
  apply square_parity n (paint f r n)
  · intro j _
    have h := self (fun q => q.1 = 0) (pt 0 j) (by simp [pt])
    rw [paint, if_pos h]
    split <;> decide
  · intro j _
    have h : ¬touch f r (fun q => q.1 = 0) (pt n j) := by
      rintro ⟨q, hq, _, hd⟩
      rw [dist_eq_norm] at hd
      have h := (Complex.abs_re_le_norm _).trans_lt hd
      simp [pos, pt, hq] at h
      linarith
    rw [paint, if_neg h]
    split <;> decide
  · intro i _
    rw [paint, if_pos (self _ _ (by simp [pt]))]
  · intro i _
    have h : ¬touch f r (fun q => q.2 = n) (pt i 0) := by
      rintro ⟨q, hq, _, hd⟩
      rw [dist_eq_norm] at hd
      have h := (Complex.abs_im_le_norm _).trans_lt hd
      simp [pos, pt, hq] at h
      linarith
    rw [paint, if_neg h]
    split <;> simp
  · intro i hi j hj
    have hbase : ‖pos (pt i j)‖ ≤ 4*r := by
      unfold pos pt
      refine (norm_add_le ..).trans ?_
      simp
      linarith [(Nat.cast_lt.mpr hi : (i : ℝ) < n), (Nat.cast_lt.mpr hj : (j : ℝ) < n)]
    rw [ci _ _ _ (by decide)]
    refine sum_eq_zero fun b _ => if_neg fun h => ?_
    exact bad ⟨(pt i j,b), paint_tri hr hf n (pt i j,b) hbase h.1, hbase⟩

end
end Near508
