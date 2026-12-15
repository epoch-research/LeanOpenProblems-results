import Submission.Near.Base

namespace Near508
noncomputable section

open Complex Finset

/-! A discrete disk, made of an upper half and a half-turned copy.  We test the
lower left corner in the upper half, so its axis has one extra edge at the rim. -/

private def upper (p : Grid) (k : ℕ) : Finset Grid :=
  (((Icc (p.1 - k) (p.1 + k)) ×ˢ (Icc (p.2 - k) (p.2 + k))) : Finset Grid).filter
    fun q => p.2 ≤ q.2 ∧ dist (pos q) (pos p) ≤ k

private theorem mem_upper (p q : Grid) (k : ℕ) :
    q ∈ upper p k ↔ p.2 ≤ q.2 ∧ dist (pos q) (pos p) ≤ k := by
  rw [upper, mem_filter, and_iff_right_iff_imp]
  rintro ⟨_, h⟩
  rw [dist_eq_norm] at h
  have hx := (abs_re_le_norm _).trans h
  have hy := (abs_im_le_norm _).trans h
  simp [pos, abs_le] at hx hy
  rw [mem_product, mem_Icc, mem_Icc]
  constructor
  · exact_mod_cast (show (p.1 : ℝ) - k ≤ q.1 ∧ (q.1 : ℝ) ≤ p.1 + k by constructor <;> linarith)
  · exact_mod_cast (show (p.2 : ℝ) - k ≤ q.2 ∧ (q.2 : ℝ) ≤ p.2 + k by constructor <;> linarith)

private def turn (p q : Grid) : Grid := p + p - q - ex - ey

private theorem turn_turn (p q : Grid) : turn p (turn p q) = q := by
  unfold turn; abel

private theorem turn_lower (p q : Grid) : (turn p q).2 < p.2 ↔ p.2 ≤ q.2 := by
  simp [turn, ex, ey]

private theorem turn_dist (p q : Grid) :
    dist (pos (turn p q)) (pos p) ≤ dist (pos q) (pos p) + 2 := by
  simp only [dist_eq_norm, turn, pos_sub, pos_add, pos_ex, pos_ey]
  rw [show pos p + pos p - pos q - 1 - I - pos p = (pos p - pos q) - 1 - I by abel]
  have h := norm_sub_le (pos p - pos q - 1) I
  have h' := norm_sub_le (pos p - pos q) 1
  rw [norm_sub_rev (pos q)]
  simp only [norm_I, norm_one] at h h'
  linarith

private def squares (p : Grid) (k : ℕ) : Finset Grid :=
  upper p k ∪ (upper p k).image (turn p)

private theorem squares_bounds (p : Grid) (k : ℕ) {r : ℝ} (hk : (k : ℝ) ≤ r)
    (hr : r < (k : ℝ) + 1) :
    (∀ q : Grid, dist (pos q) (pos p) < r - 3 → q ∈ squares p k) ∧
    (∀ q ∈ squares p k, dist (pos q) (pos p) < r + 3) := by
  constructor
  · intro q h
    rw [squares, mem_union]
    rcases le_or_gt p.2 q.2 with hl | hl
    · exact .inl ((mem_upper _ _ _).2 ⟨hl, by linarith⟩)
    · refine .inr (mem_image.mpr ⟨turn p q, (mem_upper _ _ _).2 ⟨?_, ?_⟩, turn_turn _ _⟩)
      · rwa [← turn_lower, turn_turn]
      · linarith [turn_dist p q]
  · intro q h
    rcases mem_union.mp h with hq | hq
    · linarith [((mem_upper _ _ _).1 hq).2]
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
      linarith [((mem_upper _ _ _).1 ht).2, turn_dist p t]

private theorem squares_sum (p : Grid) (k : ℕ) (F : Grid → K) :
    ∑ q ∈ squares p k, F q = ∑ q ∈ upper p k, (F q + F (turn p q)) := by
  have hd : Disjoint (upper p k) ((upper p k).image (turn p)) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hq'
    exact not_lt.mpr ((mem_upper _ _ _).1 hq).1
      ((turn_lower _ _).2 ((mem_upper _ _ _).1 ht).1)
  rw [squares, sum_union hd, sum_image, sum_add_distrib]
  exact (Function.Involutive.injective (turn_turn p)).injOn

private theorem step_length (u s : Grid) (hs : s = ex ∨ s = ey) :
    dist (pos u) (pos (u + s)) = 1 := by
  rw [pos_add, dist_self_add_right]
  rcases hs with rfl | rfl <;> simp

/-! In the sum of the opposite sides of all squares, each nonzero term
matches the term translated by one step, except at the horizontal axis. -/

private theorem shift_sum (p : Grid) (k : ℕ) (s : Grid) (hs : s = ex ∨ s = ey)
    (F : Grid → K) (hF : ∀ q, |dist (pos q) (pos p) - k| ≤ 1 → F q = 0) :
    ∑ q ∈ upper p k, F (q + s) =
      ∑ q ∈ upper p k with p.2 + s.2 ≤ q.2, F q := by
  refine sum_bij_ne_zero (fun q _ _ => q + s) ?_ ?_ ?_ (by intros; rfl)
  · intro q hq hz
    obtain ⟨hy, hd⟩ := (mem_upper _ _ _).1 hq
    have hs' : 0 ≤ s.2 := by rcases hs with rfl | rfl <;> decide
    rw [mem_filter, mem_upper, Prod.snd_add]
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    by_contra! h
    apply hz; apply hF
    rw [abs_le]
    have ht := dist_triangle_left (pos (q+s)) (pos p) (pos q)
    constructor <;> linarith [step_length q s hs]
  · intro q _ _ v _ _ h
    exact add_right_cancel h
  · intro q hq hz
    rw [mem_filter, mem_upper] at hq
    refine ⟨q - s, (mem_upper _ _ _).2 ⟨?_, ?_⟩, by simpa using hz, sub_add_cancel q s⟩
    · rw [Prod.snd_sub]; omega
    · by_contra! h
      apply hz; apply hF
      rw [abs_le]
      have hl := step_length (q - s) s hs
      rw [sub_add_cancel] at hl
      have ht := dist_triangle (pos (q-s)) (pos q) (pos p)
      constructor <;> linarith [hq.1.2]

private theorem front (p : Grid) (k : ℕ) (w : Grid → Grid → K)
    (hw : ∀ q s, s = ex ∨ s = ey → |dist (pos q) (pos p) - k| ≤ 1 → w q (q+s) = 0) :
    ∑ q ∈ upper p k, cell w q = ∑ q ∈ upper p k with q.2 = p.2, w q (q+ex) := by
  let H := fun q => w q (q + ex)
  let J := fun q => w q (q + ey)
  have hv : ∑ q ∈ upper p k, J (q + ex) = ∑ q ∈ upper p k, J q := by
    rw [shift_sum p k ex (.inl rfl) J (fun q => hw q ey (.inr rfl))]
    rw [filter_true_of_mem]
    intro q hq
    simpa [ex] using ((mem_upper _ _ _).1 hq).1
  have hh : ∑ q ∈ upper p k, H (q + ey) =
      ∑ q ∈ upper p k with ¬ q.2 = p.2, H q := by
    rw [shift_sum p k ey (.inr rfl) H (fun q => hw q ex (.inl rfl))]
    congr 1
    apply filter_congr
    intro q hq
    have := ((mem_upper _ _ _).1 hq).1
    simp only [ey]; omega
  change ∑ q ∈ upper p k, (H q + H (q + ey) + J q + J (q + ex)) = _
  simp only [sum_add_distrib, hv, hh]
  rw [add_assoc, twice, add_zero,
    ← sum_filter_add_sum_filter_not (upper p k) (fun q => q.2 = p.2) H,
    add_assoc, twice, add_zero]

private def axis (p : Grid) (i : ℤ) : Grid := (p.1 + i, p.2)

private theorem axis_dist (p : Grid) (i : ℤ) :
    dist (pos (axis p i)) (pos p) = |(i : ℝ)| := by
  rw [dist_eq_norm, show pos (axis p i) - pos p = (i : ℂ) by simp [pos, axis]]
  exact norm_intCast _

private theorem axis_mem (p : Grid) (i : ℤ) (k : ℕ) :
    axis p i ∈ upper p k ↔ -(k : ℤ) ≤ i ∧ i ≤ k := by
  rw [mem_upper, axis_dist, abs_le, and_iff_right (show p.2 ≤ (axis p i).2 from le_refl _)]
  norm_cast

private theorem axis_sum (p : Grid) (k : ℕ) (H : Grid → K) (hend : H (axis p k) = 0) :
    ∑ q ∈ upper p k with q.2 = p.2, H q =
    ∑ i ∈ range k, (H (axis p i) + H (axis p (-i - 1))) := by
  let T := (upper p k).filter (fun q => q.2 = p.2)
  have hpos : ∑ i ∈ range (k+1), H (axis p i) = ∑ q ∈ T with p.1 ≤ q.1, H q := by
    refine sum_bij (fun i _ => axis p i) ?_ ?_ ?_ (by intros; rfl)
    · intro i hi
      simp only [T, mem_filter, axis_mem]
      rw [mem_range] at hi
      simp [axis]; omega
    · intro i _ j _ hij
      simpa [axis] using hij
    · intro q hq
      simp only [T, mem_filter] at hq
      have he : axis p (q.1 - p.1) = q := by ext <;> simp [axis, hq.1.2]
      have := (axis_mem p (q.1 - p.1) k).1 (by rw [he]; exact hq.1.1)
      refine ⟨(q.1-p.1).toNat, mem_range.mpr (by omega), ?_⟩
      rwa [Int.toNat_of_nonneg (by omega)]
  have hneg : ∑ i ∈ range k, H (axis p (-i-1)) = ∑ q ∈ T with ¬p.1 ≤ q.1, H q := by
    refine sum_bij (fun i _ => axis p (-i-1)) ?_ ?_ ?_ (by intros; rfl)
    · intro i hi
      simp only [T, mem_filter, axis_mem]
      rw [mem_range] at hi
      simp [axis]; omega
    · intro i _ j _ hij
      simp [axis] at hij; omega
    · intro q hq
      simp only [T, mem_filter] at hq
      have he : axis p (q.1 - p.1) = q := by ext <;> simp [axis, hq.1.2]
      have := (axis_mem p (q.1 - p.1) k).1 (by rw [he]; exact hq.1.1)
      refine ⟨(p.1-q.1-1).toNat, mem_range.mpr (by omega), ?_⟩
      rwa [show -((p.1-q.1-1).toNat : ℤ) - 1 = q.1-p.1 by omega]
  rw [sum_range_succ, hend, add_zero] at hpos
  rw [sum_add_distrib, hpos, hneg, sum_filter_add_sum_filter_not]

/-! Add the half-turned edge and the potential difference in characteristic two. -/

private def corrected (p : Grid) (w : Grid → Grid → K) (g : Grid → K) (u v : Grid) : K :=
  w u v + w (p+p-u) (p+p-v) + (g u + g v)

private theorem cell_add (w h : Grid → Grid → K) (q : Grid) :
    cell (fun u v => w u v + h u v) q = cell w q + cell h q := by
  simp only [cell]; abel

private theorem cell_potential (g : Grid → K) (q : Grid) :
    cell (fun u v => g u + g v) q = 0 := by
  simp only [cell]
  rw [add_right_comm q ey ex]
  have h := twice (g q + g (q+ex) + g (q+ey) + g (q+ex+ey))
  exact Eq.trans (by abel) h

private theorem cell_corrected (p : Grid) (w : Grid → Grid → K)
    (hw : ∀ u v, w u v = w v u) (g : Grid → K) (q : Grid) :
    cell (corrected p w g) q = cell w q + cell w (turn p q) := by
  unfold corrected
  rw [cell_add (fun u v => w u v + w (p+p-u) (p+p-v)) (fun u v => g u + g v),
    cell_potential, add_zero, cell_add w (fun u v => w (p+p-u) (p+p-v))]
  congr 1
  simp only [cell]
  let t := turn p q
  rw [show p+p-q = t+ex+ey by unfold t turn; abel,
      show p+p-(q+ex) = t+ey by unfold t turn; abel,
      show p+p-(q+ey) = t+ex by unfold t turn; abel,
      show p+p-(q+ey+ex) = t by unfold t turn; abel,
      show p+p-(q+ex+ey) = t by unfold t turn; abel]
  rw [hw (t+ex+ey) (t+ey), hw (t+ex) t, hw (t+ex+ey) (t+ex), hw (t+ey) t,
      add_right_comm t ex ey]
  unfold t; abel

private theorem pair_corrected (p : Grid) (w : Grid → Grid → K)
    (hw : ∀ u v, w u v = w v u) (g : Grid → K) (q : Grid) :
    corrected p w g q (q+ex) + corrected p w g (p+p-(q+ex)) (p+p-(q+ex)+ex) =
      (g q + g (p+p-q)) + (g (q+ex) + g (p+p-(q+ex))) := by
  unfold corrected
  rw [show p+p-(q+ex)+ex = p+p-q by abel, sub_sub_cancel, sub_sub_cancel,
    hw (q+ex) q, hw (p+p-(q+ex)) (p+p-q)]
  have h := twice (w q (q+ex) + w (p+p-q) (p+p-(q+ex)))
  calc
    _ = (w q (q+ex) + w (p+p-q) (p+p-(q+ex)) +
         (w q (q+ex) + w (p+p-q) (p+p-(q+ex)))) +
        ((g q + g (p+p-q)) + (g (q+ex) + g (p+p-(q+ex)))) := by abel
    _ = _ := by rw [h, zero_add]

private theorem axis_corrected (p : Grid) (k : ℕ) (w : Grid → Grid → K)
    (hw : ∀ u v, w u v = w v u) (g : Grid → K)
    (hend : corrected p w g (axis p k) (axis p k + ex) = 0) :
    ∑ q ∈ upper p k with q.2 = p.2, corrected p w g q (q+ex) =
    g (axis p k) + g (p+p-axis p k) := by
  let G (i : ℕ) := g (axis p i) + g (p+p-axis p i)
  rw [axis_sum p k (fun q => corrected p w g q (q+ex)) hend]
  trans ∑ i ∈ range k, (G i + G (i+1))
  · apply sum_congr rfl
    intro i _
    have h1 : axis p (-i - 1) = p+p-(axis p i + ex) := by
      ext <;> simp [axis, ex]; omega
    have h2 : axis p ((↑(i+1 : ℕ)) : ℤ) = axis p i + ex := by
      ext <;> simp [axis, ex]; omega
    unfold G
    rw [h1, h2, pair_corrected p w hw]
  · change _ = G k
    clear hend
    induction k with
    | zero => simp [G, axis, twice]
    | succ k ih => rw [sum_range_succ, ih, ← add_assoc, twice, zero_add]

/-- The disk parity conclusion, assuming only the angular potential on its rim. -/
theorem disk_exists_of_potential {r : ℝ} (hr : 100 < r) {f : ℂ → C} (hf : Avoids f r)
    (hpot : ∀ (p : Grid), ‖pos p‖ ≤ 10*r → ∀ S : V, S.card = 3 →
      (∀ c ∈ S, ∃ z, f z = c ∧ dist z (pos p) ≤ 2) →
      ∀ a b : C, a ≠ b → ∃ g : Grid → K,
        (∀ u, |dist (pos u) (pos p) - r| < 4 →
          g u + g (p+p-u) = if a ∉ S ∧ b ∉ S then 1 else 0) ∧
        (∀ u v, dist (pos u) (pos v) ≤ 1 → |dist (pos u) (pos p) - r| < 4 →
          |dist (pos v) (pos p) - r| < 4 →
          eColor f a b u v + eColor f a b (p+p-u) (p+p-v) = g u + g v))
    (p : Grid) (hp' : ‖pos p‖ ≤ 10*r) (S : V) (hs : S.card = 3)
    (hp : ∀ c ∈ S, ∃ z, f z = c ∧ dist z (pos p) ≤ 2) :
    ∃ D : Finset Grid, (∀ q : Grid, dist (pos q) (pos p) < r-3 → q ∈ D) ∧
      (∀ q ∈ D, dist (pos q) (pos p) < r+3) ∧
      (∀ a b : C, a ≠ b → (∑ q ∈ D, cell (eColor f a b) q) =
        if a ∉ S ∧ b ∉ S then 1 else 0) := by
  have _ := hf -- Avoidance is used to establish the potential, not in the disk sum.
  let k := ⌊r⌋₊
  have hk : (k : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hk' : r < (k : ℝ) + 1 := Nat.lt_floor_add_one r
  obtain ⟨hin, hout⟩ := squares_bounds p k hk hk'
  refine ⟨squares p k, hin, hout, ?_⟩
  intro a b hab
  obtain ⟨g, hodd, hedges⟩ := hpot p hp' S hs hp a b hab
  let w := eColor f a b
  have hw : ∀ u v, w u v = w v u := by
    intro u v
    unfold w eColor edge
    congr 1; apply propext; tauto
  have hrim : ∀ q s, s = ex ∨ s = ey → |dist (pos q) (pos p) - k| ≤ 1 →
      corrected p w g q (q+s) = 0 := by
    intro q s hstep hq
    rw [abs_le] at hq
    have hl := step_length q s hstep
    have hu : |dist (pos q) (pos p) - r| < 4 := by rw [abs_lt]; constructor <;> linarith
    have hv : |dist (pos (q+s)) (pos p) - r| < 4 := by
      have h1 := dist_triangle (pos q) (pos (q+s)) (pos p)
      have h2 := dist_triangle_left (pos (q+s)) (pos p) (pos q)
      rw [abs_lt]; constructor <;> linarith
    rw [corrected, show w q (q+s) + w (p+p-q) (p+p-(q+s)) = _ from hedges _ _ hl.le hu hv,
      twice]
  have haxis : dist (pos (axis p k)) (pos p) = k := by simp [axis_dist]
  have hend := hrim (axis p k) ex (.inl rfl) (by simp [haxis])
  change ∑ q ∈ squares p k, cell w q = _
  rw [squares_sum]
  simp only [← cell_corrected p w hw g]
  rw [front p k _ hrim, axis_corrected p k w hw g hend]
  apply hodd
  rw [haxis, abs_lt]; constructor <;> linarith

end
end Near508
