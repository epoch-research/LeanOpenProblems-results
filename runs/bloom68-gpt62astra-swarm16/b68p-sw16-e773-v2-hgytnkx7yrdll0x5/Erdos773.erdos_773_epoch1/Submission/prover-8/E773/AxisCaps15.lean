import Submission.E773.Base

/-! One-tested-root estimates on a single square-trade axis. The bounds are uniform
in the two distinct palette primes, including at the zero derivative shift. -/

noncomputable section
namespace E773.Cap
open Finset Complex

/-- Unstarred four-wave sum (definitionally `E773.Fiber15.rawAxis`). -/
def rawAxis (Y m n : ℕ) (f g h k : Wave) : ℂ :=
  (∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y,
    f (L1 m n x y) * g (L2 m n x y) * h (L3 m n x y) * k (L4 m n x y)) /
      (longU Y : ℂ)^2

def delta (t : ℤ) (w : Wave) : Wave := fun z => w (z+t) * star (w z)

/-- Ternary difference on the full parameter square (definitionally `E773.Fiber15.S`). -/
def triAxis (Y m n : ℕ) (d : ℤ) (f h k : Wave) : ℂ :=
  (∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y,
    delta (2*(m:ℤ)*n*d) f (L1 m n x y) *
    delta (((m:ℤ)^2+(n:ℤ)^2)*d) h (L3 m n x y) *
    delta (((n:ℤ)^2-(m:ℤ)^2)*d) k (L4 m n x y)) / (longU Y : ℂ)^2

private abbrev points (Y : ℕ) := paramBox Y ×ˢ paramBox Y
private abbrev key (m n : ℕ) (p : ℤ × ℤ) := L1 m n p.1 p.2

/-- All preimages of a signed first-root value in the parameter square. -/
def L1Fiber (Y m n : ℕ) (z : ℤ) := (points Y).filter fun p => key m n p = z

private lemma dyad {Y p : ℕ} (hp : p ∈ palette Y) : p.Prime ∧ p ≤ Y ∧ Y ≤ 2*p :=
  ⟨(mem_filter.mp hp).2.1, (mem_Icc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.2⟩

private lemma scaleUH (Y : ℕ) : longU Y = Y * gapH Y := by
  unfold longU gapH; ring

private lemma scaleNH (Y : ℕ) : rootN Y * gapH Y = longU Y ^ 2 := by
  unfold rootN longU gapH; ring

/-- A fiber is indexed injectively by `⌊(x+2U)/n⌋` in `[0,8H]`.
Only coprimality, positivity of `n`, and the dyadic lower bound on `n` enter. -/
theorem card_L1Fiber_le_of_coprime {Y m n : ℕ} (hc : m.Coprime n) (hn : 0 < n)
    (hYn : Y ≤ 2*n) (z : ℤ) : (L1Fiber Y m n z).card ≤ 8*gapH Y + 1 := by
  let idx := fun p : ℤ × ℤ => (p.1 + 2*(longU Y : ℤ)) / (n:ℤ)
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  have hmemb : Set.MapsTo idx (L1Fiber Y m n z : Set _) (Icc (0:ℤ) (8*gapH Y) : Finset ℤ) := by
    intro p hp
    have hx := mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1
    change -((2*longU Y : ℕ) : ℤ) ≤ p.1 ∧ p.1 ≤ ((2*longU Y : ℕ) : ℤ) at hx
    push_cast at hx
    apply mem_Icc.mpr
    refine ⟨Int.ediv_nonneg (by omega) hn'.le, Int.ediv_le_of_le_mul hn' ?_⟩
    have hdy : (Y:ℤ) ≤ 2*(n:ℤ) := by exact_mod_cast hYn
    rw [scaleUH, Nat.cast_mul] at hx ⊢
    nlinarith only [hx.2, mul_le_mul_of_nonneg_right hdy (Int.natCast_nonneg (gapH Y))]
  have hi : Set.InjOn idx (L1Fiber Y m n z : Set _) := by
    intro p hp q hq heq
    have e := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    change (m:ℤ)*p.1 + (n:ℤ)*p.2 = (m:ℤ)*q.1 + (n:ℤ)*q.2 at e
    have dv : (n:ℤ) ∣ (m:ℤ)*(p.1-q.1) := ⟨q.2-p.2, by linear_combination e⟩
    obtain ⟨d, hd⟩ := hc.symm.isCoprime.dvd_of_dvd_mul_left dv
    have ex : p.1 + 2*(longU Y : ℤ) = (q.1 + 2*(longU Y : ℤ)) + (n:ℤ)*d := by omega
    change (p.1 + 2*(longU Y : ℤ)) / (n:ℤ) = (q.1 + 2*(longU Y : ℤ)) / (n:ℤ) at heq
    rw [ex, Int.add_mul_ediv_left _ _ hn'.ne'] at heq
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hd
    have ex0 : p.1 = q.1 := by omega
    rw [ex0] at e
    exact Prod.ext ex0 (mul_left_cancel₀ hn'.ne' (add_left_cancel e))
  have h := card_le_card_of_injOn idx hmemb hi
  rw [Int.card_Icc] at h
  omega

theorem card_L1Fiber_le {Y m n : ℕ} (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hne : m ≠ n)
    (z : ℤ) : (L1Fiber Y m n z).card ≤ 9*gapH Y := by
  have hc := (Nat.coprime_primes (dyad hm).1 (dyad hn).1).mpr hne
  have hY := lt_of_lt_of_le (dyad hn).1.pos (dyad hn).2.1
  have hH : 0 < gapH Y := by unfold gapH; positivity
  have h := card_L1Fiber_le_of_coprime hc (dyad hn).1.pos (dyad hn).2.2 z
  omega

private lemma pullback_eq {α : Type*} (P : Finset α) (A : α → ℤ) (T : Finset ℤ)
    (w : ℤ → ℝ) (hs : ∀ z ∉ T, w z = 0) :
    ∑ p ∈ P, w (A p) = ∑ z ∈ T, ((P.filter (fun p => A p = z)).card : ℝ) * w z := by
  calc _ = ∑ p ∈ P with A p ∈ T, w (A p) :=
             (sum_filter_of_ne fun p _ h => by_contra fun h' => h (hs (A p) h')).symm
       _ = ∑ z ∈ T, ∑ p ∈ P with A p = z, w (A p) := (sum_fiberwise_eq_sum_filter ..).symm
       _ = _ := by
             apply sum_congr rfl; intro z _
             calc _ = ∑ _p ∈ P with A _p = z, w z :=
                        sum_congr rfl fun p hp => congrArg w (mem_filter.mp hp).2
                  _ = _ := by simp

/-- Uniform pushforward bound for any nonnegative weight supported on the signed root box. -/
theorem sum_L1_le {Y m n : ℕ} (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hne : m ≠ n)
    (w : ℤ → ℝ) (hw : ∀ z, 0 ≤ w z) (hs : ∀ z ∉ rootBox Y, w z = 0) :
    (∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y, w (L1 m n x y)) ≤
      (9 * (gapH Y : ℝ)) * ∑ z ∈ rootBox Y, w z := by
  calc _ = ∑ p ∈ points Y, w (key m n p) := (sum_product ..).symm
       _ = _ := pullback_eq _ _ _ _ hs
       _ ≤ _ := by
          rw [mul_sum]; apply sum_le_sum; intro z _
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_L1Fiber_le hm hn hne z) (hw z)

private lemma rootBox_card (Y : ℕ) : (rootBox Y).card = 2*rootN Y := by
  have hz : (0:ℤ) ∈ intBox (rootN Y) := by simp [intBox]
  rw [rootBox, card_erase_of_mem hz, intBox, Int.card_Icc]; omega

private lemma sq_budget {Y : ℕ} {f : Wave} (hf₂ : massSq Y f ≤ 1) :
    (∑ z ∈ rootBox Y, ‖f z‖^2) ≤ (rootN Y : ℝ) := by
  by_cases hY : 0 < Y
  · have hN : (0:ℝ) < rootN Y := by unfold rootN; positivity
    simpa only [one_mul] using (div_le_iff₀ hN).mp hf₂
  · have h0 : Y = 0 := by omega
    simp [h0, rootBox, intBox, rootN]

theorem sum_norm_le {Y : ℕ} {f : Wave} (hf₂ : massSq Y f ≤ 1) :
    (∑ z ∈ rootBox Y, ‖f z‖) ≤ Real.sqrt 2 * (rootN Y : ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  calc _ ≤ (2*(rootN Y : ℝ)) * ∑ z ∈ rootBox Y, ‖f z‖^2 := by
             simpa [rootBox_card] using sum_mul_sq_le_sq_mul_sq (rootBox Y) (fun _ => (1:ℝ)) (fun z => ‖f z‖)
       _ ≤ (2*(rootN Y : ℝ)) * (rootN Y : ℝ) :=
             mul_le_mul_of_nonneg_left (sq_budget hf₂) (by positivity)
       _ = _ := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring

/-- Summing a nonnegative, finitely supported weight over a translate of any
finite set costs at most its total mass, even if the translate leaves its support. -/
private lemma translate_sum_le (S T : Finset ℤ) (t : ℤ) (b : ℤ → ℝ) (hb : ∀ z, 0 ≤ b z)
    (hs : ∀ z ∉ T, b z = 0) : (∑ z ∈ S, b (z+t)) ≤ ∑ z ∈ T, b z := by
  let A := S.image (fun z => z+t)
  calc _ = ∑ z ∈ A, b z := (sum_image (fun _ _ _ _ he => add_right_cancel he)).symm
       _ = ∑ z ∈ A with z ∈ T, b z :=
             (sum_filter_of_ne fun z _ h => by_contra fun h' => h (hs z h')).symm
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.mp hz).2) (fun z _ _ => hb z)

/-- Unnormalized L¹ derivative budget for *any* integer shift. -/
theorem sum_norm_delta_le {Y : ℕ} {f : Wave} (hf : Supported Y f) (hf₂ : massSq Y f ≤ 1) (t : ℤ) :
    (∑ z ∈ rootBox Y, ‖delta t f z‖) ≤ (rootN Y : ℝ) := by
  have ht := translate_sum_le (rootBox Y) (rootBox Y) t (fun z => ‖f z‖^2)
    (fun _ => sq_nonneg _) (fun z hz => by simp [hf z hz])
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  simp only [delta, norm_mul, norm_star]
  calc _ ≤ (∑ z ∈ rootBox Y, ‖f (z+t)‖^2) * ∑ z ∈ rootBox Y, ‖f z‖^2 := sum_mul_sq_le_sq_mul_sq ..
       _ ≤ (rootN Y : ℝ) * rootN Y := mul_le_mul (ht.trans (sq_budget hf₂)) (sq_budget hf₂)
             (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
       _ = _ := (sq _).symm

private lemma norm_box_sum_le (Y : ℕ) (F : ℤ → ℤ → ℂ) :
    ‖∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y, F x y‖ ≤ ∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y, ‖F x y‖ :=
  (norm_sum_le ..).trans (sum_le_sum fun _ _ => norm_sum_le ..)

private lemma cap_of_majorant {Y m n : ℕ} (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hne : m ≠ n)
    (F : ℤ → ℤ → ℂ) (w : ℤ → ℝ) (hw : ∀ z, 0 ≤ w z) (hs : ∀ z ∉ rootBox Y, w z = 0)
    (hdom : ∀ x y, ‖F x y‖ ≤ w (L1 m n x y)) (B : ℝ) (hB : (∑ z ∈ rootBox Y, w z) ≤ B * rootN Y) :
    ‖(∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y, F x y) / (longU Y : ℂ)^2‖ ≤ 9*B := by
  have hY := lt_of_lt_of_le (dyad hn).1.pos (dyad hn).2.1
  have hU : (0:ℝ) < longU Y := by unfold longU; positivity
  have hscale : (rootN Y : ℝ)*(gapH Y : ℝ) = (longU Y : ℝ)^2 := by exact_mod_cast scaleNH Y
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (sq_pos_of_pos hU)]
  calc _ ≤ _ := norm_box_sum_le Y F
       _ ≤ ∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y, w (L1 m n x y) :=
             sum_le_sum fun x _ => sum_le_sum fun y _ => hdom x y
       _ ≤ _ := sum_L1_le hm hn hne w hw hs
       _ ≤ (9*(gapH Y : ℝ)) * (B * rootN Y) := mul_le_mul_of_nonneg_left hB (by positivity)
       _ = _ := by rw [← hscale]; ring

private lemma norm_term_le (f g h k : Wave) (hg : UnitBound g) (hh : UnitBound h) (hk : UnitBound k)
    (a b c d : ℤ) : ‖f a * g b * h c * k d‖ ≤ ‖f a‖ := by
  simp only [norm_mul]
  calc _ ≤ ‖f a‖ * 1 * 1 * 1 := by gcongr <;> first | exact hg _ | exact hh _ | exact hk _
       _ = _ := by ring

/-- Absolute raw-axis cap; the three bounded waves need no support hypothesis. -/
theorem norm_rawAxis_le {Y m n : ℕ} {f g h k : Wave} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hne : m ≠ n) (hf : Supported Y f) (hf₂ : massSq Y f ≤ 1)
    (hg : UnitBound g) (hh : UnitBound h) (hk : UnitBound k) :
    ‖rawAxis Y m n f g h k‖ ≤ 9 * Real.sqrt 2 :=
  cap_of_majorant hm hn hne _ (fun z => ‖f z‖) (fun _ => norm_nonneg _)
    (fun z hz => by simp [hf z hz]) (fun _ _ => norm_term_le f g h k hg hh hk ..) _ (sum_norm_le hf₂)

/-- The same absolute cap for the starred axis. -/
theorem norm_axis_le {Y m n : ℕ} {f g h k : Wave} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hne : m ≠ n) (hf : Supported Y f) (hf₂ : massSq Y f ≤ 1)
    (hg : UnitBound g) (hh : UnitBound h) (hk : UnitBound k) :
    ‖axis Y m n f g h k‖ ≤ 9 * Real.sqrt 2 := by
  apply cap_of_majorant hm hn hne _ (fun z => ‖f z‖) (fun _ => norm_nonneg _)
    (fun z hz => by simp [hf z hz]) _ _ (sum_norm_le hf₂)
  intro x y
  unfold starTerm
  split
  · exact norm_term_le f g h k hg hh hk ..
  · simp

private lemma delta_unit {w : Wave} (h : UnitBound w) (t : ℤ) : UnitBound (delta t w) := by
  intro z
  simpa [delta, norm_mul] using mul_le_mul (h (z+t)) (h z) (norm_nonneg _) zero_le_one

/-- Uniform ternary cap for three independent integer shifts, including zero. -/
theorem norm_tri_shifts_le {Y m n : ℕ} {f h k : Wave}
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hne : m ≠ n)
    (hf : Supported Y f) (hf₂ : massSq Y f ≤ 1) (hh : UnitBound h) (hk : UnitBound k)
    (s t u : ℤ) :
    ‖(∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y,
      delta s f (L1 m n x y) * delta t h (L3 m n x y) * delta u k (L4 m n x y)) /
        (longU Y : ℂ)^2‖ ≤ 9 := by
  have hB := sum_norm_delta_le hf hf₂ s
  have hcap := cap_of_majorant hm hn hne (fun x y =>
      delta s f (L1 m n x y) * delta t h (L3 m n x y) * delta u k (L4 m n x y))
    (fun z => ‖delta s f z‖) (fun _ => norm_nonneg _) (fun z hz => by simp [delta, hf z hz])
    (by
      intro x y; simp only [norm_mul]
      calc _ ≤ ‖delta s f (L1 m n x y)‖ * 1 * 1 := by
                 gcongr <;> first | exact delta_unit hh t _ | exact delta_unit hk u _
           _ = _ := by ring) 1 (by simpa only [one_mul] using hB)
  simpa only [mul_one] using hcap

/-- In particular the `S_d` coming from the omitted `L2` fiber has a uniform cap,
without a pointwise bound on the tested leg and with no restriction on `d`. -/
theorem norm_triAxis_le {Y m n : ℕ} {f h k : Wave} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hne : m ≠ n) (hf : Supported Y f) (hf₂ : massSq Y f ≤ 1) (hh : UnitBound h) (hk : UnitBound k)
    (d : ℤ) : ‖triAxis Y m n d f h k‖ ≤ 9 :=
  norm_tri_shifts_le hm hn hne hf hf₂ hh hk _ _ _

/- Restoring the deleted rows

A nonzero `L1` fiber meets any proper homogeneous line in at most one point.
Thus summing `‖f(L1)‖` on each exceptional line costs only the L¹ mass of `f`.
This avoids even the coarse loss from bounding the tested wave in L∞. -/

private def dot (v p : ℤ × ℤ) : ℤ := v.1*p.1 + v.2*p.2

private lemma dot_sub (v w p : ℤ × ℤ) : dot (v-w) p = dot v p - dot w p := by
  change (v.1-w.1)*p.1 + (v.2-w.2)*p.2 = (v.1*p.1+v.2*p.2) - (w.1*p.1+w.2*p.2)
  ring

private lemma dot_add (v w p : ℤ × ℤ) : dot (v+w) p = dot v p + dot w p := by
  change (v.1+w.1)*p.1 + (v.2+w.2)*p.2 = (v.1*p.1+v.2*p.2) + (w.1*p.1+w.2*p.2)
  ring

/-- Four zero conditions and both signs for each of the six possible collisions. -/
private def guards (a b c d : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  [a, b, c, d, a-b, a+b, a-c, a+c, a-d, a+d, b-c, b+c, b-d, b+d, c-d, c+d].toFinset

private lemma guards_card (a b c d : ℤ × ℤ) : (guards a b c d).card ≤ 16 :=
  List.toFinset_card_le _

private lemma not_clean_guard {a b c d p : ℤ × ℤ}
    (hnc : ¬Clean (dot a p) (dot b p) (dot c p) (dot d p)) :
    ∃ v ∈ guards a b c d, dot v p = 0 := by
  by_contra hnone
  have good {v} (hv : v ∈ guards a b c d) : dot v p ≠ 0 := fun h => hnone ⟨v,hv,h⟩
  have pair {v w} (hu : v-w ∈ guards a b c d) (hv : v+w ∈ guards a b c d) :
      (dot v p).natAbs ≠ (dot w p).natAbs := by
    intro h
    rcases Int.natAbs_eq_natAbs_iff.mp h with he | he
    · exact good hu (by simp [dot_sub, he])
    · exact good hv (by simp [dot_add, he])
  apply hnc
  exact ⟨good (by simp [guards]), good (by simp [guards]), good (by simp [guards]), good (by simp [guards]),
    pair (by simp [guards]) (by simp [guards]), pair (by simp [guards]) (by simp [guards]),
    pair (by simp [guards]) (by simp [guards]), pair (by simp [guards]) (by simp [guards]),
    pair (by simp [guards]) (by simp [guards]), pair (by simp [guards]) (by simp [guards])⟩

private abbrev chartGuards (m n : ℕ) :=
  guards ((m:ℤ), (n:ℤ)) ((m:ℤ), -(n:ℤ)) ((n:ℤ), (m:ℤ)) ((n:ℤ), -(m:ℤ))

private lemma chart_guards_proper {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n) :
    (0 : ℤ × ℤ) ∉ chartGuards m n := by
  simp [chartGuards, guards, Prod.ext_iff]; omega

private lemma chart_has_guard (m n : ℕ) (p : ℤ × ℤ) (hnc : ¬Clean (L1 m n p.1 p.2)
    (L2 m n p.1 p.2) (L3 m n p.1 p.2) (L4 m n p.1 p.2)) : ∃ v ∈ chartGuards m n, dot v p = 0 := by
  apply not_clean_guard
  simpa [dot, L1, L2, L3, L4, sub_eq_add_neg] using hnc

/-- Cramer's rule, also covering the case in which the guard is parallel to `L1`:
then the intersection with a nonzero level is empty. -/
private lemma unique_on_line {m n : ℕ} {v p q : ℤ × ℤ} {z : ℤ} (hv : v ≠ 0) (hz : z ≠ 0)
    (hp : dot v p = 0) (hq : dot v q = 0) (hpz : key m n p = z) (hqz : key m n q = z) : p = q := by
  let D := (m:ℤ)*v.2 - (n:ℤ)*v.1
  have hx {r : ℤ × ℤ} (hr : dot v r = 0) (he : key m n r = z) : D*r.1 = z*v.2 := by
    unfold D; unfold dot at hr; change (m:ℤ)*r.1 + (n:ℤ)*r.2 = z at he
    linear_combination v.2*he - (n:ℤ)*hr
  have hy {r : ℤ × ℤ} (hr : dot v r = 0) (he : key m n r = z) : D*r.2 = -(z*v.1) := by
    unfold D; unfold dot at hr; change (m:ℤ)*r.1 + (n:ℤ)*r.2 = z at he
    linear_combination (m:ℤ)*hr - v.1*he
  have hD : D ≠ 0 := by
    intro he
    have e₁ := hx hp hpz
    have e₂ := hy hp hpz
    rw [he, zero_mul] at e₁ e₂
    have e₃ : z*v.1 = 0 := by omega
    exact hv (Prod.ext ((mul_eq_zero.mp e₃).resolve_left hz) ((mul_eq_zero.mp e₁.symm).resolve_left hz))
  exact Prod.ext (mul_left_cancel₀ hD ((hx hp hpz).trans (hx hq hqz).symm))
    (mul_left_cancel₀ hD ((hy hp hpz).trans (hy hq hqz).symm))

private lemma sum_on_line_le {Y : ℕ} (m n : ℕ) {f : Wave} (hf : Supported Y f) (P : Finset (ℤ × ℤ))
    {v : ℤ × ℤ} (hv : v ≠ 0) :
    (∑ p ∈ P, if dot v p = 0 then ‖f (key m n p)‖ else 0) ≤ ∑ z ∈ rootBox Y, ‖f z‖ := by
  let Q := P.filter fun p => dot v p = 0
  calc _ = ∑ p ∈ Q, ‖f (key m n p)‖ := (sum_filter ..).symm
       _ = _ := pullback_eq Q (key m n) (rootBox Y) (fun z => ‖f z‖) (fun z hz => by simp [hf z hz])
       _ ≤ _ := by
          apply sum_le_sum; intro z hz
          have hc : (Q.filter (fun p => key m n p = z)).card ≤ 1 := by
            apply card_le_one.mpr
            intro p hp q hq
            exact unique_on_line hv (ne_of_mem_erase hz) (mem_filter.mp (mem_filter.mp hp).1).2
              (mem_filter.mp (mem_filter.mp hq).1).2 (mem_filter.mp hp).2 (mem_filter.mp hq).2
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (show ((Q.filter (fun p => key m n p = z)).card : ℝ) ≤ 1 by exact_mod_cast hc) (norm_nonneg (f z))

private def errTerm (m n : ℕ) (f g h k : Wave) (p : ℤ × ℤ) : ℂ :=
  starTerm (L1 m n p.1 p.2) (L2 m n p.1 p.2) (L3 m n p.1 p.2) (L4 m n p.1 p.2) f g h k -
    f (L1 m n p.1 p.2) * g (L2 m n p.1 p.2) * h (L3 m n p.1 p.2) * k (L4 m n p.1 p.2)

private lemma norm_errTerm_le (m n : ℕ) (f g h k : Wave) (hg : UnitBound g) (hh : UnitBound h)
    (hk : UnitBound k) (p : ℤ × ℤ) :
    ‖errTerm m n f g h k p‖ ≤ ∑ v ∈ chartGuards m n, if dot v p = 0 then ‖f (key m n p)‖ else 0 := by
  have hnn (v : ℤ × ℤ) : 0 ≤ (if dot v p = 0 then ‖f (key m n p)‖ else 0) := by split <;> positivity
  by_cases hc : Clean (L1 m n p.1 p.2) (L2 m n p.1 p.2) (L3 m n p.1 p.2) (L4 m n p.1 p.2)
  · simpa only [errTerm, starTerm, if_pos hc, sub_self, norm_zero] using (sum_nonneg fun v (_ : v ∈ chartGuards m n) => hnn v)
  · obtain ⟨v,hv,he⟩ := chart_has_guard m n p hc
    have hsum := single_le_sum (s := chartGuards m n) (fun v _ => hnn v) hv
    rw [if_pos he] at hsum
    have herr : ‖errTerm m n f g h k p‖ ≤ ‖f (key m n p)‖ := by
      simpa only [errTerm, starTerm, if_neg hc, zero_sub, norm_neg] using
        norm_term_le f g h k hg hh hk (L1 m n p.1 p.2) (L2 m n p.1 p.2) (L3 m n p.1 p.2) (L4 m n p.1 p.2)
    exact herr.trans hsum

/-- Strong restoration: the total deleted weight is at most sixteen copies of
the first wave's L¹ mass. No support assumption on the bounded waves is needed. -/
theorem norm_axis_sub_rawAxis_le_l1 {Y m n : ℕ} {f g h k : Wave} (hm : 0 < m) (hn : 0 < n)
    (hne : m ≠ n) (hf : Supported Y f) (hg : UnitBound g) (hh : UnitBound h) (hk : UnitBound k) :
    ‖axis Y m n f g h k - rawAxis Y m n f g h k‖ ≤
      (16 * ∑ z ∈ rootBox Y, ‖f z‖) / (longU Y : ℝ)^2 := by
  have he : axis Y m n f g h k - rawAxis Y m n f g h k =
      (∑ p ∈ points Y, errTerm m n f g h k p) / (longU Y : ℂ)^2 := by
    simp only [axis, rawAxis, points, sum_product, errTerm, sum_sub_distrib, sub_div]
  rw [he, norm_div, norm_pow, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc _ ≤ ∑ p ∈ points Y, ‖errTerm m n f g h k p‖ := norm_sum_le ..
       _ ≤ ∑ p ∈ points Y, ∑ v ∈ chartGuards m n, if dot v p = 0 then ‖f (key m n p)‖ else 0 :=
             sum_le_sum fun p _ => norm_errTerm_le m n f g h k hg hh hk p
       _ = ∑ v ∈ chartGuards m n, ∑ p ∈ points Y, if dot v p = 0 then ‖f (key m n p)‖ else 0 := sum_comm
       _ ≤ ∑ _v ∈ chartGuards m n, ∑ z ∈ rootBox Y, ‖f z‖ := by
             apply sum_le_sum; intro v hv
             exact sum_on_line_le m n hf _ (fun he => chart_guards_proper hm hn hne (he ▸ hv))
       _ ≤ _ := by
             simp only [sum_const, nsmul_eq_mul]
             exact mul_le_mul_of_nonneg_right (by exact_mod_cast guards_card ..) (sum_nonneg fun _ _ => norm_nonneg _)

/-- Star restoration at `O(N/U²)` for distinct positive axes, uniformly in the waves. -/
theorem norm_axis_sub_rawAxis_le {Y m n : ℕ} {f g h k : Wave} (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hne : m ≠ n) (hf : Supported Y f) (hf₂ : massSq Y f ≤ 1) (hg : UnitBound g) (hh : UnitBound h)
    (hk : UnitBound k) : ‖axis Y m n f g h k - rawAxis Y m n f g h k‖ ≤
      (16 * Real.sqrt 2 * (rootN Y : ℝ)) / (longU Y : ℝ)^2 := by
  apply (norm_axis_sub_rawAxis_le_l1 (dyad hm).1.pos (dyad hn).1.pos hne hf hg hh hk).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (sum_norm_le hf₂) (by norm_num)

/-- With the exact chart scales the power saving in star restoration is `Y⁻⁹⁸`. -/
theorem norm_axis_sub_rawAxis_le_power {Y m n : ℕ} {f g h k : Wave}
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hne : m ≠ n) (hf : Supported Y f) (hf₂ : massSq Y f ≤ 1)
    (hg : UnitBound g) (hh : UnitBound h) (hk : UnitBound k) :
    ‖axis Y m n f g h k - rawAxis Y m n f g h k‖ ≤ (16 * Real.sqrt 2) / (Y : ℝ)^98 := by
  apply (norm_axis_sub_rawAxis_le hm hn hne hf hf₂ hg hh hk).trans_eq
  have hY := lt_of_lt_of_le (dyad hn).1.pos (dyad hn).2.1
  have hN : (rootN Y : ℝ) ≠ 0 := by unfold rootN; positivity
  have hscale : (rootN Y : ℝ)*(Y:ℝ)^98 = (longU Y : ℝ)^2 := by exact_mod_cast scaleNH Y
  rw [← hscale]; field_simp

/-- The normalized single-wave squared energy `E_t` of a physical gap. -/
def derivEnergy (Y : ℕ) (f : Wave) (t : ℤ) : ℝ := massSq Y (delta t f)

private lemma root_sub_mem {Y : ℕ} {u z : ℤ} (hu : u ∈ rootBox Y) (hz : z ∈ rootBox Y) :
    u-z ∈ intBox (2*rootN Y) := by
  have hu' := mem_Icc.mp (mem_of_mem_erase hu)
  have hz' := mem_Icc.mp (mem_of_mem_erase hz)
  apply mem_Icc.mpr
  push_cast
  omega

theorem derivEnergy_eq_zero_of_not_mem {Y : ℕ} {f : Wave} (hf : Supported Y f) {t : ℤ}
    (ht : t ∉ intBox (2*rootN Y)) : derivEnergy Y f t = 0 := by
  unfold derivEnergy massSq
  rw [sum_eq_zero, zero_div]
  intro z hz
  have hs : z+t ∉ rootBox Y := fun hu => ht (by simpa using root_sub_mem hu hz)
  simp [delta, hf _ hs]

private lemma translated_full_mass {Y : ℕ} {f : Wave} (hf : Supported Y f) {z : ℤ} (hz : z ∈ rootBox Y) :
    (∑ t ∈ intBox (2*rootN Y), ‖f (z+t)‖^2) = ∑ u ∈ rootBox Y, ‖f u‖^2 := by
  symm
  apply sum_of_injOn (fun u : ℤ => u-z) (fun _ _ _ _ he => sub_left_inj.mp he)
    (fun _ hu => root_sub_mem hu hz)
  · intro t _ ht
    have hs : z+t ∉ rootBox Y := fun hu => ht ⟨_,hu, by change z+t-z=t; omega⟩
    simp [hf _ hs]
  · intro u _
    rw [show z+(u-z)=u by omega]

/-- Summing over all possible physical gaps counts every ordered root pair exactly once. -/
theorem sum_sq_delta_eq {Y : ℕ} {f : Wave} (hf : Supported Y f) :
    (∑ t ∈ intBox (2*rootN Y), ∑ z ∈ rootBox Y, ‖delta t f z‖^2) =
      (∑ z ∈ rootBox Y, ‖f z‖^2)^2 := by
  rw [sum_comm]; simp only [delta, norm_mul, norm_star, mul_pow]
  rw [sq, mul_sum]; apply sum_congr rfl; intro z hz
  rw [← sum_mul, translated_full_mass hf hz]

/-- Exact finite budget, with the same normalization for `Y = 0` as in `massSq`. -/
theorem sum_derivEnergy_eq {Y : ℕ} {f : Wave} (hf : Supported Y f) :
    (∑ t ∈ intBox (2*rootN Y), derivEnergy Y f t) = (rootN Y : ℝ) * (massSq Y f)^2 := by
  unfold derivEnergy massSq
  rw [← sum_div, sum_sq_delta_eq hf]
  by_cases hN : (rootN Y : ℝ) = 0
  · simp [hN]
  · field_simp

theorem tsum_derivEnergy_eq {Y : ℕ} {f : Wave} (hf : Supported Y f) :
    (∑' t : ℤ, derivEnergy Y f t) = (rootN Y : ℝ) * (massSq Y f)^2 := by
  rw [tsum_eq_sum (fun _ ht => derivEnergy_eq_zero_of_not_mem hf ht), sum_derivEnergy_eq hf]

theorem tsum_derivEnergy_le {Y : ℕ} {f : Wave} (hf : Supported Y f) (hf₂ : massSq Y f ≤ 1) :
    (∑' t : ℤ, derivEnergy Y f t) ≤ (rootN Y : ℝ) := by
  rw [tsum_derivEnergy_eq hf]
  have hnonneg : 0 ≤ massSq Y f := by unfold massSq; positivity
  simpa only [one_pow, mul_one] using mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hnonneg hf₂ 2) (Nat.cast_nonneg (α := ℝ) (rootN Y))

end E773.Cap
