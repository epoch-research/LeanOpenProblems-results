import Mathlib

/-!
# Quantile curves of a finite bank of affine wires

`WireBank n lo hi` has `n + 1` **labelled** wires, so even a singleton bank has a
first and a last rank. Ranks are zero-based. `P.Y k t` is the order statistic at
integer rank `k`; sorting permutes the labels, not the set of distinct heights.
No distinctness of offsets, slopes or heights is required. `P.realY x t` interpolates
these heights linearly in the real rank `x`, with a constant extension in rank outside `[0,n]`.
For banks in strictly ordered slope intervals, `P.meetTime Q hgap x y` is the unique
meeting time; it is nondecreasing in the slower rank and nonincreasing in the faster.
-/

namespace E101

noncomputable section

namespace Quantile

open Finset

variable {n : ℕ} {α β : Type*} [LinearOrder α]

/-- The zero-based order statistic of a tuple, counting repetitions. -/
def orderStat (f : Fin n → α) (k : Fin n) : α := f (Tuple.sort f k)

theorem monotone_orderStat (f : Fin n → α) : Monotone (orderStat f) :=
  Tuple.monotone_sort f

private theorem card_filter_orderStat (f : Fin n → α) (p : α → Prop) [DecidablePred p] :
    (univ.filter fun i => p (orderStat f i)).card = (univ.filter fun i => p (f i)).card := by
  apply card_equiv (Tuple.sort f)
  intro i
  rw [mem_filter, mem_filter]
  simp [orderStat]

theorem orderStat_le_iff (f : Fin n → α) (k : Fin n) (a : α) :
    orderStat f k ≤ a ↔ k.val < (univ.filter fun i => f i ≤ a).card := by
  rw [← card_filter_orderStat f (· ≤ a)]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_orderStat f)).symm

theorem orderStat_lt_iff (f : Fin n → α) (k : Fin n) (a : α) :
    orderStat f k < a ↔ k.val < (univ.filter fun i => f i < a).card := by
  rw [← card_filter_orderStat f (· < a)]
  exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone (monotone_orderStat f)).symm

/-- Pointwise comparison survives sorting, even if the sorting permutations differ. -/
theorem orderStat_mono {f g : Fin n → α} (h : ∀ i, f i ≤ g i) (k : Fin n) :
    orderStat f k ≤ orderStat g k := by
  apply (orderStat_le_iff ..).2
  exact lt_of_lt_of_le ((orderStat_le_iff g k _).1 le_rfl) <|
    card_le_card (monotone_filter_right _ fun i _ hi => (h i).trans hi)

theorem orderStat_map [LinearOrder β] (f : Fin n → α) {g : α → β} (hg : Monotone g)
    (k : Fin n) : orderStat (g ∘ f) k = g (orderStat f k) :=
  congrFun (Tuple.unique_monotone (Tuple.monotone_sort (g ∘ f)) (hg.comp (Tuple.monotone_sort f))) k

/-- Uniform lower and upper bounds on *labelled* increments pass to all sorted ranks. -/
theorem orderStat_sub_bounds {f g : Fin n → ℝ} {a b : ℝ}
    (h : ∀ i, a ≤ g i - f i ∧ g i - f i ≤ b) (k : Fin n) :
    a ≤ orderStat g k - orderStat f k ∧ orderStat g k - orderStat f k ≤ b := by
  have shift (u : Fin n → ℝ) (c : ℝ) : orderStat (fun i => u i + c) k = orderStat u k + c :=
    orderStat_map u (g := fun y => y + c) (fun _ _ h' => add_le_add h' le_rfl) k
  have hl := orderStat_mono (f := fun i => f i + a) (g := g) (fun i => by linarith [(h i).1]) k
  have hu := orderStat_mono (f := g) (g := fun i => f i + b) (fun i => by linarith [(h i).2]) k
  rw [shift] at hl hu
  constructor <;> linarith

/-- The uniform Lipschitz estimate corresponding to a two-sided forward secant bound. -/
theorem lipschitzWith_of_secant {f : ℝ → ℝ} {lo hi : ℝ}
    (h : ∀ ⦃s t⦄, s ≤ t → lo * (t - s) ≤ f t - f s ∧ f t - f s ≤ hi * (t - s)) :
    LipschitzWith (max ‖lo‖₊ ‖hi‖₊) f := by
  have bound {s t : ℝ} (hst : s ≤ t) : dist (f t) (f s) ≤ max |lo| |hi| * dist t s := by
    have hd := sub_nonneg.mpr hst
    simpa only [Real.dist_eq, abs_mul, abs_of_nonneg hd, max_mul_of_nonneg _ _ hd] using
      abs_le_max_abs_abs (h hst).1 (h hst).2
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_max, coe_nnnorm, Real.norm_eq_abs]
  rcases le_total y x with hxy | hxy
  · exact bound hxy
  · simpa only [dist_comm (f x), dist_comm x] using bound hxy

/-! ### Interpolation on a finite string of knots -/

private def ramp (z : ℝ) : ℝ := min 1 (max 0 z)

private theorem ramp_of_nonpos {z : ℝ} (h : z ≤ 0) : ramp z = 0 := by
  simp [ramp, max_eq_left h]

private theorem ramp_of_one_le {z : ℝ} (h : 1 ≤ z) : ramp z = 1 :=
  min_eq_left (h.trans (le_max_right _ _))

private theorem ramp_of_mem {z : ℝ} (h : z ∈ Set.Icc 0 1) : ramp z = z := by
  rw [ramp, max_eq_right h.1, min_eq_right h.2]

/-- Linear interpolation of values at `0,…,n`, extended constantly at the ends.
The `i`-th adjacent increment is switched on linearly over the `i`-th unit cell. -/
def interpolate (v : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  v 0 + ∑ i : Fin n, ramp (x - i.val) * (v i.succ - v i.castSucc)

theorem monotone_interpolate {v : Fin (n + 1) → ℝ} (hv : Monotone v) :
    Monotone (interpolate v) := by
  intro x y hxy
  apply add_le_add le_rfl
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (min_le_min_left 1 (max_le_max_left 0 (sub_le_sub_right hxy _)))
    (sub_nonneg.mpr (hv (Fin.castSucc_le_succ i)))

/-- Both the knots' values and the real rank may vary continuously with a parameter. -/
theorem continuous_interpolate {X : Type*} [TopologicalSpace X]
    {v : Fin (n + 1) → X → ℝ} {x : X → ℝ} (hv : ∀ k, Continuous (v k)) (hx : Continuous x) :
    Continuous (fun z => interpolate (fun k => v k z) (x z)) := by
  apply (hv 0).add
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.min (continuous_const.max (hx.sub continuous_const))).mul
      ((hv i.succ).sub (hv i.castSucc))

theorem interpolate_of_nonpos (v : Fin (n + 1) → ℝ) {x : ℝ} (hx : x ≤ 0) :
    interpolate v x = v 0 := by
  have h (i : Fin n) := ramp_of_nonpos (sub_nonpos.mpr (hx.trans (Nat.cast_nonneg i.val)))
  simp [interpolate, h]

-- On cell `k` only the `k`-th ramp changes; all the others are constant.
private theorem ramp_delta (k j : Fin n) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    ramp (k.val + u - j.val) - ramp ((k.val : ℝ) - j.val) = if j = k then u else 0 := by
  rcases lt_trichotomy j k with hj | rfl | hj
  · have h : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show j.val + 1 ≤ k.val from hj)
    rw [ramp_of_one_le (z := k.val + u - j.val) (by linarith [hu.1]),
      ramp_of_one_le (z := (k.val : ℝ) - j.val) (by linarith), if_neg hj.ne, sub_self]
  · simp [ramp_of_mem hu, ramp_of_nonpos le_rfl]
  · have h : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show k.val + 1 ≤ j.val from hj)
    rw [ramp_of_nonpos (z := k.val + u - j.val) (by linarith [hu.2]),
      ramp_of_nonpos (z := (k.val : ℝ) - j.val) (by linarith), if_neg hj.ne', sub_self]

private theorem interpolate_step (v : Fin (n + 1) → ℝ) (k : Fin n) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) : interpolate v (k.val + u) - interpolate v k.val =
    u * (v k.succ - v k.castSucc) := by
  simp only [interpolate, add_sub_add_left_eq_sub, ← sum_sub_distrib, ← sub_mul,
    ramp_delta k _ hu, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

@[simp] theorem interpolate_natCast (v : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    interpolate v k.val = v k := by
  induction k using Fin.induction with
  | zero => exact interpolate_of_nonpos v (by simp)
  | succ i ih =>
    simp only [Fin.val_castSucc] at ih
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith only [ih, interpolate_step v i (u := 1) ⟨zero_le_one, le_rfl⟩]

/-- The barycentric formula on a closed unit cell (in particular, both endpoints agree). -/
theorem interpolate_add (v : Fin (n + 1) → ℝ) (k : Fin n) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    interpolate v (k.val + u) = (1 - u) * v k.castSucc + u * v k.succ := by
  have h := interpolate_step v k hu
  rw [show interpolate v k.val = v k.castSucc from interpolate_natCast v k.castSucc] at h
  linear_combination h

theorem interpolate_of_last_le (v : Fin (n + 1) → ℝ) {x : ℝ} (hx : n ≤ x) :
    interpolate v x = v (Fin.last n) := by
  have h (z : ℝ) (hz : n ≤ z) (i : Fin n) : ramp (z - i.val) = 1 := by
    have : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast (show i.val + 1 ≤ n from i.isLt)
    exact ramp_of_one_le (by linarith)
  calc
    _ = interpolate v n := by simp only [interpolate, h _ hx, h _ le_rfl]
    _ = _ := interpolate_natCast v (Fin.last n)

/-- Uniform bounds on changes of the knots pass to their interpolants at every real rank. -/
theorem interpolate_sub_bounds {v w : Fin (n + 1) → ℝ} {a b : ℝ}
    (h : ∀ i, a ≤ w i - v i ∧ w i - v i ≤ b) (x : ℝ) :
    a ≤ interpolate w x - interpolate v x ∧ interpolate w x - interpolate v x ≤ b := by
  rcases le_or_gt x 0 with hx | hx
  · simpa only [interpolate_of_nonpos _ hx] using h 0
  rcases le_or_gt (n : ℝ) x with hn | hn
  · simpa only [interpolate_of_last_le _ hn] using h (Fin.last n)
  let k : Fin n := ⟨⌊x⌋₊, (Nat.floor_lt hx.le).2 hn⟩
  let u := x - k.val
  have hu : u ∈ Set.Icc 0 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hx.le), sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one x).le⟩
  have hcell (f : Fin (n + 1) → ℝ) : interpolate f x = (1 - u) * f k.castSucc + u * f k.succ := by
    convert interpolate_add f k hu using 2
    dsimp [u]
    ring
  rw [hcell w, hcell v]
  have hw := sub_nonneg.mpr hu.2
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (h k.castSucc).1 hw,
      mul_le_mul_of_nonneg_left (h k.succ).1 hu.1]
  · linarith only [mul_le_mul_of_nonneg_left (h k.castSucc).2 hw,
      mul_le_mul_of_nonneg_left (h k.succ).2 hu.1]

/-! ### Positive relative speed -/

theorem strictMono_of_lower_secant {f : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (h : ∀ ⦃s t⦄, s ≤ t → d * (t - s) ≤ f t - f s) : StrictMono f := by
  intro s t hst
  exact sub_pos.mp ((mul_pos hd (sub_pos.mpr hst)).trans_le (h hst.le))

/-- A continuous curve with uniformly positive forward speed takes each value exactly once.
`±|f 0 - r|/d` bracket the requested level, even if it is already attained at zero. -/
theorem existsUnique_eq_of_lower_secant {f : ℝ → ℝ} (hf : Continuous f) {d : ℝ} (hd : 0 < d)
    (h : ∀ ⦃s t⦄, s ≤ t → d * (t - s) ≤ f t - f s) (r : ℝ) : ∃! t, f t = r := by
  let R := |f 0 - r| / d
  have hR : 0 ≤ R := div_nonneg (abs_nonneg _) hd.le
  have he : d * R = |f 0 - r| := mul_div_cancel₀ _ hd.ne'
  have hl := h (neg_nonpos.mpr hR)
  have hu := h hR
  rw [sub_neg_eq_add, zero_add, he] at hl
  rw [sub_zero, he] at hu
  have hr : r ∈ Set.Icc (f (-R)) (f R) :=
    ⟨by linarith only [hl, le_abs_self (f 0 - r)], by linarith only [hu, neg_le_abs (f 0 - r)]⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ (-R) R hf hr
  exact ⟨t, ht, fun s hs => (strictMono_of_lower_secant hd h).injective (hs.trans ht.symm)⟩

end Quantile

/-- A nonempty tuple of affine wires; `n` is the **last rank**, not the number of wires. -/
structure WireBank (n : ℕ) (lo hi : ℝ) where
  slope : Fin (n + 1) → ℝ
  offset : Fin (n + 1) → ℝ
  slope_mem : ∀ i, slope i ∈ Set.Icc lo hi

namespace WireBank

variable {n : ℕ} {lo hi : ℝ} (P : WireBank n lo hi)

/-- Physical height of a named wire. -/
def height (i : Fin (n + 1)) (t : ℝ) : ℝ := P.offset i + P.slope i * t

/-- Height of a rank, whose physical label may change with time. -/
def Y (k : Fin (n + 1)) (t : ℝ) : ℝ := Quantile.orderStat (fun i => P.height i t) k

/-- Rank-to-label permutation at a time, with Mathlib's index tie-breaker. -/
def labelAt (t : ℝ) : Equiv.Perm (Fin (n + 1)) := Tuple.sort (fun i => P.height i t)

@[simp] theorem height_labelAt (t : ℝ) (k : Fin (n + 1)) :
    P.height (P.labelAt t k) t = P.Y k t := rfl

theorem exists_height_eq_Y (k : Fin (n + 1)) (t : ℝ) : ∃ i, P.height i t = P.Y k t :=
  ⟨P.labelAt t k, rfl⟩

theorem exists_Y_eq_height (i : Fin (n + 1)) (t : ℝ) : ∃ k, P.Y k t = P.height i t :=
  ⟨(P.labelAt t).symm i, by rw [← P.height_labelAt, Equiv.apply_symm_apply]⟩

theorem monotone_Y (t : ℝ) : Monotone (fun k => P.Y k t) :=
  Quantile.monotone_orderStat _

/-- Number of labels strictly below `y` at time `t`. -/
def countLT (t y : ℝ) : ℕ := (Finset.univ.filter fun i => P.height i t < y).card

/-- Number of labels at or below `y` at time `t`. -/
def countLE (t y : ℝ) : ℕ := (Finset.univ.filter fun i => P.height i t ≤ y).card

theorem Y_le_iff (k : Fin (n + 1)) (t y : ℝ) : P.Y k t ≤ y ↔ k.val < P.countLE t y :=
  Quantile.orderStat_le_iff _ _ _

theorem Y_lt_iff (k : Fin (n + 1)) (t y : ℝ) : P.Y k t < y ↔ k.val < P.countLT t y :=
  Quantile.orderStat_lt_iff _ _ _

/-- Precisely the half-open block of ranks occupied by `y` (empty if it is not attained). -/
theorem Y_eq_iff (k : Fin (n + 1)) (t y : ℝ) :
    P.Y k t = y ↔ P.countLT t y ≤ k.val ∧ k.val < P.countLE t y := by
  rw [← not_lt (a := k.val), ← P.Y_lt_iff, not_lt, ← P.Y_le_iff]
  exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

theorem height_secant (i : Fin (n + 1)) {s t : ℝ} (hst : s ≤ t) :
    lo * (t - s) ≤ P.height i t - P.height i s ∧
    P.height i t - P.height i s ≤ hi * (t - s) := by
  have he : P.height i t - P.height i s = P.slope i * (t - s) := by unfold height; ring
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right (P.slope_mem i).1 (sub_nonneg.mpr hst),
    mul_le_mul_of_nonneg_right (P.slope_mem i).2 (sub_nonneg.mpr hst)⟩

theorem Y_secant (k : Fin (n + 1)) {s t : ℝ} (hst : s ≤ t) :
    lo * (t - s) ≤ P.Y k t - P.Y k s ∧ P.Y k t - P.Y k s ≤ hi * (t - s) :=
  Quantile.orderStat_sub_bounds (fun i => P.height_secant i hst) k

theorem lipschitzWith_Y (k : Fin (n + 1)) : LipschitzWith (max ‖lo‖₊ ‖hi‖₊) (P.Y k) :=
  Quantile.lipschitzWith_of_secant (fun _ _ h => P.Y_secant k h)

theorem continuous_Y (k : Fin (n + 1)) : Continuous (P.Y k) := (P.lipschitzWith_Y k).continuous

/-! ### Real-rank quantiles -/

/-- The quantile at real rank `x` and time `t`, clamped to the endpoint ranks off `[0,n]`. -/
def realY (x t : ℝ) : ℝ := Quantile.interpolate (fun k => P.Y k t) x

@[simp] theorem realY_natCast (k : Fin (n + 1)) (t : ℝ) : P.realY k.val t = P.Y k t :=
  Quantile.interpolate_natCast _ _

theorem realY_add (k : Fin n) {u : ℝ} (hu : u ∈ Set.Icc 0 1) (t : ℝ) :
    P.realY (k.val + u) t = (1 - u) * P.Y k.castSucc t + u * P.Y k.succ t :=
  Quantile.interpolate_add _ _ hu

theorem realY_of_nonpos {x : ℝ} (hx : x ≤ 0) (t : ℝ) : P.realY x t = P.Y 0 t :=
  Quantile.interpolate_of_nonpos _ hx

theorem realY_of_last_le {x : ℝ} (hx : n ≤ x) (t : ℝ) : P.realY x t = P.Y (Fin.last n) t :=
  Quantile.interpolate_of_last_le _ hx

theorem monotone_realY (t : ℝ) : Monotone (fun x => P.realY x t) :=
  Quantile.monotone_interpolate (P.monotone_Y t)

/-- Joint continuity in rank and time, including at ties and at the ends. -/
theorem continuous_realY : Continuous (fun p : ℝ × ℝ => P.realY p.1 p.2) :=
  Quantile.continuous_interpolate (v := fun k (p : ℝ × ℝ) => P.Y k p.2)
    (fun k => (P.continuous_Y k).comp continuous_snd) continuous_fst

theorem continuous_realY_rank (t : ℝ) : Continuous (fun x => P.realY x t) :=
  P.continuous_realY.comp (f := fun x : ℝ => (x, t)) (continuous_id.prodMk continuous_const)

theorem realY_secant (x : ℝ) {s t : ℝ} (hst : s ≤ t) :
    lo * (t - s) ≤ P.realY x t - P.realY x s ∧ P.realY x t - P.realY x s ≤ hi * (t - s) :=
  Quantile.interpolate_sub_bounds (fun k => P.Y_secant k hst) x

theorem lipschitzWith_realY (x : ℝ) : LipschitzWith (max ‖lo‖₊ ‖hi‖₊) (P.realY x) :=
  Quantile.lipschitzWith_of_secant (fun _ _ h => P.realY_secant x h)

theorem continuous_realY_time (x : ℝ) : Continuous (P.realY x) := (P.lipschitzWith_realY x).continuous

/-- A closed interval of ranks fills exactly the closed band of heights at time `t`. -/
theorem realY_image_Icc {x y : ℝ} (hxy : x ≤ y) (t : ℝ) :
    (fun z => P.realY z t) '' Set.Icc x y = Set.Icc (P.realY x t) (P.realY y t) :=
  (P.continuous_realY_rank t).continuousOn.image_Icc_of_monotoneOn hxy ((P.monotone_realY t).monotoneOn _)

/-! ### Meetings of two banks in strictly ordered slope intervals -/

variable {m : ℕ} {lo' hi' : ℝ} (Q : WireBank m lo' hi')

/-- Secants of the relative height (second bank minus first bank). -/
theorem realY_diff_secant (x y : ℝ) {s t : ℝ} (hst : s ≤ t) :
    (lo' - hi) * (t - s) ≤ (Q.realY y t - P.realY x t) - (Q.realY y s - P.realY x s) ∧
    (Q.realY y t - P.realY x t) - (Q.realY y s - P.realY x s) ≤ (hi' - lo) * (t - s) := by
  constructor
  · linarith only [(Q.realY_secant y hst).1, (P.realY_secant x hst).2]
  · linarith only [(Q.realY_secant y hst).2, (P.realY_secant x hst).1]

theorem strictMono_realY_diff (hgap : hi < lo') (x y : ℝ) :
    StrictMono (fun t => Q.realY y t - P.realY x t) :=
  Quantile.strictMono_of_lower_secant (sub_pos.mpr hgap) (fun _ _ h => (P.realY_diff_secant Q x y h).1)

theorem existsUnique_realY_eq (hgap : hi < lo') (x y : ℝ) : ∃! t, P.realY x t = Q.realY y t := by
  have hc : Continuous (fun t => Q.realY y t - P.realY x t) :=
    (Q.continuous_realY_time y).sub (P.continuous_realY_time x)
  obtain ⟨t, ht, huniq⟩ := Quantile.existsUnique_eq_of_lower_secant hc (sub_pos.mpr hgap)
    (fun _ _ h => (P.realY_diff_secant Q x y h).1) 0
  exact ⟨t, (sub_eq_zero.mp ht).symm, fun s hs => huniq s (sub_eq_zero.mpr hs.symm)⟩

/-- The meeting time of slow rank `x` in `P` and fast rank `y` in `Q`. -/
def meetTime (hgap : hi < lo') (x y : ℝ) : ℝ := (P.existsUnique_realY_eq Q hgap x y).exists.choose

theorem realY_meetTime (hgap : hi < lo') (x y : ℝ) :
    P.realY x (P.meetTime Q hgap x y) = Q.realY y (P.meetTime Q hgap x y) :=
  (P.existsUnique_realY_eq Q hgap x y).exists.choose_spec

theorem realY_eq_iff_eq_meetTime (hgap : hi < lo') (x y t : ℝ) :
    P.realY x t = Q.realY y t ↔ t = P.meetTime Q hgap x y :=
  ⟨fun ht => (P.existsUnique_realY_eq Q hgap x y).unique ht (P.realY_meetTime Q hgap x y),
    fun ht => ht ▸ P.realY_meetTime Q hgap x y⟩

theorem meetTime_le_iff (hgap : hi < lo') (x y t : ℝ) :
    P.meetTime Q hgap x y ≤ t ↔ P.realY x t ≤ Q.realY y t := by
  have h := (P.strictMono_realY_diff Q hgap x y).le_iff_le (a := P.meetTime Q hgap x y) (b := t)
  simpa only [P.realY_meetTime Q hgap x y, sub_self, sub_nonneg] using h.symm

theorem le_meetTime_iff (hgap : hi < lo') (x y t : ℝ) :
    t ≤ P.meetTime Q hgap x y ↔ Q.realY y t ≤ P.realY x t := by
  have h := (P.strictMono_realY_diff Q hgap x y).le_iff_le (a := t) (b := P.meetTime Q hgap x y)
  simpa only [P.realY_meetTime Q hgap x y, sub_self, sub_nonpos] using h.symm

/-- Increasing the slower rank moves the meeting forward along the faster quantile. -/
theorem monotone_meetTime_left (hgap : hi < lo') (y : ℝ) : Monotone (fun x => P.meetTime Q hgap x y) := by
  intro x x' hxx'
  apply (P.meetTime_le_iff Q hgap x y _).2
  exact (P.monotone_realY _ hxx').trans_eq (P.realY_meetTime Q hgap x' y)

/-- Increasing the faster rank moves the meeting backward along the slower quantile. -/
theorem antitone_meetTime_right (hgap : hi < lo') (x : ℝ) : Antitone (P.meetTime Q hgap x) := by
  intro y y' hyy'
  apply (P.meetTime_le_iff Q hgap x y' _).2
  exact (P.realY_meetTime Q hgap x y).trans_le (Q.monotone_realY _ hyy')

end WireBank

end

end E101
