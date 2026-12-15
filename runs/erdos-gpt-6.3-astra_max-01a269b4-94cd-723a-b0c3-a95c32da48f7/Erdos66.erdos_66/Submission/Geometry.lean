import Submission.Speed

/-! Geometry of the sliding window in the logarithmic clock. -/
namespace Erdos66.Clock
open Filter Finset Real
noncomputable section

variable {B : Book} {m : ℝ → ℕ} {q : Params} {a b i j : ℕ} {x y : ℝ}

private lemma clock_succ (B : Book) (i : ℕ) :
    clock B.D (i+1) = clock B.D i + log (B.D i) := by
  have hp : 0 < ∏ j ∈ range i, B.D j := B.base_pos i
  have hd := (B.prime i).pos
  rw [clock, prod_range_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), clock]

private lemma clock_step (B : Book) (i : ℕ) :
    clock B.D i + 1 ≤ clock B.D (i+1) := by
  rw [clock_succ]
  have hd : (3 : ℝ) ≤ B.D i := by exact_mod_cast Nat.succ_le_of_lt (B.odd i)
  have h3 : 1 ≤ log 3 := by linarith only [log_three_gt_d9]
  exact add_le_add_right (h3.trans (log_le_log (by norm_num) hd)) _

private lemma clock_mono (B : Book) : Monotone (clock B.D) :=
  monotone_nat_of_le_succ fun i ↦ (le_add_of_nonneg_right zero_le_one).trans (clock_step B i)

private lemma index_le_clock (B : Book) (i : ℕ) : (i : ℝ) ≤ clock B.D i := by
  induction i with
  | zero => simp [clock]
  | succ i ih =>
    rw [Nat.cast_succ]
    exact (add_le_add_left ih _).trans (clock_step B i)

/-- The finite search in `pos` includes a point strictly past the threshold. -/
private lemma pos_spec (B : Book) (hx : 0 ≤ x) :
    clock B.D (pos B.D x) ≤ x ∧ x < clock B.D (pos B.D x + 1) := by
  have hl : clock B.D (pos B.D x) ≤ x :=
    Nat.findGreatest_spec (P := fun k ↦ clock B.D k ≤ x) (Nat.zero_le _) (by simpa [clock] using hx)
  have hi : pos B.D x ≤ ⌈2*x⌉₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (index_le_clock B _).trans (hl.trans (by linarith only [hx, Nat.le_ceil (2*x)]))
  exact ⟨hl, lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun k ↦ clock B.D k ≤ x)
    (Nat.lt_succ_self _) (Nat.succ_le_succ hi))⟩

/-- At either cutoff the rounding error is bounded by one small clock step. -/
private structure Cut (B : Book) (q : Params) (b i : ℕ) (x : ℝ) : Prop where
  le : clock B.D i ≤ x
  lt : x < clock B.D (i+1)
  start : 9/10 * q.β * b ≤ clock B.D i
  stop : x ≤ b
  gap : x - clock B.D i ≤ q.α * b / 1000

private lemma Cut.mono (cx : Cut B q b i x) (cy : Cut B q b j y) (h : x ≤ y) : i ≤ j := by
  exact le_of_not_gt fun he ↦ cy.lt.not_ge ((clock_mono B he).trans (cx.le.trans h))

private lemma make_cut (h : Speed m B.D q b) (hi : i = pos B.D x)
    (hl : 99/100 * q.β * b ≤ x) (hr : x ≤ b) : Cut B q b i x := by
  have hb := q.hb
  have hc : clock B.D i ≤ x ∧ x < clock B.D (i+1) := by
    rw [hi]
    exact pos_spec B (le_trans (by positivity) hl)
  have hs : 9/10 * q.β * b ≤ clock B.D i := by
    exact le_of_not_gt fun he ↦ (h.no_jump i he).not_ge (hl.trans hc.2.le)
  refine ⟨hc.1, hc.2, hs, hr, ?_⟩
  have hu := (h.below i hs (hc.1.trans hr)).2.2.2
  linarith only [hu, clock_succ B i, hc.2]

private lemma cuts (t : Timed B m) (h : Speed m B.D q b) (ha : q.Close a b) :
    Cut B q b (B.lo a) (lower m a) ∧ Cut B q b (B.hi a) (upper m a) ∧
      lower m b ≤ upper m a := by
  have hb := Nat.cast_nonneg (α := ℝ) b
  have hβ := mul_nonneg q.hb.le hb
  have hsmall := mul_le_mul_of_nonneg_right q.hb' hb
  have hab : (a : ℝ) ≤ b := Nat.cast_le.mpr ha.1
  have hd := ha.2
  unfold Params.α at hd
  obtain ⟨h1, h2, -⟩ := h.lower_bound a ha
  have h3 := (h.lower_bound b (q.refl b)).2.1
  have h4 : lower m b ≤ upper m a := by
    unfold upper
    linarith only [hb, hsmall, hd, h2, h3]
  have h5 := (h.lip a ha).1.trans h4
  have hl : 99/100 * q.β * b ≤ lower m a := by linarith only [hβ, h1]
  have hu : upper m a ≤ b := by
    unfold upper
    linarith only [hβ, hab, h1]
  exact ⟨make_cut h (congrFun t.lo a) hl (h5.trans hu),
    make_cut h (congrFun t.hi a) (hl.trans h5) hu, h4⟩

private lemma upper_lip (h : Speed m B.D q b) (ha : q.Close a b) :
    upper m a ≤ upper m b ∧ upper m b - upper m a ≤ b - (a : ℝ) := by
  obtain ⟨hl, hd⟩ := h.lip a ha
  unfold upper
  constructor <;> linarith only [hl, hd]

private lemma extremes (h : Speed m B.D q b) (ha : q.Close a b)
    (cl : Cut B q b (B.lo a) (lower m a)) (cu : Cut B q b (B.hi a) (upper m a)) :
    99/100 * q.β * b ≤ log (B.C a) ∧ log (B.C a) ≤ 101/100 * q.β * b ∧
    99/100 * q.α * b ≤ a - log (B.P a) ∧ a - log (B.P a) ≤ 101/100 * q.α * b := by
  rw [show log (B.C a) = clock B.D (B.lo a) from rfl,
    show log (B.P a) = clock B.D (B.hi a) from rfl]
  obtain ⟨h1, h2, -⟩ := h.lower_bound a ha
  have hβ := mul_nonneg q.hb.le (Nat.cast_nonneg (α := ℝ) b)
  have hg := cl.gap
  have hu := cu.le
  have hk := cu.gap
  unfold upper at hu hk
  unfold Params.α at hg hk ⊢
  exact ⟨by linarith only [hβ, h1, hg], by linarith only [hβ, h2, cl.le],
    by linarith only [hβ, h1, hu], by linarith only [hβ, h2, hk]⟩

/-- Include the right endpoint for the digit that is just about to enter. -/
private structure BandInfo (B : Book) (m : ℝ → ℕ) (q : Params) (a b : ℕ) : Prop where
  level : ∀ i ∈ B.band a b, m b ≤ freq m B.D i + 1 ∧ freq m B.D i ≤ m b
  spacing : ∀ i, B.lo a ≤ i → i ≤ B.hi b → 100 * q.c * b ≤ log (B.D i)
  digit : ∀ i ∈ Icc (B.lo a) (B.hi b), log (B.D i) ≤ q.α * b / 1000

private lemma band_info (h : Speed m B.D q b) (cl : Cut B q b (B.lo a) x)
    (cu : Cut B q b (B.hi b) y) : BandInfo B m q a b := by
  have at_i (i : ℕ) (hi : B.lo a ≤ i) (hj : i ≤ B.hi b) :=
    h.below i (cl.start.trans (clock_mono B hi)) ((clock_mono B hj).trans (cu.le.trans cu.stop))
  refine ⟨?_, fun i hi hj ↦ (at_i i hi hj).2.2.1, ?_⟩
  · intro i hi
    obtain ⟨hl, hr⟩ := mem_Ico.mp hi
    have hh := at_i i hl hr.le
    exact ⟨hh.1, hh.2.1⟩
  · intro i hi
    obtain ⟨hl, hr⟩ := mem_Icc.mp hi
    exact (at_i i hl hr).2.2.2

/-- The disjoint clock steps have length at least `c * b`, and fit in `[0,b]`. -/
private lemma band_length (h : Speed m B.D q b) (r : BandInfo B m q a b)
    (ord : B.lo a ≤ B.hi b) (cu : Cut B q b (B.hi b) y) : (B.band a b).card ≤ q.L := by
  have hp : 0 < q.c * b := lt_of_lt_of_le (by norm_num) h.huge
  have hc : (q.L : ℝ) * (q.c * b) = b := by
    have hl : 0 < (q.L : ℝ) := Nat.cast_pos.mpr q.hL
    rw [Params.c, ← mul_assoc, mul_one_div, div_self hl.ne', one_mul]
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ∑ _ ∈ B.band a b, q.c * b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ B.band a b, (clock B.D (i+1) - clock B.D i) := by
      refine sum_le_sum fun i hi ↦ ?_
      obtain ⟨hl, hr⟩ := mem_Ico.mp hi
      rw [clock_succ]
      linarith only [hp, r.spacing i hl hr.le]
    _ = clock B.D (B.hi b) - clock B.D (B.lo a) := sum_Ico_sub (clock B.D) ord
    _ ≤ (b : ℝ) := by
      have hl := (Nat.cast_nonneg _).trans (index_le_clock B (B.lo a))
      exact (sub_le_self _ hl).trans (cu.le.trans cu.stop)
    _ = _ := hc.symm

/-- A short displacement cannot skip over a whole extra digit. -/
private lemma Cut.short (ci : Cut B q b i x) (cj : Cut B q b j y) (r : BandInfo B m q a b)
    (hl : B.lo a ≤ i) (hr : j ≤ B.hi b) (hd : y - x ≤ q.c * b) : j ≤ i + 1 := by
  by_contra! he
  have hs := r.spacing (i+1) (Nat.le_succ_of_le hl) (he.le.trans hr)
  have hu := (clock_mono B (show i+1+1 ≤ j from he)).trans cj.le
  rw [clock_succ] at hu
  linarith only [hs, hu, ci.lt, hd, mul_nonneg q.hc.le (Nat.cast_nonneg (α := ℝ) b)]

/-- At levels that can occur on this band the priority periods exceed its length. -/
private lemma ranks_inj (t : Timed B m) (h : Speed m B.D q b) (r : BandInfo B m q a b)
    (hlen : (B.band a b).card ≤ q.L) : Set.InjOn B.rank (B.band a b) := by
  intro i hi j hj hij
  have hp : q.L < period (freq m B.D i) := by
    have hu := (r.level i hi).1
    rw [h.shape.2, period]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ_of_le hu) _))
  simp only [t.rank, priority, prio, Nat.pair_eq_pair] at hij
  obtain ⟨he, hm⟩ := hij
  rw [← he] at hm
  have hc := hlen.trans_lt hp
  rw [Book.band, Nat.card_Ico] at hc
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  apply Nat.ModEq.eq_of_abs_lt (m := period (freq m B.D i)) hm
  rw [abs_lt]
  omega

private lemma locations (t : Timed B m) (h : Speed m B.D q b) (ha : q.Close a b)
    (r : BandInfo B m q a b) (hlen : (B.band a b).card ≤ q.L) : Locations B m a b := by
  refine ⟨(h.lower_bound a ha).2.2, r.level, ranks_inj t h r hlen, ?_⟩
  intro i hi
  obtain ⟨hl, hr⟩ := mem_Ico.mp hi
  have hu := r.digit i (mem_Icc.mpr ⟨hl, hr.le⟩)
  unfold Params.α at hu
  have hb := Nat.cast_nonneg (α := ℝ) b
  exact ⟨log_natCast_nonneg _, by linarith only [hu, hb, mul_le_mul_of_nonneg_right q.hb' hb]⟩

private lemma bits_eq (t : Timed B m) (a : ℕ) : B.bits a =
    ⌊4 * (clock B.D (B.hi a+1) - upper m a) - log (B.D (B.hi a))⌋₊ := by
  simp only [t.bits, t.hi, change]

private lemma floor_diff (hab : a ≤ b) (h1 : y ≤ x) (h2 : x - y ≤ 4 * (b - (a : ℝ))) :
    ⌊y⌋₊ ≤ ⌊x⌋₊ ∧ ⌊x⌋₊ ≤ ⌊y⌋₊ + 4*(b-a) + 1 := by
  refine ⟨Nat.floor_mono h1, Nat.floor_le_of_le ?_⟩
  push_cast [Nat.cast_sub hab]
  linarith only [h2, Nat.lt_floor_add_one y]

private lemma bits_step (t : Timed B m) (h : Speed m B.D q b) (ha : q.Close a b)
    (he : B.hi b = B.hi a) : B.bits b ≤ B.bits a ∧ B.bits a ≤ B.bits b + 4*(b-a) + 1 := by
  obtain ⟨h1, h2⟩ := upper_lip h ha
  rw [bits_eq t a, bits_eq t b, he]
  apply floor_diff ha.1
  · linarith only [h1]
  · linarith only [h2]

private lemma pow_two_floor {d : ℕ} (hd : 0 < d) (h : 2 * log d + 1 ≤ x) : d ≤ 2 ^ ⌊x⌋₊ := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply (log_le_log_iff (Nat.cast_pos.mpr hd) (by positivity)).mp
  rw [log_pow]
  have hhalf : 1/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg ⌊x⌋₊)
  linarith only [hm, h, Nat.lt_floor_add_one x]

/-- Immediately across a short crossing, the old bit count has fallen to zero
and the new count is large enough to encode a whole digit. -/
private lemma bits_cross (t : Timed B m) (h : Speed m B.D q b) (r : BandInfo B m q a b)
    (ca : Cut B q b (B.hi a) (upper m a)) (cb : Cut B q b (B.hi b) (upper m b))
    (hl : B.lo a ≤ B.hi a) (hs : upper m b - upper m a ≤ q.c * b)
    (he : B.hi b = B.hi a + 1) : B.bits a = 0 ∧ B.D (B.hi b) ≤ 2^(B.bits b) := by
  have hle : B.hi a ≤ B.hi b := by rw [he]; exact Nat.le_succ _
  rw [bits_eq t a, bits_eq t b]
  constructor
  · apply Nat.floor_of_nonpos
    have hu : clock B.D (B.hi a+1) ≤ upper m b := by rw [← he]; exact cb.le
    linarith only [hu, hs, r.spacing _ hl hle, h.huge]
  · apply pow_two_floor (B.prime _).pos
    have hu : upper m a < clock B.D (B.hi b) := by rw [he]; exact ca.lt
    rw [clock_succ]
    linarith only [hu, hs, r.spacing _ (hl.trans hle) le_rfl, h.huge]

theorem geometry (speed : HasSpeed) : Geometry := by
  intro H m B hm t
  filter_upwards [speed hm t.grow] with b hb
  intro q hq a ha
  have h := hb q hq
  obtain ⟨la, ua, hgap⟩ := cuts t h ha
  obtain ⟨lb, ub, -⟩ := cuts t h (q.refl b)
  have hl := h.lip a ha
  have hu := upper_lip h ha
  have hlo := la.mono lb hl.1
  have hhi := ua.mono ub hu.1
  have hover := lb.mono ua hgap
  have hmany : B.hi b ≤ 4*b := by
    have : B.hi b ≤ b := Nat.cast_le.mp ((index_le_clock B _).trans (ub.le.trans ub.stop))
    omega
  have r := band_info h la ub
  have hlen := band_length h r (hlo.trans (hover.trans hhi)) ub
  obtain ⟨l1, l2, u1, u2⟩ := extremes h ha la ua
  have short (hd : (b : ℝ) - a ≤ q.c * b) : B.lo b ≤ B.lo a + 1 ∧ B.hi b ≤ B.hi a + 1 :=
    ⟨la.short lb r le_rfl (hover.trans hhi) (hl.2.trans hd),
      ua.short ub r (hlo.trans hover) le_rfl (hu.2.trans hd)⟩
  refine ⟨⟨hlo, hhi, hover, hmany, hlen, l1, l2, u1, u2, r.digit, short, bits_step t h ha, ?_⟩,
    locations t h ha r hlen⟩
  intro hd hne
  have hs := (short hd).2
  exact bits_cross t h r ua ub (hlo.trans hover) (hu.2.trans hd) (by omega)

end
end Erdos66.Clock
