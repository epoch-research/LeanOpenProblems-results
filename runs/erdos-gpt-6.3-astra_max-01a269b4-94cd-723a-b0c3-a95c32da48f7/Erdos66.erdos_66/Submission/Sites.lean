import Submission.Graphs
import Submission.Digits
import Submission.Section

/-! Uniform estimates on the gates, keys and probabilities of nearby blocks. -/
namespace Erdos66.Book
open Finset Real Filter

variable {B : Book} {q : Params} {a b : ℕ}

/-- Reserve half the gap from the top modulus to the block scale. This absorbs
both the number of terms in the section and the number of nearby blocks. -/
private lemma room (q : Params) : ∀ᶠ b : ℕ in atTop,
    4 * (b:ℝ) ≤ q.δ * exp (q.α/2 * b) ∧ (b:ℝ) + 5 ≤ exp (q.α/2 * b) := by
  have ht := (isLittleO_pow_exp_pos_mul_atTop 1 (half_pos q.hα)).comp_tendsto
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.bound (div_pos q.hd (by norm_num : (0:ℝ) < 4)),
    eventually_ge_atTop 1] with b h hb
  simp only [Function.comp_apply, pow_one, Real.norm_natCast,
    Real.norm_of_nonneg (exp_pos _).le] at h
  have hd := mul_le_mul_of_nonneg_right q.hd' (exp_pos (q.α/2 * b)).le
  constructor <;> linarith only [h, hd, (Nat.one_le_cast (α := ℝ)).mpr hb]

/-- Even the next digit fits in the unused part of the gap. -/
private lemma next_bound (h : B.Window q a b) :
    exp (q.α/2 * b) * ((B.P a : ℝ) * B.D (B.hi a)) ≤ exp a := by
  have hd := h.digit _ (mem_Icc.mpr ⟨h.lower.trans h.overlap, h.upper⟩)
  have hp : 0 < (B.P a : ℝ) := Nat.cast_pos.mpr (B.P_pos a)
  have hd' : 0 < (B.D (B.hi a) : ℝ) := Nat.cast_pos.mpr (B.prime _).pos
  rw [← log_le_iff_le_exp (by positivity), log_mul (exp_pos _).ne' (mul_pos hp hd').ne',
    log_exp, log_mul hp.ne' hd'.ne']
  linarith only [h.topLo, hd, mul_nonneg q.hα.le (Nat.cast_nonneg (α := ℝ) b)]

private lemma rounded_close (h : B.Window q a b) (hr : 4 * (b:ℝ) ≤ q.δ * exp (q.α/2 * b))
    (x : ℤ) : |(B.rounded a x:ℝ) - (x:ℝ)| ≤ q.δ * exp a := by
  have hc : x - B.rounded a x = B.sect a x := sub_eq_of_eq_add (B.coord a x)
  have hn : (B.hi a:ℝ) ≤ 4 * b := by exact_mod_cast h.upper.trans h.many
  rw [abs_sub_comm, ← Int.cast_sub, hc, sect, Int.cast_sum]
  calc
    _ ≤ ∑ i ∈ range (B.hi a), |(B.part a i x:ℝ)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ range (B.hi a), (B.P a : ℝ) * B.D (B.hi a) := by
      refine sum_le_sum fun i hi ↦ ?_
      obtain ⟨hl, hu⟩ := B.part_range a (mem_range.mp hi) x
      rw [abs_of_nonneg (Int.cast_nonneg hl)]
      exact_mod_cast hu.le
    _ ≤ q.δ * exp (q.α/2 * b) * ((B.P a : ℝ) * B.D (B.hi a)) := by
      rw [sum_const, nsmul_eq_mul, card_range]
      exact mul_le_mul_of_nonneg_right (hn.trans hr) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (next_bound h) q.hd.le

/-- In any of the three zones an eligible point has a key in the common
vertex space. The witness for the quotient coordinate is its rounded point. -/
private lemma key_mem {S : Finset ℤ} (hz : Zone a q.δ (B.rounded a) S)
    {τ : Table} (u : Table) {x : ℤ} (hx : x ∈ S) (he : B.eligible τ a x) :
    B.key τ u a x ∈ B.vertices a := by
  classical
  have hr : B.rounded a x ∈ halo a (1/100) := by
    obtain ⟨hl, hu⟩ := mem_halo.mp (hz.outer hx)
    obtain ⟨hl', hu'⟩ := abs_le.mp (hz.close x)
    have hd := mul_le_mul_of_nonneg_right q.hd' (exp_pos (a:ℝ)).le
    rw [mem_halo]
    constructor <;> linarith only [hl, hu, hl', hu', hd, exp_pos (a:ℝ)]
  have hh : B.high a x ∈ B.hSpace a :=
    mem_image.mpr ⟨B.rounded a x, hr,
      Int.mul_ediv_cancel_left _ (Int.natCast_pos.mpr (B.P_pos a)).ne'⟩
  have hl : B.low a x ∈ range (B.C a) := by
    rw [mem_range, low]
    have := B.C_pos a
    have := Int.emod_lt_of_pos x (Int.natCast_pos.mpr this)
    omega
  have ht : B.tags τ u a x ∈ B.tagSpace a := by
    refine mem_image.mpr ⟨fun i _ ↦ B.tag τ u a i x,
      mem_pi.mpr (fun i hi ↦ B.tag_mem u (he i hi)), ?_⟩
    funext i
    by_cases hi : i ∈ B.active a <;> simp [tags, hi]
  exact mem_image.mpr ⟨(B.low a x, B.high a x, B.tags τ u a x),
    mem_product.mpr ⟨hl, mem_product.mpr ⟨hh, ht⟩⟩, rfl⟩

/-- The entire height space, not just the keys of eligible points, uses
positive quotients once the top modulus is less than half the block scale. -/
private lemma height_pos (h : B.Window q a b) (hr : (b:ℝ) + 5 ≤ exp (q.α/2 * b))
    {t : ℤ} (ht : t ∈ B.hSpace a) : 1 ≤ t := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
  have hE : 2 ≤ exp (q.α/2 * b) := by linarith only [hr, Nat.cast_nonneg (α := ℝ) b]
  have hD : 1 ≤ (B.D (B.hi a):ℝ) := Nat.one_le_cast.mpr (B.prime _).pos
  have hP : 2 * (B.P a:ℝ) ≤ exp a :=
    (mul_le_mul hE (le_mul_of_one_le_right (Nat.cast_nonneg _) hD)
      (Nat.cast_nonneg _) (exp_pos _).le).trans (next_bound h)
  have hle : (B.P a:ℝ) ≤ z := by linarith only [hP, (mem_halo.mp hz).1, exp_pos (a:ℝ)]
  rw [Int.le_ediv_iff_mul_le (Int.natCast_pos.mpr (B.P_pos a)), one_mul]
  exact_mod_cast hle

/-- At `x = P * t` with `t ≥ 1`, the reference weight squared is at most
`1/P`. The design factors then give the claimed bound after division by θ. -/
private lemma vertex_prob (h : B.Window q a b) (hr : (b:ℝ) + 5 ≤ exp (q.α/2 * b))
    {k : Key} (hk : k ∈ B.vertices a) :
    B.prob k ∈ Set.Icc 0 (√(a:ℝ) / √(B.C a:ℝ)) := by
  classical
  obtain ⟨⟨l, t, f⟩, hm, rfl⟩ := mem_image.mp hk
  let x := (B.P a:ℤ) * t
  have hx : (B.P a:ℤ) ≤ x := le_mul_of_one_le_right (Int.natCast_nonneg _)
    (height_pos h hr (mem_product.mp (mem_product.mp hm).2).1)
  have hn : (B.P a:ℝ) ≤ (x.toNat:ℝ) := by exact_mod_cast hx.trans (Int.self_le_toNat x)
  have hf : (B.P a:ℝ) * refZ x ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hn.trans (le_add_of_nonneg_right zero_le_one))
      (sq_nonneg (refZ x))).trans (ref_sq x.toNat)
  have hw : refZ x * √(B.C a:ℝ) ≤ B.θ a := by
    refine le_of_sq_le_sq ?_ h.theta_pos.le
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ refZ x ^ 2 * (B.θ a ^ 2 * B.P a) :=
        mul_le_mul_of_nonneg_left h.theta_sq (sq_nonneg _)
      _ = B.θ a ^ 2 * ((B.P a:ℝ) * refZ x ^ 2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hf
  have hc : 0 < √(B.C a:ℝ) := sqrt_pos_of_pos (Nat.cast_pos.mpr (B.C_pos a))
  change √(a:ℝ) * refZ x / B.θ a ∈ Set.Icc 0 _
  refine ⟨div_nonneg (mul_nonneg (sqrt_nonneg _) (refZ_pos x).le) h.theta_pos.le, ?_⟩
  rw [div_le_div_iff₀ h.theta_pos hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (sqrt_nonneg _)

private lemma prob_decay (h : B.Window q a b) (hr : (b:ℝ) + 5 ≤ exp (q.α/2 * b))
    (hab : a ≤ b) :
    √(a:ℝ) / √(B.C a:ℝ) ≤ exp (-(q.β*b)/3) := by
  have hc : 0 < √(B.C a:ℝ) := sqrt_pos_of_pos (Nat.cast_pos.mpr (B.C_pos a))
  have hn : √(a:ℝ) ≤ (b:ℝ) + 5 := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, (Nat.cast_le.mpr hab).trans ?_⟩
    linarith only [Nat.cast_nonneg (α := ℝ) b, sq_nonneg (b:ℝ)]
  rw [div_le_iff₀ hc]
  refine (hn.trans hr).trans ?_
  rw [← le_log_iff_exp_le (mul_pos (exp_pos _) hc), log_mul (exp_pos _).ne' hc.ne',
    log_exp, log_sqrt (Nat.cast_nonneg _)]
  unfold Params.α
  linarith only [h.lowLo, mul_nonneg q.hb.le (Nat.cast_nonneg (α := ℝ) b)]

/-- Division by the top modulus puts all the heights in an interval of
length at most `4 * exp a / P + 1`. -/
private lemma hSpace_card (h : B.Window q a b) (hr : (b:ℝ) + 5 ≤ exp (q.α/2 * b)) :
    (#(B.hSpace a):ℝ) ≤ exp (2 * q.α * b) := by
  let m : ℝ := 101/100 * q.α * b
  have hm : 0 ≤ m := by have := q.hα; dsimp [m]; positivity
  have hp : 0 < (B.P a:ℝ) := Nat.cast_pos.mpr (B.P_pos a)
  have he : exp a ≤ exp m * B.P a := by
    rw [← le_log_iff_exp_le (mul_pos (exp_pos _) hp), log_mul (exp_pos _).ne' hp.ne', log_exp]
    exact sub_le_iff_le_add.mp h.topHi
  have hsub : B.hSpace a ⊆ Ico (0:ℤ) ⌈4 * exp m⌉ := by
    intro t ht
    rw [mem_Ico, Int.lt_ceil]
    refine ⟨zero_le_one.trans (height_pos h hr ht), lt_of_mul_lt_mul_right ?_ hp.le⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    have hu := (mem_halo.mp hz).2
    rw [exp_add] at hu
    calc
      _ ≤ (z:ℝ) := by exact_mod_cast Int.ediv_mul_le z (Int.natCast_pos.mpr (B.P_pos a)).ne'
      _ < 4 * exp a := by
        linarith only [hu, exp_pos (a:ℝ),
          mul_le_mul_of_nonneg_left exp_one_lt_three.le (exp_pos (a:ℝ)).le]
      _ ≤ 4 * exp m * B.P a := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left he (by norm_num)
  calc
    _ ≤ (#(Ico (0:ℤ) ⌈4 * exp m⌉):ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ 5 * exp m := by
      rw [Int.card_Ico, sub_zero, ← Int.cast_natCast,
        Int.toNat_of_nonneg (Int.ceil_nonneg (by positivity))]
      linarith only [Int.ceil_lt_add_one (4 * exp m), one_le_exp hm]
    _ ≤ exp (q.α/2 * b) * exp m :=
      mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hr)
        (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      dsimp only [m]
      linarith only [mul_nonneg q.hα.le (Nat.cast_nonneg (α := ℝ) b)]

/-- A single label and hash cost no more than the whole loaded term in the
window's budget. -/
private lemma tagSet_card (h : B.Window q a b) {i : ℕ} (hi : i ∈ B.band a b) :
    (#(B.tagSet a i):ℝ) ≤ exp (q.slack * b) := by
  have hl : 1 ≤ (B.load (B.band a b) i:ℝ) := by
    have hc (j : ℕ) (hj : j ∈ B.band a b) : 0 < 2 * B.cap j :=
      Nat.mul_pos (by decide) (h.cap1 j hj)
    rw [Nat.one_le_cast, load, bran]
    exact Nat.mul_pos (prod_pos fun j hj ↦ hc j (mem_filter.mp hj).1) (hc i hi)
  have hn := add_nonneg (log_natCast_nonneg (B.des i).labels.card) (log_natCast_nonneg (B.hashes a))
  have hb := log_natCast_nonneg (B.hashes b)
  rw [tagSet, card_product, card_range, Nat.cast_mul]
  refine (mul_le_mul (le_exp_log _) (le_exp_log _) (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  exact (le_add_of_nonneg_right hb).trans
    ((le_mul_of_one_le_left (add_nonneg hn hb) hl).trans (h.cost i hi))

private lemma tagSpace_card (h : B.Window q a b) :
    (#(B.tagSpace a):ℝ) ≤ exp (q.β * b) := by
  classical
  have hl : (q.L:ℝ) * q.slack ≤ q.β := by
    rw [Params.slack, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (q.L:ℝ) q.β]
    refine mul_le_mul_of_nonneg_left ?_ q.hb.le
    calc
      _ ≤ 10000 * (q.L + 1:ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) q.L]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  unfold tagSpace
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_pi, Nat.cast_prod]
  calc
    _ ≤ ∏ _i ∈ B.active a, exp (q.slack * b) :=
      prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _) fun i hi ↦ tagSet_card h (h.active_sub hi)
    _ = exp ((#(B.active a):ℝ) * (q.slack * b)) := by rw [prod_const, exp_nat_mul]
    _ ≤ _ := by
      rw [exp_le_exp, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.len h.active_sub)) q.hs.le).trans hl

private lemma vertices_card (h : B.Window q a b) (hr : (b:ℝ) + 5 ≤ exp (q.α/2 * b)) :
    (#(B.vertices a):ℝ) ≤ exp (4 * q.β * b) := by
  classical
  have hc := (log_le_iff_le_exp (Nat.cast_pos.mpr (B.C_pos a))).mp h.lowHi
  unfold vertices
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_product, card_product, card_range, Nat.cast_mul, Nat.cast_mul]
  refine (mul_le_mul hc (mul_le_mul (hSpace_card h hr) (tagSpace_card h)
    (Nat.cast_nonneg _) (exp_pos _).le) (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  unfold Params.α
  linarith only [mul_nonneg q.hb.le (Nat.cast_nonneg (α := ℝ) b)]

private lemma verts_card (v : B.Valid q b) (hr : (b:ℝ) + 5 ≤ exp (q.α/2 * b)) :
    (#(B.verts q b):ℝ) ≤ exp (10 * q.β * b) := by
  classical
  have hn : (#(neighborhood q b):ℝ) ≤ exp (q.α/2 * b) := by
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [card_range, Nat.cast_add_one]
    linarith only [hr]
  unfold verts
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _a ∈ neighborhood q b, exp (4 * q.β * b) :=
      sum_le_sum fun a ha ↦ vertices_card (v a (mem_neighborhood.mp ha)) hr
    _ ≤ exp (q.α/2 * b) * exp (4 * q.β * b) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hn (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      unfold Params.α
      linarith only [mul_nonneg q.hb.le (Nat.cast_nonneg (α := ℝ) b)]

/-- For fixed parameters, all valid windows admit the same uniform gate,
vertex and probability estimates at sufficiently large levels. -/
theorem sites (q : Params) : ∀ᶠ b : ℕ in Filter.atTop, ∀ B : Book, B.Valid q b → B.Sites q b := by
  classical
  filter_upwards [room q] with b hb
  intro B v
  have hp (a : ℕ) (ha : q.Close a b) := pads (rounded_close (v a ha) hb.1) q.hd.le
  have hz (a : ℕ) (ha : q.Close a b) (p : Option Bool) :
      Zone a q.δ (B.rounded a) (B.gate q p a) := by
    cases p with
    | none => exact (hp a ha).2.2.1
    | some plus => exact (hp a ha).2.2.2 plus
  refine ⟨hz, fun a ha ↦ ⟨(hp a ha).1, (hp a ha).2.1⟩, ?_, ?_, ?_, verts_card v hb.2⟩
  · intro a ha p τ u x hx he
    exact key_mem (hz a ha p) u hx he
  · intro k hk
    obtain ⟨a, ha, hk⟩ := mem_biUnion.mp hk
    rw [mem_neighborhood] at ha
    have hw := vertex_prob (v a ha) hb.2 hk
    exact ⟨hw.1, hw.2.trans (prob_decay (v a ha) hb.2 ha.1)⟩
  · intro k hk
    refine (vertex_prob (v b (q.refl b)) hb.2 hk).2.trans ?_
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (sqrt_nonneg _) (by norm_num))
      (sqrt_nonneg _)

end Erdos66.Book
