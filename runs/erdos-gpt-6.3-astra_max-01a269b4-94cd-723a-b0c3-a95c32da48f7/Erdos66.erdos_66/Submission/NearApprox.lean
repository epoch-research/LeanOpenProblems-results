import Submission.Rect
import Submission.Reference

/-! Averaging a periodically filtered rectangle over a short interval of translations. -/
namespace Erdos66
open Finset Real
noncomputable section

/-- The square-root error allows for the two blocks to have different scales:
a boundary strip of the second block can cover the whole first block. -/
def NearApprox' : Prop := ∀ {a b P : ℕ} {n : ℤ} {S T : Finset ℤ} {E : ℤ → Prop}
    {z w : ℤ → ℤ} {d f δ : ℝ}, a ≤ b → 0 < P → (P:ℝ) ≤ δ * exp a →
    0 < δ → δ ≤ 1/1000 → (1-δ)*b ≤ a → 0 < d → 0 < f →
    Zone a δ z S → Zone b δ w T →
    (∀ x : ℤ, (pcount P E x : ℝ) ∈ Set.Icc ((1-δ)*P*d*f) ((1+δ)*P*d*f)) →
    |rect a b n S T E z w d f - b * ideal a b n| ≤ 10000 * √δ * b

private def band (a b : ℕ) (n : ℤ) (r : ℝ) : Finset ℤ :=
  cells n (halo a r) (halo b r)

private def weight (n x : ℤ) : ℝ := refZ x * refZ (n-x)

private def mass (n : ℤ) (C : Finset ℤ) : ℝ := ∑ x ∈ C, weight n x

variable {a b P : ℕ} {n : ℤ} {S T : Finset ℤ} {E : ℤ → Prop}
  {z w : ℤ → ℤ} {d f δ : ℝ}

private lemma weight_nonneg (n x : ℤ) : 0 ≤ weight n x :=
  mul_nonneg (refZ_pos _).le (refZ_pos _).le

private lemma halo_mono {r s : ℝ} (h : r ≤ s) : halo a r ⊆ halo a s := by
  intro x hx
  obtain ⟨hl, hu⟩ := mem_halo.mp hx
  have hr := mul_le_mul_of_nonneg_right h (exp_pos (a:ℝ)).le
  exact mem_halo.mpr ⟨(sub_le_sub_left hr _).trans hl, hu.trans_le (by gcongr)⟩

private lemma band_mono {r s : ℝ} (h : r ≤ s) : band a b n r ⊆ band a b n s := by
  intro x hx
  obtain ⟨ha, hb⟩ := mem_cells.mp hx
  exact mem_cells.mpr ⟨halo_mono h ha, halo_mono h hb⟩

private lemma mass_mono (h : S ⊆ T) : mass n S ≤ mass n T :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _ ↦ weight_nonneg n x)

private lemma card_halo_error (a : ℕ) {r : ℝ} (hr : -1/2 ≤ r) :
    |(#(halo a r) : ℝ) - (exp ((a:ℝ)+1) - exp a + 2*r*exp a)| ≤ 1 := by
  have h : ⌈exp a - r * exp a⌉ ≤ ⌈exp ((a:ℝ)+1) + r * exp a⌉ := by
    apply Int.ceil_mono
    rw [exp_add]
    linarith only [mul_le_mul_of_nonneg_right hr (exp_pos (a:ℝ)).le,
      mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos (a:ℝ)).le]
  rw [halo, Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h),
    Int.cast_sub, abs_le]
  constructor
  · linarith only [Int.le_ceil (exp ((a:ℝ)+1) + r * exp a),
      Int.ceil_lt_add_one (exp a - r * exp a)]
  · linarith only [Int.le_ceil (exp a - r * exp a),
      Int.ceil_lt_add_one (exp ((a:ℝ)+1) + r * exp a)]

private lemma halo_sizes (hδ : 0 < δ) (hsmall : δ ≤ 1/1000) (hscale : 1 ≤ δ * exp a) :
    (#(halo a (3*δ)) : ℝ) ≤ 10 * exp a ∧
    (#(halo a (3*δ) \ halo a (-3*δ)) : ℝ) ≤ 20 * δ * exp a := by
  have hw := (abs_le.mp (card_halo_error a (r := 3*δ) (by linarith))).2
  have ht := (abs_le.mp (card_halo_error a (r := -3*δ) (by linarith))).1
  constructor
  · rw [exp_add] at hw
    linarith only [hw, one_le_exp (Nat.cast_nonneg a),
      mul_le_mul_of_nonneg_right hsmall (exp_pos (a:ℝ)).le,
      mul_le_mul_of_nonneg_left exp_one_lt_three.le (exp_pos (a:ℝ)).le]
  · have hsub : halo a (-3*δ) ⊆ halo a (3*δ) := halo_mono (by linarith)
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    linarith only [hscale, hw, ht]

private lemma cells_sdiff_card (n : ℤ) (S T S' T' : Finset ℤ) :
    #(cells n S T \ cells n S' T') ≤ #(S \ S') + #(T \ T') := by
  have hs : cells n S T \ cells n S' T' ⊆ (S \ S') ∪ (T \ T').image (n - ·) := by
    intro x hx
    obtain ⟨h, hn⟩ := mem_sdiff.mp hx
    obtain ⟨ha, hb⟩ := mem_cells.mp h
    by_cases hx' : x ∈ S'
    · have hy : n-x ∉ T' := fun hy ↦ hn (mem_cells.mpr ⟨hx', hy⟩)
      exact mem_union_right _ (mem_image.mpr ⟨n-x, mem_sdiff.mpr ⟨hb, hy⟩, sub_sub_cancel _ _⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha, hx'⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

private lemma halo_lower {x : ℤ} (hsmall : δ ≤ 1/1000) (hx : x ∈ halo a (3*δ)) :
    exp a / 2 ≤ (x:ℝ) := by
  linarith only [(mem_halo.mp hx).1, mul_le_mul_of_nonneg_right hsmall (exp_pos (a:ℝ)).le,
    exp_pos (a:ℝ)]

private lemma scaled_ref {x : ℤ} (hsmall : δ ≤ 1/1000) (hx : x ∈ halo a (3*δ)) :
    √(exp a) * refZ x ≤ 2 := by
  have ht : (x:ℝ) ≤ (x.toNat:ℝ) := by exact_mod_cast Int.self_le_toNat x
  have he : exp a ≤ 2 * ((x.toNat:ℝ) + 1) := by linarith only [ht, halo_lower hsmall hx]
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow, sq_sqrt (exp_pos _).le, refZ]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (refSeq x.toNat)), ref_sq x.toNat]

private lemma scaled_mass {C : Finset ℤ} (hsmall : δ ≤ 1/1000)
    (h : C ⊆ band a b n (3*δ)) :
    √(exp a) * √(exp b) * mass n C ≤ (#C:ℝ) * 4 := by
  rw [mass, Finset.mul_sum]
  calc
    _ ≤ ∑ _x ∈ C, (2:ℝ) * 2 := by
      refine sum_le_sum fun x hx ↦ ?_
      obtain ⟨ha, hb⟩ := mem_cells.mp (h hx)
      rw [weight, mul_mul_mul_comm]
      exact mul_le_mul (scaled_ref hsmall ha) (scaled_ref hsmall hb)
        (mul_nonneg (sqrt_nonneg _) (refZ_pos _).le) (by norm_num)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; norm_num

/-- For the boundary use *both* the length bound at scale `a` and the
strip bound at scale `b`, taking their geometric mean before normalizing. -/
private lemma mass_bounds (n : ℤ) (hab : a ≤ b) (hδ : 0 < δ) (hsmall : δ ≤ 1/1000)
    (hscale : 1 ≤ δ * exp a) :
    mass n (band a b n (3*δ)) ≤ 40 ∧
    mass n (band a b n (3*δ)) - mass n (band a b n (-3*δ)) ≤ 80 * √δ := by
  let U := band a b n (3*δ)
  let L := band a b n (-3*δ)
  change mass n U ≤ 40 ∧ mass n U - mass n L ≤ 80 * √δ
  have hsub : L ⊆ U := band_mono (by linarith)
  have he : exp a ≤ exp b := exp_le_exp.mpr (Nat.cast_le.mpr hab)
  have hde := mul_le_mul_of_nonneg_left he hδ.le
  obtain ⟨ha, hda⟩ := halo_sizes hδ hsmall hscale
  have hdb := (halo_sizes hδ hsmall (hscale.trans hde)).2
  have hc : (#U : ℝ) ≤ 10 * exp a :=
    (Nat.cast_le.mpr (show #U ≤ #(halo a (3*δ)) from card_filter_le _ _)).trans ha
  have hp : 0 < √(exp a) * √(exp b) := by positivity
  constructor
  · have hs : exp a ≤ √(exp a) * √(exp b) := by
      simpa only [mul_self_sqrt (exp_pos _).le] using
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) (sqrt_nonneg (exp a))
    apply le_of_mul_le_mul_left _ hp
    have hu : U ⊆ band a b n (3*δ) := Subset.rfl
    linarith only [hc, hs, scaled_mass hsmall hu]
  · have hc₁ : (#(U \ L) : ℝ) ≤ 10 * exp a :=
      (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hc
    have hc₂ : (#(U \ L) : ℝ) ≤ 40 * δ * exp b := by
      have hd : (#(U \ L) : ℝ) ≤ (#(halo a (3*δ) \ halo a (-3*δ)) : ℝ) +
          (#(halo b (3*δ) \ halo b (-3*δ)) : ℝ) := by
        rw [← Nat.cast_add, Nat.cast_le]
        exact cells_sdiff_card n (halo a (3*δ)) (halo b (3*δ))
          (halo a (-3*δ)) (halo b (-3*δ))
      linarith only [hd, hda, hdb, hde]
    have hgeom : (#(U \ L) : ℝ) ≤ 20 * √δ * (√(exp a) * √(exp b)) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc
        _ ≤ (10 * exp a) * (40 * δ * exp b) := by
          rw [sq]
          exact mul_le_mul hc₁ hc₂ (Nat.cast_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_pow, mul_pow, mul_pow, sq_sqrt hδ.le, sq_sqrt (exp_pos _).le,
            sq_sqrt (exp_pos _).le]
          ring
    have hdiff : mass n U - mass n L = mass n (U \ L) :=
      sub_eq_iff_eq_add.mpr (sum_sdiff hsub).symm
    rw [hdiff]
    apply le_of_mul_le_mul_left _ hp
    have hd : U \ L ⊆ band a b n (3*δ) := sdiff_subset
    linarith only [hgeom, scaled_mass hsmall hd]

/-! Translating a zone and comparing the two reference weights. -/

private lemma shift_zone (hz : Zone a δ z S) {x y : ℤ} (hxy : |(y:ℝ) - x| ≤ δ * exp a) :
    (x ∈ halo a (-3*δ) → y ∈ S) ∧ (y ∈ S → x ∈ halo a (3*δ)) := by
  obtain ⟨hl, hu⟩ := abs_sub_le_iff.mp hxy
  constructor
  · intro hx
    apply hz.inner
    rw [mem_halo] at hx ⊢
    constructor <;> linarith only [hx.1, hx.2, hl, hu]
  · intro hy
    have hx := mem_halo.mp (hz.outer hy)
    rw [mem_halo]
    constructor <;> linarith only [hx.1, hx.2, hl, hu]

private lemma ref_ratio {x y : ℤ} {q : ℝ} (hx : 0 < (x:ℝ)) (hy : 0 < (y:ℝ))
    (hq : 1 ≤ q) (h : (x:ℝ) ≤ q * y) : refZ y ≤ q * refZ x := by
  rcases le_total x y with hxy | hyx
  · exact (ref_anti (Int.toNat_le_toNat hxy)).trans (le_mul_of_one_le_left (refZ_pos x).le hq)
  · have hc (k : ℤ) (hk : 0 < (k:ℝ)) : (k.toNat:ℝ) = (k:ℝ) := by
      have hk' : 0 ≤ k := by exact_mod_cast hk.le
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hk']
    have hs := ref_slow (Int.toNat_le_toNat hyx)
    rw [hc x hx, hc y hy] at hs
    apply le_of_mul_le_mul_left _ hy
    calc
      _ ≤ (x:ℝ) * refZ x := hs
      _ ≤ q * (y:ℝ) * refZ x := mul_le_mul_of_nonneg_right h (refZ_pos x).le
      _ = _ := by ring

private lemma rounded_ref (hδ : 0 < δ) (hsmall : δ ≤ 1/1000) (hz : Zone a δ z S)
    {x y : ℤ} (hxy : |(y:ℝ) - x| ≤ δ * exp a) (hy : y ∈ S) :
    (1 - 4*δ) * refZ x ≤ refZ (z y) ∧ refZ (z y) ≤ (1 + 4*δ) * refZ x := by
  have hx := halo_lower hsmall ((shift_zone hz hxy).2 hy)
  have hz' := halo_lower hsmall ((shift_zone hz (x := z y)
    (by rw [abs_sub_comm]; exact hz.close y)).2 hy)
  have ht := (abs_sub_le (z y:ℝ) y x).trans (add_le_add (hz.close y) hxy)
  have hx0 := (show 0 < exp a / 2 by positivity).trans_le hx
  have hz0 := (show 0 < exp a / 2 by positivity).trans_le hz'
  have hq : 1 ≤ 1 + 4*δ := by linarith
  constructor
  · have h : refZ x ≤ (1+4*δ) * refZ (z y) := by
      apply ref_ratio hz0 hx0 hq
      linarith only [(abs_sub_le_iff.mp ht).1, mul_le_mul_of_nonneg_left hx hδ.le]
    refine (mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - 4*δ by linarith)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (refZ_pos _).le (by nlinarith [sq_nonneg δ])
  · apply ref_ratio hx0 hz0 hq
    linarith only [(abs_sub_le_iff.mp ht).2, mul_le_mul_of_nonneg_left hz' hδ.le]

private lemma rate_comparison (hab : a ≤ b) (hδ : 0 < δ) (hsmall : δ ≤ 1/1000)
    (hnear : (1-δ)*b ≤ a) (hd : 0 < d) (hf : 0 < f) (hz : Zone a δ z S) (hw : Zone b δ w T)
    {x y : ℤ} (hxy : |(y:ℝ) - x| ≤ δ * exp a) (hnxy : |((n-y:ℤ):ℝ) - (n-x:ℤ)| ≤ δ * exp b)
    (hy : y ∈ cells n S T) :
    (1-10*δ)*b * weight n x ≤ d*f * (rate a d (z y) * rate b f (w (n-y))) ∧
    d*f * (rate a d (z y) * rate b f (w (n-y))) ≤ (1+10*δ)*b * weight n x := by
  obtain ⟨ha, hb⟩ := mem_cells.mp hy
  obtain ⟨hla, hua⟩ := rounded_ref hδ hsmall hz hxy ha
  obtain ⟨hlb, hub⟩ := rounded_ref hδ hsmall hw hnxy hb
  have hs := sqrt_le_sqrt (Nat.cast_le.mpr hab : (a:ℝ) ≤ b)
  have hsl : (1-δ) * b ≤ √(a:ℝ) * √(b:ℝ) := by
    apply hnear.trans
    simpa only [mul_self_sqrt (Nat.cast_nonneg _)] using
      mul_le_mul_of_nonneg_left hs (sqrt_nonneg (a:ℝ))
  have hsu : √(a:ℝ) * √(b:ℝ) ≤ b := by
    simpa only [mul_self_sqrt (Nat.cast_nonneg _)] using
      mul_le_mul_of_nonneg_right hs (sqrt_nonneg (b:ℝ))
  have hl : 1-10*δ ≤ (1-δ)*(1-4*δ)^2 := by
    calc
      _ ≤ (1-δ)*(1-8*δ) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hu : (1+4*δ)^2 ≤ 1+10*δ := by nlinarith
  have hx := (refZ_pos x).le
  have hnx := (refZ_pos (n-x)).le
  have hs' : 0 ≤ 1-4*δ := by linarith
  rw [rate, rate, div_mul_div_comm, mul_div_cancel₀ _ (mul_pos hd hf).ne',
    mul_mul_mul_comm (√(a:ℝ)) (refZ (z y)), weight]
  constructor
  · calc
      _ ≤ (1-δ)*(1-4*δ)^2*b * (refZ x * refZ (n-x)) := by gcongr
      _ = (1-δ)*b * (((1-4*δ)*refZ x) * ((1-4*δ)*refZ (n-x))) := by ring
      _ ≤ _ := mul_le_mul hsl (mul_le_mul hla hlb (by positivity) (refZ_pos _).le)
        (by positivity) (by positivity)
  · calc
      _ ≤ (b:ℝ) * (((1+4*δ)*refZ x) * ((1+4*δ)*refZ (n-x))) :=
        mul_le_mul hsu (mul_le_mul hua hub (refZ_pos _).le (by positivity))
          (mul_nonneg (refZ_pos _).le (refZ_pos _).le) (by positivity)
      _ = (1+4*δ)^2*b * (refZ x * refZ (n-x)) := by ring
      _ ≤ _ := by gcongr

/-! The two injections for a fixed shift, followed by averaging over the period. -/

open scoped Classical in
private def picked (E : ℤ → Prop) (C : Finset ℤ) (i : ℕ) : Finset ℤ :=
  C.filter fun x ↦ E (x + i)

open scoped Classical in
private def raw (a b : ℕ) (n : ℤ) (S T : Finset ℤ) (E : ℤ → Prop)
    (z w : ℤ → ℤ) (d f : ℝ) : ℝ :=
  ∑ y ∈ (cells n S T).filter E, rate a d (z y) * rate b f (w (n-y))

private lemma sum_bound_by_image {C D : Finset ℤ} {F G : ℤ → ℝ}
    (φ : ℤ → ℤ) (hinj : Function.Injective φ)
    (h : ∀ x ∈ C, φ x ∈ D ∧ F x ≤ G (φ x)) (hg : ∀ y, 0 ≤ G y) :
    ∑ x ∈ C, F x ≤ ∑ y ∈ D, G y := by
  calc
    _ ≤ ∑ x ∈ C, G (φ x) := sum_le_sum fun x hx ↦ (h x hx).2
    _ = ∑ y ∈ C.image φ, G y := (sum_image hinj.injOn).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ ↦ hg y)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (h x hx).1

private lemma shift_sums (n : ℤ) (E : ℤ → Prop) (hab : a ≤ b) (hδ : 0 < δ)
    (hsmall : δ ≤ 1/1000) (hnear : (1-δ)*b ≤ a) (hd : 0 < d) (hf : 0 < f)
    (hz : Zone a δ z S) (hw : Zone b δ w T) {i : ℕ} (hi : (i:ℝ) ≤ δ * exp a) :
    (1-10*δ)*b * mass n (picked E (band a b n (-3*δ)) i) ≤ d*f * raw a b n S T E z w d f ∧
    d*f * raw a b n S T E z w d f ≤ (1+10*δ)*b * mass n (picked E (band a b n (3*δ)) i) := by
  classical
  have hs (x y : ℤ) (he : y = x + i) :
      (x ∈ band a b n (-3*δ) → y ∈ cells n S T) ∧
      (y ∈ cells n S T → x ∈ band a b n (3*δ) ∧
        (1-10*δ)*b * weight n x ≤ d*f * (rate a d (z y) * rate b f (w (n-y))) ∧
        d*f * (rate a d (z y) * rate b f (w (n-y))) ≤ (1+10*δ)*b * weight n x) := by
    have hxy : |(y:ℝ) - x| ≤ δ * exp a := by
      rw [he, Int.cast_add, Int.cast_natCast, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hi
    have hnxy : |((n-y:ℤ):ℝ) - (n-x:ℤ)| ≤ δ * exp b := by
      rw [Int.cast_sub, Int.cast_sub, sub_sub_sub_cancel_left, abs_sub_comm]
      exact hxy.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (Nat.cast_le.mpr hab)) hδ.le)
    obtain ⟨hza, hzb⟩ := shift_zone hz hxy
    obtain ⟨hwa, hwb⟩ := shift_zone hw hnxy
    constructor
    · intro hx
      obtain ⟨ha, hb⟩ := mem_cells.mp hx
      exact mem_cells.mpr ⟨hza ha, hwa hb⟩
    · intro hy
      obtain ⟨ha, hb⟩ := mem_cells.mp hy
      exact ⟨mem_cells.mpr ⟨hzb ha, hwb hb⟩,
        rate_comparison hab hδ hsmall hnear hd hf hz hw hxy hnxy hy⟩
  simp only [mass, raw, Finset.mul_sum]
  constructor
  · refine sum_bound_by_image (fun x ↦ x + i) (fun _ _ h ↦ add_right_cancel h) ?_ ?_
    · intro x hx
      obtain ⟨hx, hE⟩ := mem_filter.mp hx
      obtain ⟨h₁, h₂⟩ := hs x (x+i) rfl
      have hy := h₁ hx
      exact ⟨mem_filter.mpr ⟨hy, hE⟩, (h₂ hy).2.1⟩
    · intro y
      have := refZ_pos (z y)
      have := refZ_pos (w (n-y))
      unfold rate
      positivity
  · refine sum_bound_by_image (fun y ↦ y - i) (fun _ _ h ↦ sub_left_inj.mp h) ?_ ?_
    · intro y hy
      obtain ⟨hy, hE⟩ := mem_filter.mp hy
      obtain ⟨hx, _, hle⟩ := (hs (y-i) y (sub_add_cancel _ _).symm).2 hy
      exact ⟨mem_filter.mpr ⟨hx, by simpa using hE⟩, hle⟩
    · intro x
      exact mul_nonneg (by positivity) (weight_nonneg n x)

private lemma mass_period (n : ℤ) (C : Finset ℤ)
    (hc : ∀ x : ℤ, (pcount P E x : ℝ) ∈ Set.Icc ((1-δ)*P*d*f) ((1+δ)*P*d*f)) :
    (1-δ)*P*d*f * mass n C ≤ ∑ i ∈ range P, mass n (picked E C i) ∧
    ∑ i ∈ range P, mass n (picked E C i) ≤ (1+δ)*P*d*f * mass n C := by
  have hswap : ∑ i ∈ range P, mass n (picked E C i) =
      ∑ x ∈ C, (pcount P E x : ℝ) * weight n x := by
    simp only [mass, picked, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp [pcount, filter_image, card_image_of_injective _ Nat.cast_injective]
  rw [hswap, mass, Finset.mul_sum, Finset.mul_sum]
  exact ⟨sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hc x).1 (weight_nonneg n x),
    sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hc x).2 (weight_nonneg n x)⟩

private lemma average {l u R : ℝ} {L U : Finset ℤ} (hP : 0 < P) (hd : 0 < d) (hf : 0 < f)
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hc : ∀ x : ℤ, (pcount P E x : ℝ) ∈ Set.Icc ((1-δ)*P*d*f) ((1+δ)*P*d*f))
    (hs : ∀ i ∈ range P, l * mass n (picked E L i) ≤ d*f * R ∧
      d*f * R ≤ u * mass n (picked E U i)) :
    (1-δ)*l * mass n L ≤ R ∧ R ≤ (1+δ)*u * mass n U := by
  have hp : 0 < (P:ℝ)*d*f := by positivity
  have hsum : ∑ _i ∈ range P, d*f * R = (P:ℝ)*d*f * R := by
    rw [sum_const, nsmul_eq_mul, card_range]; ring
  constructor
  · apply le_of_mul_le_mul_left _ hp
    calc
      _ = l * ((1-δ)*P*d*f * mass n L) := by ring
      _ ≤ l * ∑ i ∈ range P, mass n (picked E L i) :=
        mul_le_mul_of_nonneg_left (mass_period n L hc).1 hl
      _ = ∑ i ∈ range P, l * mass n (picked E L i) := Finset.mul_sum ..
      _ ≤ ∑ _i ∈ range P, d*f * R := sum_le_sum fun i hi ↦ (hs i hi).1
      _ = _ := hsum
  · apply le_of_mul_le_mul_left _ hp
    calc
      _ = ∑ _i ∈ range P, d*f * R := hsum.symm
      _ ≤ ∑ i ∈ range P, u * mass n (picked E U i) := sum_le_sum fun i hi ↦ (hs i hi).2
      _ = u * ∑ i ∈ range P, mass n (picked E U i) := (Finset.mul_sum ..).symm
      _ ≤ u * ((1+δ)*P*d*f * mass n U) := mul_le_mul_of_nonneg_left (mass_period n U hc).2 hu
      _ = _ := by ring

/-- Combine the relative errors on the two halo masses with the absolute
error from the region between them. -/
private lemma final_error {R L M U B O : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/1000)
    (hb : 0 ≤ B) (ho : 0 ≤ O) (ho' : O ≤ 2) (hL : 0 ≤ L) (hlm : L ≤ M) (hmu : M ≤ U)
    (h40 : U ≤ 40) (h80 : U-L ≤ 80*√δ)
    (havg : (1-δ)*((1-10*δ)*B)*L ≤ R ∧ R ≤ (1+δ)*((1+10*δ)*B)*U) :
    |O*R - B*(O*M)| ≤ 10000*√δ*B := by
  have hU := hL.trans (hlm.trans hmu)
  have hds : δ ≤ √δ := le_sqrt_of_sq_le (by nlinarith)
  have hrL : (1-20*δ)*B*L ≤ R := by
    calc
      _ ≤ (1-δ)*(1-10*δ)*B*L := by gcongr; nlinarith
      _ = (1-δ)*((1-10*δ)*B)*L := by ring
      _ ≤ _ := havg.1
  have hrU : R ≤ (1+20*δ)*B*U := by
    calc
      _ ≤ (1+δ)*((1+10*δ)*B)*U := havg.2
      _ = (1+δ)*(1+10*δ)*B*U := by ring
      _ ≤ _ := by gcongr; nlinarith
  have herr : |R - B*M| ≤ 880*√δ*B := by
    apply abs_sub_le_iff.mpr
    constructor
    · have he := mul_le_mul (mul_le_mul_of_nonneg_right hds hb) h40 hU (by positivity)
      have hs := mul_le_mul_of_nonneg_right ((sub_le_sub_left hlm U).trans h80) hb
      linarith only [hrU, he, hs]
    · have he := mul_le_mul (mul_le_mul_of_nonneg_right hds hb)
        (hlm.trans (hmu.trans h40)) hL (by positivity)
      have hs := mul_le_mul_of_nonneg_right ((sub_le_sub_right hmu L).trans h80) hb
      linarith only [hrL, he, hs]
  rw [show O*R - B*(O*M) = O*(R-B*M) by ring, abs_mul, abs_of_nonneg ho]
  calc
    _ ≤ 2 * (880*√δ*B) := mul_le_mul ho' herr (abs_nonneg _) (by norm_num)
    _ ≤ _ := by linarith only [show 0 ≤ √δ*B by positivity]

theorem near_approx : NearApprox' := by
  intro a b P n S T E z w d f δ hab hP hPδ hδ hsmall hnear hd hf hz hw hc
  have hscale : 1 ≤ δ * exp a := (show (1:ℝ) ≤ P by exact_mod_cast hP).trans hPδ
  obtain ⟨h40, h80⟩ := mass_bounds n hab hδ hsmall hscale
  have hs (i : ℕ) (hi : i ∈ range P) := shift_sums n E hab hδ hsmall hnear hd hf hz hw
    ((Nat.cast_le.mpr (mem_range.mp hi).le).trans hPδ)
  have hl : 0 ≤ (1-10*δ)*b := mul_nonneg (by linarith) (Nat.cast_nonneg b)
  have hu : 0 ≤ (1+10*δ)*b := by positivity
  have havg := average hP hd hf hl hu hc hs
  have ho : (ords a b : ℝ) ≤ 2 := by unfold ords; split <;> norm_num
  have hm : ideal a b n = (ords a b : ℝ) * mass n (band a b n 0) := by
    simp [ideal, mass, band, weight]
  rw [hm]
  refine final_error hδ hsmall (Nat.cast_nonneg b) (Nat.cast_nonneg _) ho ?_ ?_ ?_ h40 h80 havg
  · exact sum_nonneg fun x _ ↦ weight_nonneg n x
  · exact mass_mono (band_mono (by linarith))
  · exact mass_mono (band_mono (by linarith))

end
end Erdos66
