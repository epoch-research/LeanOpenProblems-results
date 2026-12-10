import Submission.GainObstruction32

/-!
# Detecting a finite obstruction in stationary marked cells
-/

open MeasureTheory Set Finset

noncomputable section
open Classical
namespace Erdos101.TerminalCells

abbrev Site := ℤ × ℤ
abbrev Plane := ℝ × ℝ

def square (n : ℕ) : Finset Site := Finset.Ico 0 (n : ℤ) ×ˢ Finset.Ico 0 (n : ℤ)

@[simp] theorem card_square (n : ℕ) : (square n).card = n ^ 2 := by
  simp [square, Int.card_Ico, sq]

variable {Ω ι : Type*}

def hits (T : Site → Ω → Ω) (A : Set Ω) (n : ℕ) (x : Ω) : Finset Site :=
  (square n).filter (fun z => T z x ∈ A)

theorem card_hits_le (T : Site → Ω → Ω) (A : Set Ω) (n : ℕ) (x : Ω) :
    (hits T A n x).card ≤ n^2 := (Finset.card_le_card (filter_subset ..)).trans_eq (card_square n)

theorem card_hits_sum (T : Site → Ω → Ω) (A : Set Ω) (n : ℕ) (x : Ω) :
    ((hits T A n x).card : ℝ) = ∑ z ∈ square n, ((T z ⁻¹' A).indicator 1 x : ℝ) := by
  classical
  simp only [hits, Set.indicator_apply, Set.mem_preimage, Pi.one_apply, sum_boole]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_card_hits (T : Site → Ω → Ω) (hp : ∀ z, MeasurePreserving (T z) μ μ)
    {A : Set Ω} (ha : MeasurableSet A) (n : ℕ) : Integrable (fun x => ((hits T A n x).card : ℝ)) μ := by
  simp_rw [card_hits_sum]
  exact integrable_finsetSum _ (fun z _ => (integrable_const (1 : ℝ)).indicator ((hp z).measurable ha))

theorem integral_card_hits (T : Site → Ω → Ω) (hp : ∀ z, MeasurePreserving (T z) μ μ)
    {A : Set Ω} (ha : MeasurableSet A) (n : ℕ) :
    ∫ x, ((hits T A n x).card : ℝ) ∂μ = (n : ℝ)^2 * μ.real A := by
  simp_rw [card_hits_sum]
  rw [integral_finsetSum (f := fun z => (T z ⁻¹' A).indicator (1 : Ω → ℝ)) _
    (fun z _ => (integrable_const (1 : ℝ)).indicator ((hp z).measurable ha))]
  simp only [integral_indicator_one ((hp _).measurable ha), measureReal_def,
    (hp _).measure_preimage ha.nullMeasurableSet, sum_const, card_square, nsmul_eq_mul, Nat.cast_pow]

theorem exists_dense_boxes (T : Site → Ω → Ω) (hp : ∀ z, MeasurePreserving (T z) μ μ)
    {A : Set Ω} (ha : MeasurableSet A) (hpos : μ A ≠ 0) (load : ℕ → Ω → ℝ)
    (hload : ∀ n > 0, Integrable (load n) μ) (h0 : ∀ n > 0, ∀ᵐ x ∂μ, 0 ≤ load n x)
    {M : ℝ} (hM : 0 < M) (hmean : ∀ n > 0, ∫ x, load n x ∂μ ≤ M * n)
    {P : ℕ → Ω → Prop} (hP : ∀ n > 0, ∀ᵐ x ∂μ, P n x) :
    ∃ C D : ℕ, ∀ n > 0, ∃ x, P n x ∧ load n x ≤ (C : ℝ)*n ∧ n^2 ≤ D*(hits T A n x).card := by
  let p := μ.real A
  have hp0 : 0 < p := ENNReal.toReal_pos hpos (measure_ne_top μ A)
  let l := p / (2*M)
  have hl : 0 < l := div_pos hp0 (by positivity)
  have hlM : l * M = p / 2 := by dsimp [l]; field_simp
  obtain ⟨C,hC⟩ := exists_nat_gt (1/l)
  obtain ⟨D,hD⟩ := exists_nat_gt (2/p)
  refine ⟨C,D,fun n hn => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let f (x : Ω) := ((hits T A n x).card:ℝ) - (l*n)*load n x
  have hf : Integrable f μ := (integrable_card_hits T hp ha n).sub ((hload n hn).const_mul _)
  have hnull := ae_iff.mp ((hP n hn).and (h0 n hn))
  obtain ⟨x,hx,hfx⟩ := exists_notMem_null_integral_le hf hnull
  have hx' : P n x ∧ 0 ≤ load n x := not_not.mp hx
  change (∫ y, ((hits T A n y).card:ℝ) - (l*n)*load n y ∂μ) ≤ _ at hfx
  rw [integral_sub (integrable_card_hits T hp ha n) ((hload n hn).const_mul _),
    integral_card_hits T hp ha, integral_const_mul] at hfx
  dsimp only [f] at hfx
  have hbudget := mul_le_mul_of_nonneg_left (hmean n hn) (show 0 ≤ l*n by positivity)
  change _ * p - _ ≤ _ at hfx
  have hmid : p/2 * n^2 ≤ ((hits T A n x).card:ℝ) - (l*n)*load n x := by
    nlinarith [congrArg (fun (t:ℝ) => (n:ℝ)^2*t) hlM]
  have hsize : ((hits T A n x).card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast card_hits_le T A n x
  have hlc := (div_lt_iff₀ hl).mp hC
  have hpd := (div_lt_iff₀ hp0).mp hD
  refine ⟨x,hx'.1,?_,?_⟩
  · apply le_of_not_gt; intro hbad
    have h1 := mul_lt_mul_of_pos_left hbad (show 0 < l*n by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hlc.le (sq_nonneg (n:ℝ)),
      mul_nonneg (le_of_lt hp0) (sq_nonneg (n:ℝ))]
  · have htotal : p/2*n^2 ≤ ((hits T A n x).card:ℝ) := by
      linarith [mul_nonneg (show 0 ≤ l*n by positivity) hx'.2]
    have h : (n:ℝ)^2 ≤ (D:ℝ) * ((hits T A n x).card:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left htotal (show 0 ≤ (D:ℝ) by positivity),
        mul_le_mul_of_nonneg_right hpd.le (sq_nonneg (n:ℝ))]
    exact_mod_cast h

structure Roster (Ω ι : Type*) where
  T : Site → Ω → Ω
  parent : Site → Ω → ι ≃ ι
  active : Ω → ι → Prop
  m : Ω → ι → ℝ
  b : Ω → ι → ℝ
  unit : Ω → Finset ι
  slopeBound : ℕ

namespace Roster
variable (L : Roster Ω ι)

structure Valid (x : Ω) : Prop where
  active_shift : ∀ z i, L.active (L.T z x) i ↔ L.active x (L.parent z x i)
  slope_shift : ∀ z i, L.active (L.T z x) i → L.m (L.T z x) i = L.m x (L.parent z x i)
  intercept_shift : ∀ z i, L.active (L.T z x) i → L.b (L.T z x) i =
    L.b x (L.parent z x i) + L.m x (L.parent z x i)*z.1 - z.2
  mem_unit : ∀ z i, i ∈ L.unit (L.T z x) ↔ L.active (L.T z x) i ∧ |L.b (L.T z x) i| ≤ 1
  bounded : ∀ i, L.active x i → |L.m x i| ≤ L.slopeBound

def strips (n : ℕ) : Finset ℤ :=
  let r : ℕ := (L.slopeBound+1)*n
  Finset.Icc (-(r:ℤ)) r

omit [MeasurableSpace Ω] in
@[simp] theorem card_strips (n : ℕ) : (L.strips n).card = 2*((L.slopeBound+1)*n)+1 := by
  simp only [strips, Int.card_Icc, sub_neg_eq_add]
  omega

def cover (n : ℕ) (x : Ω) : Finset ι :=
  (L.strips n).biUnion (fun j => (L.unit (L.T (0,j) x)).map (L.parent (0,j) x).toEmbedding)

def load (n : ℕ) (x : Ω) : ℝ := ∑ j ∈ L.strips n, ((L.unit (L.T (0,j) x)).card : ℝ)

omit [MeasurableSpace Ω] in
theorem card_cover_le (n : ℕ) (x : Ω) : ((L.cover n x).card : ℝ) ≤ L.load n x := by
  dsimp [cover, load]
  exact_mod_cast (show _ ≤ _ by
    simpa only [card_map] using Finset.card_biUnion_le (s := L.strips n)
      (t := fun j => (L.unit (L.T (0,j) x)).map (L.parent (0,j) x).toEmbedding))

omit [MeasurableSpace Ω] in
theorem active_of_mem_cover {n : ℕ} {x : Ω} (hx : L.Valid x) {i : ι} (hi : i ∈ L.cover n x) :
    L.active x i := by
  obtain ⟨j,_,hh⟩ := mem_biUnion.mp hi
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hh
  exact (hx.active_shift _ _).mp (((hx.mem_unit (0,j) a).mp ha).1)

omit [MeasurableSpace Ω] in
theorem mem_cover_of_intercept {n : ℕ} {x : Ω} (hx : L.Valid x) {i : ι} (hi : L.active x i)
    (hb : |L.b x i| ≤ ((L.slopeBound+1)*n : ℕ)) : i ∈ L.cover n x := by
  let r := (L.slopeBound+1)*n
  let j := ⌊L.b x i⌋
  let a := (L.parent (0,j) x).symm i
  have he : L.parent (0,j) x a = i := Equiv.apply_symm_apply ..
  have ha : L.active (L.T (0,j) x) a := (hx.active_shift _ a).mpr (he ▸ hi)
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  have hj : j ∈ L.strips n := by
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr; push_cast; exact_mod_cast hb₁
    · exact (Int.floor_le_floor hb₂).trans (by rw [Int.floor_natCast])
  refine mem_biUnion.mpr ⟨j,hj,mem_map.mpr ⟨a,(hx.mem_unit _ _).mpr ⟨ha,?_⟩,he⟩⟩
  rw [hx.intercept_shift _ _ ha]
  simp only [he, Int.cast_zero, mul_zero, add_zero]
  exact abs_le.mpr ⟨by linarith [Int.floor_le (L.b x i)], by linarith [Int.lt_floor_add_one (L.b x i)]⟩

omit [IsProbabilityMeasure μ] in
private theorem integral_comp_of_mp {f : Ω → ℝ} (hf : Integrable f μ) {S : Ω → Ω}
    (hs : MeasurePreserving S μ μ) : ∫ x, f (S x) ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_map hs.measurable.aemeasurable (hs.map_eq.symm ▸ hf.aestronglyMeasurable), hs.map_eq]

omit [IsProbabilityMeasure μ] in
theorem load_integrable (hp : ∀ z, MeasurePreserving (L.T z) μ μ)
    (hi : Integrable (fun x => ((L.unit x).card:ℝ)) μ) (n : ℕ) : Integrable (L.load n) μ :=
  integrable_finsetSum _ fun j _ => (hp (0,j)).integrable_comp_of_integrable hi

omit [MeasurableSpace Ω] in
theorem load_nonneg (n : ℕ) (x : Ω) : 0 ≤ L.load n x := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg' _

omit [IsProbabilityMeasure μ] in
/-- O(n) expected load, solely from the first moment of the unit-width intercept strip. -/
theorem linear_load (hp : ∀ z, MeasurePreserving (L.T z) μ μ)
    (hi : Integrable (fun x => ((L.unit x).card:ℝ)) μ) :
    ∃ M : ℝ, 0 < M ∧ ∀ n > 0, ∫ x, L.load n x ∂μ ≤ M*n := by
  let u : ℝ := ∫ x, ((L.unit x).card:ℝ) ∂μ
  have hu : 0 ≤ u := integral_nonneg fun _ => Nat.cast_nonneg' _
  refine ⟨(2*((L.slopeBound:ℝ)+1)+1)*u+1, by positivity, fun n hn => ?_⟩
  simp_rw [load]
  rw [integral_finsetSum (f := fun j x => ((L.unit (L.T (0,j) x)).card:ℝ)) _
    (fun j _ => (hp (0,j)).integrable_comp_of_integrable hi)]
  simp_rw [integral_comp_of_mp hi (hp _), sum_const, card_strips, nsmul_eq_mul]
  push_cast
  change _ * u ≤ _
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') hu]

def site (p : Plane) : Site := (⌊p.1⌋,⌊p.2⌋)

def on (x : Ω) (i : ι) (p : Plane) : Prop := p.2 = L.m x i * p.1 + L.b x i

def meet (x : Ω) (i j : ι) : Plane :=
  let t := (L.b x j-L.b x i) / (L.m x i-L.m x j)
  (t,L.m x i*t+L.b x i)

omit [MeasurableSpace Ω] in
theorem eq_meet_of_on {x : Ω} {i j : ι} {p : Plane} (hij : L.m x i ≠ L.m x j)
    (hi : L.on x i p) (hj : L.on x j p) : p = L.meet x i j := by
  have he : p.1 = (L.b x j-L.b x i)/(L.m x i-L.m x j) := by
    apply (eq_div_iff (sub_ne_zero.mpr hij)).mpr
    dsimp [on] at hi hj
    linarith only [hi,hj]
  exact Prod.ext he (by change p.2 = L.m x i * _ + _; rw [← he]; exact hi)

structure Triple (x : Ω) (z : Site) (i j k : ι) : Prop where
  left : L.active x i
  right : L.active x j
  out : L.active x k
  transverse : L.m x i ≠ L.m x j
  common : ∃ p : Plane, site p = z ∧ L.on x i p ∧ L.on x j p ∧ L.on x k p

omit [MeasurableSpace Ω] in
theorem Triple.parent {x : Ω} (hx : L.Valid x) {z : Site} {i j k : ι}
    (h : L.Triple (L.T z x) 0 i j k) :
    L.Triple x z (L.parent z x i) (L.parent z x j) (L.parent z x k) := by
  obtain ⟨p,hp,Hi,Hj,Hk⟩ := h.common
  let q : Plane := (p.1+z.1,p.2+z.2)
  have hq : site q = z := by
    have hp₁ := congrArg Prod.fst hp
    have hp₂ := congrArg Prod.snd hp
    change ⌊p.1⌋ = 0 at hp₁
    change ⌊p.2⌋ = 0 at hp₂
    simp [site,q,Int.floor_add_intCast,hp₁,hp₂]
  have HH (a : ι) (ha : L.active (L.T z x) a) (h₁ : L.on (L.T z x) a p) :
      L.on x (L.parent z x a) q := by
    dsimp [on] at h₁ ⊢
    rw [hx.slope_shift _ _ ha,hx.intercept_shift _ _ ha] at h₁
    dsimp [q]; linarith only [h₁]
  refine ⟨(hx.active_shift _ _).mp h.left,(hx.active_shift _ _).mp h.right,
    (hx.active_shift _ _).mp h.out, ?_,q,hq,HH _ h.left Hi,HH _ h.right Hj,HH _ h.out Hk⟩
  simpa only [← hx.slope_shift _ _ h.left,← hx.slope_shift _ _ h.right] using h.transverse

omit [MeasurableSpace Ω] in
theorem Triple.site_eq {x : Ω} {z z' : Site} {i j k i' j' k' : ι}
    (h : L.Triple x z i j k) (h' : L.Triple x z' i' j' k') (hp : (i,j) = (i',j')) : z = z' := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  obtain ⟨p,hz,hi,hj,_⟩ := h.common
  obtain ⟨p',hz',hi',hj',_⟩ := h'.common
  rw [L.eq_meet_of_on h.transverse hi hj] at hz
  rw [L.eq_meet_of_on h'.transverse hi' hj'] at hz'
  exact hz.symm.trans hz'

omit [MeasurableSpace Ω] in
theorem Triple.in_cover {x : Ω} (hx : L.Valid x) {n : ℕ} {z : Site} (hz : z ∈ square n)
    {i j k : ι} (h : L.Triple x z i j k) : i ∈ L.cover n x ∧ j ∈ L.cover n x ∧ k ∈ L.cover n x := by
  obtain ⟨p,hz',hi,hj,hk⟩ := h.common
  have hz₁ := Finset.mem_Ico.mp (mem_product.mp hz).1
  have hz₂ := Finset.mem_Ico.mp (mem_product.mp hz).2
  have h₁ : ⌊p.1⌋ = z.1 := congrArg Prod.fst hz'
  have h₂ : ⌊p.2⌋ = z.2 := congrArg Prod.snd hz'
  have hpos₁ : 0 ≤ p.1 := by simpa using (Int.le_floor.mp (h₁ ▸ hz₁.1) : ((0:ℤ):ℝ) ≤ p.1)
  have hpos₂ : 0 ≤ p.2 := by simpa using (Int.le_floor.mp (h₂ ▸ hz₂.1) : ((0:ℤ):ℝ) ≤ p.2)
  have hlt₁ : p.1 < (n:ℝ) := by simpa using (Int.floor_lt.mp (h₁ ▸ hz₁.2) : p.1 < ((n:ℤ):ℝ))
  have hlt₂ : p.2 < (n:ℝ) := by simpa using (Int.floor_lt.mp (h₂ ▸ hz₂.2) : p.2 < ((n:ℤ):ℝ))
  have H (a : ι) (ha : L.active x a) (ha' : L.on x a p) : a ∈ L.cover n x := by
    apply L.mem_cover_of_intercept hx ha
    have hbb : L.b x a = p.2 - L.m x a * p.1 := by dsimp [on] at ha'; linarith only [ha']
    rw [hbb]; push_cast
    calc |p.2 - L.m x a*p.1| ≤ |p.2| + |L.m x a*p.1| := abs_sub ..
      _ ≤ (n:ℝ) + L.slopeBound * n := by
        rw [abs_mul,abs_of_nonneg hpos₁,abs_of_nonneg hpos₂]
        exact add_le_add hlt₂.le (mul_le_mul (hx.bounded a ha) hlt₁.le hpos₁ (Nat.cast_nonneg' _))
      _ = _ := by ring
  exact ⟨H i h.left hi,H j h.right hj,H k h.out hk⟩

section Gains
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

def event (w : Ω → ι → V) (a b : K) : Set Ω :=
  {x | ∃ i j k, L.Triple x 0 i j k ∧ w x k = a • w x i + b • w x j}

set_option maxHeartbeats 2000000 in
/-- For a fixed coefficient pair, relations transported back to the original chart only
need have coefficients in two given finite menus. No bound on any coordinates is used. -/
theorem no_event_of_menu [Nonempty ι] (hp : ∀ z, MeasurePreserving (L.T z) μ μ)
    (hi : Integrable (fun x => ((L.unit x).card:ℝ)) μ) (hv : ∀ᵐ x ∂μ, L.Valid x)
    (w : Ω → ι → V) {r : ℕ} (hc : ∀ᵐ x ∂μ, ∀ I : Finset ι,
      (∀ i ∈ I, L.active x i) → InjOn (w x) ↑I ∧ Erdos101.GainObstruction.ProjectiveCap K r I (w x))
    (a b : K) (A B : Finset K) (hA : 0 ∉ A) (hB : 0 ∉ B) {U : Set Ω} (hU : MeasurableSet U)
    (htr : ∀ z, ∀ᵐ x ∂μ, L.T z x ∈ U → ∃ i j k, L.Triple (L.T z x) 0 i j k ∧
      w (L.T z x) k = a • w (L.T z x) i + b • w (L.T z x) j ∧
      ∃ a' ∈ A, ∃ b' ∈ B, w x (L.parent z x k) = a' • w x (L.parent z x i) + b' • w x (L.parent z x j)) :
    μ U = 0 := by
  by_contra hpos
  obtain ⟨M,hM,hmean⟩ := L.linear_load hp hi
  have hgood := (hv.and hc).and (ae_all_iff.mpr htr)
  obtain ⟨C,D,hbox⟩ := exists_dense_boxes L.T hp hU hpos L.load
    (fun n _ => L.load_integrable hp hi n) (fun n _ => Filter.Eventually.of_forall (L.load_nonneg n))
    hM hmean (fun _ _ => hgood)
  let n := Erdos101.GainObstruction.gainBound C D r A.card B.card + 1
  obtain ⟨x,⟨⟨hx,hcx⟩,htrx⟩,hload,hcount⟩ := hbox n (Nat.succ_pos _)
  let E := hits L.T U n x
  have he (z) (hz : z ∈ E) := htrx z (mem_filter.mp hz).2
  classical
  choose! f g h ht _h0 hgain using he
  let old (s : Site → ι) (z : Site) := L.parent z x (s z)
  have HH z (hz : z ∈ E) : L.Triple x z (old f z) (old g z) (old h z) := (ht z hz).parent L hx
  have hI := hcx (L.cover n x) (fun _ hi => L.active_of_mem_cover hx hi)
  have hh := Erdos101.GainObstruction.bound_of_projectiveCap (L.cover n x) (w x) E
    (old f) (old g) (old h) A B hI.1 hI.2 hA hB (fun z hz => (HH z hz).in_cover L hx (mem_filter.mp hz).1)
    (fun z hz z' hz' heq => (HH z hz).site_eq L (HH z' hz') heq) hgain
    (by exact_mod_cast (L.card_cover_le n x).trans hload) hcount
  exact Nat.not_succ_le_self _ hh

omit [CharZero K] in
/-- Borel root events can be tested on each countable choice of three labels.  The crossing
location is computed from the two transverse lines, so no projection of arbitrary Borel sets. -/
theorem measurableSet_event [Countable ι] (w : Ω → ι → V) (a b : K)
    (ha : ∀ i, MeasurableSet {x | L.active x i}) (hm : ∀ i, Measurable (L.m · i))
    (hb : ∀ i, Measurable (L.b · i))
    (hw : ∀ i j k, MeasurableSet {x | w x k = a • w x i + b • w x j}) :
    MeasurableSet (L.event w a b) := by
  have hmeet (i j : ι) : Measurable (fun x => L.meet x i j) := by unfold meet; fun_prop
  have msite : Measurable site := by unfold site; fun_prop
  have hOn (i j k : ι) : MeasurableSet {x | L.on x k (L.meet x i j)} := by
    have h₁ := (hmeet i j).fst
    have h₂ := (hmeet i j).snd
    exact measurableSet_eq_fun h₂ (((hm k).mul h₁).add (hb k))
  have htri (i j k : ι) : MeasurableSet {x | L.Triple x 0 i j k} := by
    let H : Set Ω := {x | L.active x i} ∩ {x | L.active x j} ∩ {x | L.active x k} ∩
      {x | L.m x i = L.m x j}ᶜ ∩ {x | site (L.meet x i j) = 0} ∩
      {x | L.on x i (L.meet x i j)} ∩ {x | L.on x j (L.meet x i j)} ∩ {x | L.on x k (L.meet x i j)}
    have hH : MeasurableSet H := (((((((ha i).inter (ha j)).inter (ha k)).inter
      (measurableSet_eq_fun (hm i) (hm j)).compl).inter
        (measurableSet_eq_fun (msite.comp (hmeet i j)) measurable_const)).inter (hOn i j i)).inter
          (hOn i j j)).inter (hOn i j k)
    suffices {x | L.Triple x 0 i j k} = H by rw [this]; exact hH
    ext x
    constructor
    · intro h
      change L.Triple x 0 i j k at h
      obtain ⟨p,hz,hi,hj,hk⟩ := h.common
      obtain rfl := L.eq_meet_of_on h.transverse hi hj
      exact ⟨⟨⟨⟨⟨⟨⟨h.left,h.right⟩,h.out⟩,h.transverse⟩,hz⟩,hi⟩,hj⟩,hk⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨hi,hj⟩,hk⟩,hs⟩,hz⟩,ei⟩,ej⟩,ek⟩
      exact ⟨hi,hj,hk,hs,_,hz,ei,ej,ek⟩
  have he : L.event w a b = ⋃ i, ⋃ j, ⋃ k, {x | L.Triple x 0 i j k} ∩
      {x | w x k = a • w x i + b • w x j} := by ext; simp [event]
  rw [he]; exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion
    fun k => (htri i j k).inter (hw i j k)

theorem no_triples [Nonempty ι] [Countable K] (hp : ∀ z, MeasurePreserving (L.T z) μ μ)
    (hi : Integrable (fun x => ((L.unit x).card:ℝ)) μ) (hv : ∀ᵐ x ∂μ, L.Valid x)
    (w : Ω → ι → V) {r : ℕ} (hc : ∀ᵐ x ∂μ, ∀ I : Finset ι,
      (∀ i ∈ I, L.active x i) → InjOn (w x) ↑I ∧ Erdos101.GainObstruction.ProjectiveCap K r I (w x))
    (hm : ∀ a b : Kˣ, MeasurableSet (L.event w (a:K) (b:K))) (S : Finset K) (hs : 0 ∉ S)
    (htr : ∀ z, ∀ᵐ x ∂μ, ∀ i j k, L.Triple (L.T z x) 0 i j k → ∀ a b : Kˣ,
      w (L.T z x) k = (a:K) • w (L.T z x) i + (b:K) • w (L.T z x) j →
      ∃ s ∈ S, ∃ t ∈ S, w x (L.parent z x k) = ((a:K)*s) • w x (L.parent z x i) +
        ((b:K)*t) • w x (L.parent z x j)) : μ (⋃ (a : Kˣ), ⋃ (b : Kˣ), L.event w (a:K) (b:K)) = 0 := by
  let : Countable Kˣ := Units.val_injective.countable
  apply measure_iUnion_null; intro a
  apply measure_iUnion_null; intro b
  let menu (k : Kˣ) := S.image (fun t => (k:K)*t)
  have hmenu (k : Kˣ) : 0 ∉ menu k := by
    rintro h; obtain ⟨t,ht,he⟩ := mem_image.mp h
    exact hs ((mul_eq_zero.mp he).resolve_left k.ne_zero ▸ ht)
  refine L.no_event_of_menu hp hi hv w hc (a:K) (b:K) (menu a) (menu b) (hmenu a) (hmenu b) (hm a b) ?_
  intro z
  filter_upwards [htr z] with x hx he
  obtain ⟨i,j,k,hh,heq⟩ := he
  obtain ⟨s,hs',t,ht,he'⟩ := hx i j k hh a b heq
  exact ⟨i,j,k,hh,heq,_,mem_image_of_mem _ hs',_,mem_image_of_mem _ ht,he'⟩

end Gains
end Roster
end Erdos101.TerminalCells
end
