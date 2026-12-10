import Submission.E22Palm.TimeWindows

/-!
# Endpoint stability of a bilateral physical window rate

A genuine finite rate of the two integer-based windows gives a linear blow-down on
real intervals. The proof uses additivity of the signed distribution function, monotonicity,
and the asymptotics of integer floors and ceilings. There is no simplicity/separation,
pointwise cell-size bound, spatial stationarity, or additional Palm law here.
-/

noncomputable section
open Filter Set
open scoped ENNReal Topology

namespace Erdos101.LinePalm

variable {X I : Type*} {t : X × I → ℝ} {w : X × I → ℝ≥0∞} {x : X} {r : ℝ}

/-- Monotonicity in the *set* of times, before applying `toReal`. -/
theorem intervalCount_mono {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    intervalCount t w c d x ≤ intervalCount t w a b x := by
  classical
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi : t (x,i) ∈ Ico c d
  · simp [hi, Ico_subset_Ico hac hdb hi]
  · simp [hi]

theorem intervalCount_of_ge {a b : ℝ} (hab : b ≤ a) : intervalCount t w a b x = 0 := by
  simp [intervalCount, Ico_eq_empty_of_le hab]

/-- Finiteness of every real bounded window follows from the integer cell finiteness
already built into `HasWindowRate`, including for uncountable weighted event rosters. -/
theorem intervalCount_ne_top (hf : ∀ d, cellCount t w d x ≠ ∞) (a b : ℝ) :
    intervalCount t w a b x ≠ ∞ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1-a) (max 1 b))
  have hA : 1 - (N : ℝ) ≤ a := by linarith [le_max_left (1-a) (max 1 b)]
  have hB : b ≤ (N : ℝ) := (le_max_right 1 b |>.trans (le_max_right (1-a) (max 1 b))).trans hN.le
  have h1 : 1 ≤ (N : ℝ) := (le_max_left 1 b |>.trans (le_max_right (1-a) (max 1 b))).trans hN.le
  have hp : intervalCount t w 0 N x ≠ ∞ := by
    rw [intervalCount_forward]; exact ENNReal.sum_ne_top.mpr fun _ _ => hf _
  have hn : intervalCount t w (1-N) 1 x ≠ ∞ := by
    rw [intervalCount_backward]; exact ENNReal.sum_ne_top.mpr fun _ _ => hf _
  apply ne_top_of_le_ne_top (b := intervalCount t w (1-N) N x) _ (intervalCount_mono hA hB)
  rw [intervalCount_split t w (b := 0) (by linarith) (by positivity)]
  exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hn (intervalCount_mono le_rfl zero_le_one),hp⟩

/-- Signed cumulative mass, based at zero. Counts downward with a minus sign left of zero. -/
def windowPrimitive (t : X × I → ℝ) (w : X × I → ℝ≥0∞) (x : X) (z : ℝ) : ℝ :=
  (intervalCount t w 0 z x).toReal - (intervalCount t w z 0 x).toReal

@[simp] theorem windowPrimitive_zero : windowPrimitive t w x 0 = 0 := sub_self _

theorem windowPrimitive_sub (hf : ∀ d, cellCount t w d x ≠ ∞) {a b : ℝ} (hab : a ≤ b) :
    windowPrimitive t w x b - windowPrimitive t w x a = (intervalCount t w a b x).toReal := by
  have hadd (c d e : ℝ) (hcd : c ≤ d) (hde : d ≤ e) :
      (intervalCount t w c e x).toReal =
      (intervalCount t w c d x).toReal + (intervalCount t w d e x).toReal := by
    rw [intervalCount_split t w hcd hde, ENNReal.toReal_add (intervalCount_ne_top hf c d) (intervalCount_ne_top hf d e)]
  simp only [windowPrimitive]
  rcases le_total 0 a with ha|ha
  · rw [intervalCount_of_ge (ha.trans hab), intervalCount_of_ge ha, ENNReal.toReal_zero, hadd 0 a b ha hab]
    ring
  · rcases le_total 0 b with hb|hb
    · rw [intervalCount_of_ge hb, intervalCount_of_ge ha, ENNReal.toReal_zero, hadd a 0 b ha hb]
      ring
    · rw [intervalCount_of_ge hb, intervalCount_of_ge (hab.trans hb), ENNReal.toReal_zero, hadd a b 0 hab hb]
      ring

theorem monotone_windowPrimitive (hf : ∀ d, cellCount t w d x ≠ ∞) : Monotone (windowPrimitive t w x) := by
  intro a b h
  exact sub_nonneg.mp ((windowPrimitive_sub hf h).symm ▸ ENNReal.toReal_nonneg)

/-- Interpolate averages of a monotone function from natural arguments to all real scales. -/
theorem tendsto_real_div_of_nat {F : ℝ → ℝ} (hm : Monotone F)
    (h : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 r)) :
    Tendsto (fun u : ℝ => F u / u) atTop (𝓝 r) := by
  have lim (g : ℝ → ℕ) (hg : Tendsto g atTop atTop)
      (hd : Tendsto (fun u => (g u : ℝ) / u) atTop (𝓝 1)) :
      Tendsto (fun u => F (g u) / u) atTop (𝓝 r) := by
    rw [← mul_one r]
    refine ((h.comp hg).mul hd).congr' ?_
    filter_upwards [hg.eventually (eventually_ne_atTop 0)] with u hu
    change F (g u) / (g u : ℝ) * ((g u : ℝ) / u) = F (g u) / u
    field_simp [Nat.cast_ne_zero.mpr hu]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lim Nat.floor tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop)
    (lim Nat.ceil tendsto_nat_ceil_atTop tendsto_nat_ceil_div_atTop)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact div_le_div_of_nonneg_right (hm (Nat.floor_le hu)) hu
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact div_le_div_of_nonneg_right (hm (Nat.le_ceil u)) hu

/-- Both continuous one-sided window densities. The exact offset `1` on the inverse-iterate
window is preserved: in particular no endpoint atom has been discarded or duplicated. -/
theorem windowPrimitive_rates (h : HasWindowRate t w x r) :
    Tendsto (fun z : ℝ => windowPrimitive t w x z / z) atTop (𝓝 r) ∧
    Tendsto (fun z : ℝ => (windowPrimitive t w x 1 - windowPrimitive t w x (1-z)) / z) atTop (𝓝 r) := by
  obtain ⟨hf,hp,hn⟩ := h
  have hm := monotone_windowPrimitive hf
  constructor
  · apply tendsto_real_div_of_nat hm
    exact hp.congr fun n => by rw [← windowPrimitive_sub hf (Nat.cast_nonneg n), windowPrimitive_zero, sub_zero]
  · apply tendsto_real_div_of_nat (fun a b hab => sub_le_sub_left (hm (sub_le_sub_left hab 1)) _)
    exact hn.congr fun n => by rw [windowPrimitive_sub hf (sub_le_self 1 (Nat.cast_nonneg n))]

/-- Positive affine changes of scale on a real primitive with a forward density. -/
private theorem tendsto_eval_pos {F : ℝ → ℝ} (hF : Tendsto (fun y => F y / y) atTop (𝓝 r))
    (a s : ℝ) (ha : 0 < a) :
    Tendsto (fun u : ℝ => F (a*u+s) / u) atTop (𝓝 (r*a)) := by
  have htop : Tendsto (fun u : ℝ => a*u+s) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)
  have he : Tendsto (fun u : ℝ => a + s/u) atTop (𝓝 a) := by
    simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := s)).div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))
  refine ((hF.comp htop).mul he).congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ),htop.eventually (eventually_ne_atTop 0)] with u hu hv
  change F (a*u+s)/(a*u+s)*(a+s/u) = F (a*u+s)/u
  field_simp

theorem windowPrimitive_affine (h : HasWindowRate t w x r) (a s : ℝ) :
    Tendsto (fun u : ℝ => windowPrimitive t w x (a*u+s) / u) atTop (𝓝 (r*a)) := by
  let F := windowPrimitive t w x
  change Tendsto (fun u : ℝ => F (a*u+s) / u) atTop (𝓝 (r*a))
  obtain ⟨hp,hm⟩ := windowPrimitive_rates h
  rcases lt_trichotomy 0 a with ha|rfl|ha
  · exact tendsto_eval_pos hp a s ha
  · simpa using (tendsto_const_nhds (x := F s)).div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  · have hl := tendsto_eval_pos hm (-a) (1-s) (neg_pos.mpr ha)
    have hc := (tendsto_const_nhds (x := F 1)).div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
    have heq (u : ℝ) : 1 - (-a*u + (1-s)) = a*u+s := by ring
    convert! (hc.sub hl) using 1
    · ext u
      change F (a*u+s)/u = F 1/u - (F 1-F (1-(-a*u+(1-s))))/u
      rw [heq]; ring
    · congr 1; ring

/-- Count on `[a*R+s,b*R+q)`, normalized by the real scale `R`. This includes windows
on either side of zero, narrow translated windows, and different endpoint corrections. -/
theorem intervalCount_affine (h : HasWindowRate t w x r) (a b s q : ℝ) (hab : a < b) :
    Tendsto (fun u : ℝ => (intervalCount t w (a*u+s) (b*u+q) x).toReal / u)
      atTop (𝓝 (r*(b-a))) := by
  have hlim := (windowPrimitive_affine h b q).sub (windowPrimitive_affine h a s)
  have htop : Tendsto (fun u : ℝ => (b-a)*u) atTop atTop := tendsto_id.const_mul_atTop (sub_pos.mpr hab)
  rw [mul_sub]
  refine hlim.congr' ?_
  filter_upwards [htop.eventually_ge_atTop (s-q)] with u hu
  change _ ≤ (b-a)*u at hu
  rw [← sub_div,windowPrimitive_sub h.1 (show a*u+s ≤ b*u+q by linarith)]

/-- Isotropic scaling about the ordinary time origin: actual cell density on every open
macroscopic time slab. No countability restriction on the pair of real endpoints. -/
theorem intervalCount_dilate (h : HasWindowRate t w x r) {a b : ℝ} (hab : a < b) :
    Tendsto (fun u : ℝ => (intervalCount t w (a*u) (b*u) x).toReal / u)
      atTop (𝓝 (r*(b-a))) := by
  simpa only [add_zero] using intervalCount_affine h a b 0 0 hab

/-- The two integer rates hold after an arbitrary fixed real time translation. -/
theorem hasWindowRate_real_translate (h : HasWindowRate t w x r) (s : ℝ) :
    (∀ d : ℤ, intervalCount t w ((d:ℝ)+s) ((d:ℝ)+1+s) x ≠ ∞) ∧
    Tendsto (fun n : ℕ => (intervalCount t w s ((n:ℝ)+s) x).toReal / n) atTop (𝓝 r) ∧
    Tendsto (fun n : ℕ => (intervalCount t w (1-(n:ℝ)+s) (1+s) x).toReal / n) atTop (𝓝 r) := by
  refine ⟨fun _ => intervalCount_ne_top h.1 _ _,?_,?_⟩
  · have hp := (intervalCount_affine h 0 1 s s zero_lt_one).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, zero_mul, zero_add, one_mul, sub_zero, mul_one] using hp
  · have hn := (intervalCount_affine h (-1) 0 (1+s) (1+s) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, zero_mul, zero_add, neg_one_mul, zero_sub, neg_neg, mul_one,
      sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hn

/-- Transporting names and translating the observation clock by a fixed real number preserves
the value and existence of both rates, including all-cells-finiteness. -/
theorem hasWindowRate_relabel_iff {Y J : Type*} {t' : Y × J → ℝ} {w' : Y × J → ℝ≥0∞}
    (x : X) (y : Y) (e : I ≃ J) (s : ℝ)
    (ht : ∀ i, t' (y,e i) = t (x,i) - s) (hw : ∀ i, w' (y,e i) = w (x,i)) (r : ℝ) :
    HasWindowRate t' w' y r ↔ HasWindowRate t w x r := by
  constructor
  · intro h
    apply (hasWindowRate_relabel_shift t' w' y x e.symm (-s) (fun j => ?_) (fun j => ?_) r).mpr
      (hasWindowRate_real_translate h (-s))
    · simpa using (eq_sub_iff_add_eq.mp (ht (e.symm j))).symm
    · simpa using (hw (e.symm j)).symm
  · exact fun h => (hasWindowRate_relabel_shift t w x y e s ht hw r).mpr (hasWindowRate_real_translate h s)

/-- Rebase a weighted roster even if its zero-weight fillers have arbitrary clock values.
Only the *nonzero* names' times need to transform. -/
theorem intervalCount_relabel_masked {Y J : Type*} {t' : Y × J → ℝ} {w' : Y × J → ℝ≥0∞}
    (x : X) (y : Y) (e : I ≃ J) (s : ℝ)
    (ht : ∀ i, w (x,i) ≠ 0 → t' (y,e i) = t (x,i)-s) (hw : ∀ i, w' (y,e i) = w (x,i))
    (a b : ℝ) : intervalCount t' w' a b y = intervalCount t w (a+s) (b+s) x := by
  classical
  unfold intervalCount
  rw [← e.tsum_eq]
  apply tsum_congr
  intro i
  rcases eq_or_ne (w (x,i)) 0 with hi|hi
  · simp [hw,hi,indicator_apply]
  · simp only [indicator_apply,mem_Ico,ht i hi,hw]
    congr 1; exact propext (and_congr le_sub_iff_add_le sub_lt_iff_lt_add)

/-- Version for partial native rosters: fake event names carry weight zero. -/
theorem HasWindowRate.relabel {Y J : Type*} {t' : Y × J → ℝ} {w' : Y × J → ℝ≥0∞}
    (x : X) (y : Y) (e : I ≃ J) (s : ℝ)
    (ht : ∀ i, w (x,i) ≠ 0 → t' (y,e i) = t (x,i)-s) (hw : ∀ i, w' (y,e i) = w (x,i))
    (h : HasWindowRate t w x r) : HasWindowRate t' w' y r := by
  simp only [HasWindowRate,← intervalCount_cell,intervalCount_relabel_masked x y e s ht hw,zero_add]
  exact hasWindowRate_real_translate h s

end Erdos101.LinePalm
