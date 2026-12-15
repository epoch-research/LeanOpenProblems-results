import Submission.LogPhase
import Submission.Selberg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A weighted logarithmic sum along multiples

Small frequencies are handled by comparison with an integral in log coordinates;
large ones use differencing. The main term vanishes at each nonzero frequency
of the natural Fourier grid of the log interval.
-/
noncomputable section
namespace Erdos972.VDC
open Erdos972.Analytic Finset Complex

variable {m n d X P r : ℕ} {B L t T : ℝ}

private def ant (t x : ℝ) : ℂ :=
  if t = 0 then ↑(Real.log x) else osc (t * Real.log x) / (t*I)

def unit (t : ℝ) (n : ℕ) := osc (t * Real.log n) / n

private lemma log_gap {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    (y-x)/y ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ (y-x)/x := by
  have hy := hx.trans_le h
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hu := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at hl
  rw [Real.log_div hy.ne' hx.ne'] at hu
  rw [sub_div y x y,sub_div y x x,div_self hx.ne',div_self hy.ne']
  constructor <;> linarith

private lemma ant_lip {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (t : ℝ) :
    ‖ant t y - ant t x‖ ≤ (y-x)/x := by
  refine le_trans ?_ (log_gap hx h).2
  have hl := sub_nonneg.mpr (Real.log_le_log hx h)
  by_cases ht : t = 0
  · simp [ant,ht,← ofReal_sub,Real.norm_of_nonneg hl]
  let v := t * (Real.log y - Real.log x)
  have h₁ : ‖osc v-1‖ ≤ |v| := by
    rw [osc,mul_comm]; exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have h₂ : osc (t*Real.log y) - osc (t*Real.log x) = osc (t*Real.log x) * (osc v - 1) := by
    rw [mul_sub,mul_one,← osc_add,show t*Real.log x+v=t*Real.log y by unfold v; ring]
  rw [ant,ant,if_neg ht,if_neg ht,← sub_div,h₂,norm_div,norm_mul,norm_mul,norm_osc,
    norm_I,one_mul,mul_one,norm_real,Real.norm_eq_abs,div_le_iff₀ (abs_pos.mpr ht),mul_comm]
  simpa only [v,abs_mul,abs_of_nonneg hl] using h₁

private lemma ant_step {k : ℕ} (hk : 1 ≤ k) (ht : |t| ≤ k) :
    ‖unit t k - (ant t (k+1) - ant t k)‖ ≤
      2*(1+|t|) * ((k:ℝ)⁻¹ - (k+1:ℝ)⁻¹) := by
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k:ℝ) := by linarith
  let u := Real.log (k+1) - Real.log k
  have hu : (k+1:ℝ)⁻¹ ≤ u ∧ u ≤ (k:ℝ)⁻¹ := by
    simpa [u,one_div] using log_gap hk₀ (le_add_of_nonneg_right zero_le_one)
  have hu₀ : 0 ≤ u := le_trans (by positivity) hu.1
  have hh : ‖unit t k - (ant t (k+1) - ant t k)‖ ≤
      ((k:ℝ)⁻¹-u) + |t| * u^2 := by
    have hn : ‖unit t k - osc (t*Real.log k)*u‖ = (k:ℝ)⁻¹-u := by
      rw [unit,div_eq_mul_inv,← mul_sub,norm_mul,norm_osc,one_mul,← ofReal_natCast,
        ← ofReal_inv,← ofReal_sub,norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
    rw [← hn]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (osc (t*Real.log k)*↑u) _).trans
      (add_le_add le_rfl ?_)
    by_cases h : t = 0
    · simp [h,osc,ant,u]
    have h₀ : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr h
    have he : osc (t*Real.log k)*u - (ant t (k+1)-ant t k) =
        -(osc (t*Real.log k) * (cexp (↑(t*u)*I)-1-↑(t*u)*I)) / (t*I) := by
      have hx : osc (t*Real.log (k+1)) = osc (t*Real.log k) * cexp (↑(t*u)*I) := by
        change _ = _ * osc (t*u)
        rw [← osc_add,show t*Real.log k+t*u = t*Real.log (k+1) by unfold u; ring]
      rw [ant,ant,if_neg h,if_neg h,hx,ofReal_mul]
      field_simp; ring
    have hl : ‖(↑(t*u):ℂ)*I‖ = |t| * u := by
      rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hu₀]
    have hl' : |t| * u ≤ 1 := (mul_le_mul ht hu.2 hu₀ hk₀.le).trans (mul_inv_cancel₀ hk₀.ne').le
    rw [he,norm_div,norm_neg,norm_mul,norm_osc,one_mul,norm_mul,norm_real,Real.norm_eq_abs,
      norm_I,mul_one,div_le_iff₀ (abs_pos.mpr h)]
    exact (Complex.norm_exp_sub_one_sub_id_le (hl.le.trans hl')).trans (by rw [hl]; exact le_of_eq (by ring))
  refine hh.trans ?_
  have hl : ((k:ℝ)⁻¹)^2 ≤ 2*((k:ℝ)⁻¹-(k+1:ℝ)⁻¹) := by field_simp; linarith
  have he := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hu₀ hu.2 2).trans hl) (abs_nonneg t)
  linarith only [he,hu.1,hu.2]

private lemma small_mode (hB : 1 ≤ B) (hl : 1 ≤ L) (ht : |t| ≤ L)
    (hm : m = ⌈L⌉₊) (hn : n = ⌊B*L⌋₊+1) :
    ‖(∑ k ∈ Ico m n, unit t k) - (ant t (B*L) - ant t L)‖ ≤ (4+2*|t|)/L := by
  have hl₀ : 0 < L := by linarith
  have h₁ : L ≤ m := hm ▸ Nat.le_ceil _
  have h₂ : (m:ℝ) < L + 1 := hm ▸ Nat.ceil_lt_add_one hl₀.le
  have h₃ : B*L ≤ n := by rw [hn,Nat.cast_add,Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
  have h₄ : (n:ℝ) ≤ B*L + 1 := by
    rw [hn,Nat.cast_add,Nat.cast_one]; gcongr; exact Nat.floor_le (by positivity)
  have hb : L ≤ B*L := le_mul_of_one_le_left hl₀.le hB
  have hmn : m ≤ n := hm ▸ Nat.ceil_le.mpr (hb.trans h₃)
  have h : ‖(∑ k ∈ Ico m n, unit t k) - (ant t n - ant t m)‖ ≤ 2*(1+|t|)/L := by
    rw [← sum_Ico_sub (fun k => ant t k) hmn,← sum_sub_distrib]
    refine (norm_sum_le ..).trans <| le_trans (sum_le_sum (g := fun k : ℕ =>
      2*(1+|t|)*((k:ℝ)⁻¹-((↑(k+1:ℕ)):ℝ)⁻¹)) ?_) ?_
    · intro k hk
      have h₅ : L ≤ k := h₁.trans (by exact_mod_cast (mem_Ico.mp hk).1)
      simpa only [Nat.cast_add,Nat.cast_one] using ant_step
        (show 1 ≤ k by exact_mod_cast hl.trans h₅) (ht.trans h₅)
    rw [← mul_sum,sum_sub_distrib,← neg_sub _ (∑ i ∈ Ico m n, ((i:ℝ))⁻¹),
      ← sum_sub_distrib,sum_Ico_sub (fun k => (k:ℝ)⁻¹) hmn,neg_sub,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans (inv_anti₀ hl₀ h₁))
      (by positivity)
  have he : ‖(ant t n - ant t m) - (ant t (B*L) - ant t L)‖ ≤ 1/L+1/L := by
    rw [sub_sub_sub_comm]
    refine (norm_sub_le ..).trans <| add_le_add ((ant_lip (hl₀.trans_le hb) h₃ t).trans ?_)
      ((ant_lip hl₀ h₁ t).trans ?_)
    · gcongr; linarith
    · gcongr; linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans <| (add_le_add h he).trans
    (le_of_eq (by ring))

private lemma abel (f : ℕ → ℂ) {A : ℝ} (_ha : 0 ≤ A) (hm : 0 < m) (hmn : m ≤ n)
    (hf : ∀ j ≤ n, ‖∑ i ∈ Ico m j, f i‖ ≤ A) :
    ‖∑ i ∈ Ico m n, f i / (i:ℂ)‖ ≤ A / (m:ℝ) := by
  let v j := ∑ i ∈ Ico m j, f i
  have he : (∑ i ∈ Ico m n, f i / (i:ℂ)) = v n / (n:ℂ) +
      ∑ i ∈ Ico m n, v (i+1) * ↑((i:ℝ)⁻¹ - (↑(i+1:ℕ):ℝ)⁻¹) := by
    have h₀ : v m / (m:ℂ) = 0 := by simp [v]
    rw [← sub_zero (v n / _), ← h₀, ← sum_Ico_sub (fun i => v i / (i:ℂ)) hmn,
      ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h : v (i+1) = v i + f i := sum_Ico_succ_top (mem_Ico.mp hi).1 _
    rw [h,ofReal_sub, ofReal_inv,ofReal_inv, ofReal_natCast,ofReal_natCast]
    ring
  rw [he]
  refine (norm_add_le ..).trans <| le_trans (add_le_add (show ‖v n / (n:ℂ)‖ ≤ A / (n:ℝ) from ?_) ((norm_sum_le ..).trans
    (sum_le_sum (g := fun i : ℕ => A * ((i:ℝ)⁻¹ - (↑(i+1:ℕ):ℝ)⁻¹)) ?_))) ?_
  · rw [norm_div,norm_natCast]
    exact div_le_div_of_nonneg_right (hf n le_rfl) (Nat.cast_nonneg n)
  · intro i hi
    have hmi := (mem_Ico.mp hi).1
    have hi₀ := hm.trans_le hmi
    have hn := sub_nonneg.mpr (inv_anti₀ (by positivity : 0 < (i:ℝ))
      (by exact_mod_cast Nat.le_succ i : (i:ℝ) ≤ (↑(i+1:ℕ):ℝ)))
    rw [norm_mul,norm_real,Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right (hf _ (mem_Ico.mp hi).2) hn
  rw [← mul_sum,sum_sub_distrib,← neg_sub _ (∑ i ∈ Ico m n, ((i:ℝ))⁻¹),
    ← sum_sub_distrib,sum_Ico_sub (fun k => (k:ℝ)⁻¹) hmn]
  exact le_of_eq (by ring)

/-- Either the frequency is a harmonic of the interval, or it is large
in comparison with the target loss. -/
def separated (B T t : ℝ) := osc (t * Real.log B) = 1 ∨ T ≤ |t|

private lemma boundary (hB : 1 ≤ B) (hl : 0 < L) (hT : 0 < T) (ht : separated B T t) :
    ‖(ant t (B*L) - ant t L) - (if t = 0 then (Real.log B:ℂ) else 0)‖ ≤ 2/T := by
  have hb : 0 < B := by linarith
  by_cases ht' : t = 0
  · simp [ht',ant,Real.log_mul hb.ne' hl.ne']; positivity
  rw [ant,ant,if_neg ht',if_neg ht',if_neg ht',sub_zero,← sub_div,norm_div,norm_mul,
    norm_real,Real.norm_eq_abs,norm_I,mul_one]
  rcases ht with h|h
  · rw [Real.log_mul hb.ne' hl.ne',mul_add,osc_add,h,one_mul,sub_self,norm_zero,zero_div]; positivity
  apply div_le_div₀ (by linarith) ?_ hT h
  exact (norm_sub_le ..).trans (by simp [norm_osc]; norm_num)

private lemma sum_bound (hB : 1 ≤ B) (hT : threshold (B+1) r ≤ T)
    (hP : T^(6^(r+1)) ≤ P) (hl : (P:ℝ)^5 ≤ L) (ht : separated B T t)
    (hu : |t| * P ≤ L * P^r) :
    ‖(∑ k ∈ Ico ⌈L⌉₊ (⌊B*L⌋₊+1), unit t k) - if t = 0 then (Real.log B:ℂ) else 0‖ ≤ 8/T := by
  have h₀ : 16 ≤ T := by
    unfold threshold at hT
    have h₀ : 0 ≤ (B + 1 + 1 + r:ℝ)^(r+2) := by positivity
    linarith
  have h₁ : 1 ≤ T := by linarith
  have h₂ := (le_self_pow₀ h₁ (show 6^(r+1) ≠ 0 by positivity)).trans hP
  have h₃ : (1:ℝ) ≤ P := h₁.trans h₂
  have h₄ := (le_self_pow₀ h₃ (show 5 ≠ 0 by decide)).trans hl
  have h₅ := h₃.trans h₄
  have hl₀ : 0 < L := by linarith
  have ht₀ : 0 < T := by linarith
  obtain hh|hh := le_total |t| (P:ℝ)
  · have he := small_mode hB h₅ (hh.trans h₄) rfl rfl
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add he (boundary hB hl₀ ht₀ ht)).trans ?_)
    have hk : (4+2*|t|)/L ≤ 6/T := by
      rw [div_le_div_iff₀ hl₀ ht₀]
      have h₆ : (P:ℝ)^2 ≤ L := (pow_le_pow_right₀ h₃ (by decide : 2 ≤ 5)).trans hl
      have h₇ := mul_le_mul (by linarith : 4+2*|t| ≤ 6*P) h₂ ht₀.le (by positivity)
      linarith only [h₆,h₇]
    rw [show 8/T = 6/T+2/T by ring]
    exact add_le_add hk le_rfl
  have hm : 1 ≤ ⌈L⌉₊ := (Nat.one_le_floor_iff L |>.mpr h₅) |>.trans (Nat.floor_le_ceil _)
  have hn : ⌈L⌉₊ ≤ ⌊B*L⌋₊+1 := by
    rw [Nat.ceil_le,Nat.cast_add,Nat.cast_one]
    exact (le_mul_of_one_le_left hl₀.le hB).trans (Nat.lt_floor_add_one _).le
  have hn' : (↑(⌊B*L⌋₊+1:ℕ):ℝ) ≤ (B+1)*L := by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add (Nat.floor_le (by positivity)) h₅
  rw [if_neg (show t ≠ 0 from abs_pos.mp (lt_of_lt_of_le (by linarith) hh)),sub_zero]
  refine (abel (fun i => osc (t * Real.log i)) (show 0 ≤ L/T by positivity) hm hn
    (fun j hj => log_sum (by positivity) hT hP hl (Nat.le_ceil L) ((by exact_mod_cast hj :
      (j:ℝ) ≤ ↑(⌊B*L⌋₊+1:ℕ)).trans hn') hh hu)).trans ?_
  rw [div_le_div_iff₀ (by positivity) ht₀,div_mul_cancel₀ _ ht₀.ne']
  linarith [Nat.le_ceil L]

variable {b : ℕ}

private lemma multiples (hd : 0 < d) (hx : 0 < X) (b : ℕ) (t : ℝ) :
    (d:ℂ) * (∑ n ∈ Icc X (b*X), hit d n * unit t n) =
    osc (t*Real.log d) * ∑ k ∈ Ico ⌈(X:ℝ)/d⌉₊ (⌊(b:ℝ)*(X/d)⌋₊+1), unit t k := by
  have hd' : 0 < (d:ℝ) := by positivity
  have he (k : ℕ) : k ∈ Ico ⌈(X:ℝ)/d⌉₊ (⌊(b:ℝ)*(X/d)⌋₊+1) ↔ k*d ∈ Icc X (b*X) := by
    rw [mem_Ico,Nat.ceil_le,div_le_iff₀ hd',Nat.lt_succ_iff,Nat.le_floor_iff (by positivity),
      ← mul_div_assoc,le_div_iff₀ hd',mem_Icc]
    norm_cast
  simp only [hit,ofReal_one,ofReal_zero,apply_ite Complex.ofReal,
    ite_mul,zero_mul,one_mul,← sum_filter,mul_sum]
  symm
  refine sum_bij' (fun k _ => k*d) (fun k _ => k/d) ?_ ?_ ?_ ?_ ?_
  · exact fun k hk => mem_filter.mpr ⟨(he k).mp hk,dvd_mul_left ..⟩
  · intro k hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    rwa [he,Nat.div_mul_cancel h₂]
  · exact fun k _ => Nat.mul_div_cancel k hd
  · exact fun _ h => Nat.div_mul_cancel (mem_filter.mp h).2
  · intro k hk
    have hkd : 0 < k*d := hx.trans_le (mem_Icc.mp ((he k).mp hk)).1
    have hd₀ : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hk₀ : 0 < k := Nat.pos_of_mul_pos_right hkd
    simp only [unit,Nat.cast_mul,Real.log_mul (by positivity : (k:ℝ) ≠ 0) hd'.ne',
      mul_add,osc_add]
    field_simp

/-- The error is relative to the divisor density `1/d`, uniformly in the frequency. -/
theorem log_multiples (hd : 0 < d) (hx : 0 < X) (hb : 1 ≤ b) (hT : threshold (b+1) r ≤ T)
    (hP : T^(6^(r+1)) ≤ P) (hl : (P:ℝ)^5 ≤ X/d) (ht : separated b T t)
    (hu : |t| * P ≤ X/(d:ℝ) * P^r) :
    ‖(d:ℂ) * (∑ n ∈ Icc X (b*X), hit d n * unit t n) -
      if t = 0 then (Real.log b:ℂ) else 0‖ ≤ 8/T := by
  have h₀ := sum_bound (by exact_mod_cast hb : (1:ℝ) ≤ b) hT hP hl ht hu
  rw [multiples hd hx]
  by_cases he : t = 0
  · subst t; simpa [osc] using h₀
  · rw [if_neg he,sub_zero,norm_mul,norm_osc,one_mul]
    rwa [if_neg he,sub_zero] at h₀

/-- The main term for frequencies not necessarily on the grid. -/
def center (b X P : ℕ) (t : ℝ) : ℂ :=
  if t = 0 then (Real.log b:ℂ) else
  if |t| ≤ (P:ℝ) then ant t (b*(X:ℝ)) - ant t X else 0

theorem center_bound (b X P : ℕ) (ht : t ≠ 0) : ‖center b X P t‖ ≤ 2 / |t| := by
  rw [center, if_neg ht]
  split
  · rw [ant,ant,if_neg ht,if_neg ht,← sub_div,norm_div,norm_mul,norm_real,Real.norm_eq_abs,
      norm_I,mul_one]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact (norm_sub_le ..).trans (by simp [norm_osc]; norm_num)
  rw [norm_zero]; positivity

theorem log_spectral (hd : 0 < d) (hx : 0 < X) (hb : 1 ≤ b) (hT₀ : 1 ≤ T)
    (hT : threshold (b+1) r ≤ T) (hP : T^(6^(r+1)) ≤ P) (hl : (P:ℝ)^5 ≤ X/d)
    (hu : |t| * P ≤ X/(d:ℝ) * P^r) :
    ‖(d:ℂ) * (∑ n ∈ Icc X (b*X), hit d n * unit t n) - center b X P t‖ ≤ 8/T := by
  have h₂ := (le_self_pow₀ hT₀ (show 6^(r+1) ≠ 0 by positivity)).trans hP
  have h₃ := hT₀.trans h₂
  by_cases he : t = 0
  · simpa [center,he] using log_multiples hd hx hb hT hP hl (Or.inl (by simp [he,osc]) : separated b T t) hu
  rw [center,if_neg he]
  split
  next hh =>
    let Z := X/(d:ℝ)
    have h₄ : (P:ℝ) ≤ Z := (le_self_pow₀ h₃ (show 5 ≠ 0 by decide)).trans hl
    have h₅ := h₃.trans h₄
    have ht₀ : 0 < T := by linarith
    have hz : 0 < Z := by linarith
    have h := small_mode (by exact_mod_cast hb : (1:ℝ) ≤ b) h₅ (hh.trans h₄) rfl rfl
    have hk : (4+2*|t|)/Z ≤ 6/T := by
      rw [div_le_div_iff₀ hz ht₀]
      have h₆ : (P:ℝ)^2 ≤ Z := (pow_le_pow_right₀ h₃ (by decide : 2 ≤ 5)).trans hl
      have h₇ := mul_le_mul (by linarith : 4+2*|t| ≤ 6*P) h₂ ht₀.le (by positivity)
      linarith only [h₆,h₇]
    have hu₀ (u : ℝ) (h₀ : 0 < u) :
        ant t u = osc (t*Real.log d) * ant t (u/d) := by
      rw [ant,ant,if_neg he,if_neg he,← mul_div_assoc,← osc_add,
        Real.log_div h₀.ne' (by positivity)]
      congr 2
      ring
    rw [multiples hd hx, hu₀ (b*X) (by positivity),hu₀ X (by positivity),
      mul_div_assoc (b:ℝ),← mul_sub, ← mul_sub,norm_mul,norm_osc,one_mul]
    exact h.trans (hk.trans (div_le_div_of_nonneg_right (by norm_num) ht₀.le))
  next hh =>
    simpa only [if_neg he] using log_multiples hd hx hb hT hP hl
      (Or.inr (h₂.trans (lt_of_not_ge hh).le) : separated b T t) hu

end Erdos972.VDC
