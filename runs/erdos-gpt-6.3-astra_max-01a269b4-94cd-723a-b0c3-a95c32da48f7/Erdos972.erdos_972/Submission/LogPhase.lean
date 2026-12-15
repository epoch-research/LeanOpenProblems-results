import Submission.Differencing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Logarithmic exponential sums at polynomially large frequencies

Use a spaced version of differencing so that the effective frequency
is divided by a factor between `P` and `2 P²` at each step. Stop when
the first derivative is small. The derivative bounds are propagated
via the mean value theorem, with no need to choose derivative orders
or shift sizes separately in individual frequency bands.
-/

noncomputable section
namespace Erdos972.VDC
open Erdos972.Analytic Finset
open scoped ComplexConjugate

variable {N r P : ℕ} {L V T C Z : ℝ} {F : ℕ → ℝ → ℝ}

private structure Regular (F : ℕ → ℝ → ℝ) (r : ℕ) (Z L V C : ℝ) : Prop where
  der : ∀ i x, 0 ≤ x → HasDerivAt (F i) (-F (i+1) x) x
  lo : ∀ i ≤ r+1, ∀ x ∈ Set.Icc 0 Z, V ≤ C * L^(i+1) * F (i+1) x
  hi : ∀ i ≤ r+1, ∀ x ∈ Set.Icc 0 Z, L^(i+1) * F (i+1) x ≤ C * V

private lemma Regular.step (h : Regular F r Z L V C) (i : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) :
    ∃ u ∈ Set.Ioo x y, F i x - F i y = (y-x) * F (i+1) u := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (F i) (fun v => -F (i+1) v) hy
    (fun v hv => (h.der i v (hx.trans hv.1)).continuousAt.continuousWithinAt)
    (fun v hv => h.der i v (hx.trans hv.1.le))
  refine ⟨u,hu,?_⟩
  have he' := (eq_div_iff (sub_pos.mpr hy).ne').mp he
  linarith only [he']

private lemma Regular.shift (h : Regular F (r+1) Z L V C) (hl : 0 < L)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L) :
    Regular (fun i x => F i (x+a)-F i (x+b)) r (Z-L) L (V*(b-a)/L) C where
  der i x hx := by
    rw [neg_sub,← neg_sub,neg_sub']
    exact ((h.der i _ (add_nonneg hx ha)).comp_add_const x a).sub
      ((h.der i _ (add_nonneg hx (ha.trans hab.le))).comp_add_const x b)
  lo i hi x hx := by
    obtain ⟨u,hu,he⟩ := h.step (i+1) (add_nonneg hx.1 ha) (add_lt_add_right hab x)
    have h₀ := h.lo (i+1) (by omega) u ⟨by linarith [hu.1,hx.1],by linarith [hu.2,hx.2]⟩
    rw [he,div_le_iff₀ hl]
    rw [pow_succ L (i+1)] at h₀
    linarith only [mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hab.le)]
  hi i hi x hx := by
    obtain ⟨u,hu,he⟩ := h.step (i+1) (add_nonneg hx.1 ha) (add_lt_add_right hab x)
    have h₀ := h.hi (i+1) (by omega) u ⟨by linarith [hu.1,hx.1],by linarith [hu.2,hx.2]⟩
    rw [he,← mul_div_assoc,le_div_iff₀ hl]
    rw [pow_succ L (i+1)] at h₀
    linarith only [mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hab.le)]

private lemma Regular.base (h : Regular F r Z L V C) (hN : (N:ℝ)+1 ≤ Z)
    (hl : 0 < L) (hc : 0 < C) (hv : 0 < V) (hs : C*V ≤ L) :
    ‖∑ n ∈ range N, osc (F 0 n)‖ ≤ 2 / (V/(C*L)) + N * (C*V/L) := by
  have h₁ (i : ℕ) (hi : i ≤ 1) (x : ℝ) (hx : x ∈ Set.Icc 0 Z) : 0 < F (i+1) x :=
    pos_of_mul_pos_right (hv.trans_le (h.lo i (by omega) x hx)) (by positivity)
  have h₂ (n : ℕ) (hn : n ≤ N) : ∃ u ∈ Set.Ioo (n:ℝ) (n+1),
      F 0 n - F 0 (↑(n+1:ℕ)) = F 1 u := by
    obtain ⟨u,hu,he⟩ := h.step 0 (Nat.cast_nonneg n) (lt_add_one _)
    exact ⟨u,hu,by simpa using he⟩
  apply first (fun n : ℕ => F 0 n) (by positivity) ((div_le_one hl).mpr hs)
  · intro n hn
    obtain ⟨u,hu,he⟩ := h₂ n hn
    have hh : u ∈ Set.Icc 0 Z := ⟨(Nat.cast_nonneg _).trans hu.1.le,hu.2.le.trans
      ((add_le_add_left (by exact_mod_cast hn) 1).trans hN)⟩
    rw [he,div_le_iff₀ (by positivity),le_div_iff₀ hl]
    exact ⟨by simpa [mul_comm (F 1 u)] using h.lo 0 (by omega) u hh,
      by simpa [mul_comm (F 1 u)] using h.hi 0 (by omega) u hh⟩
  intro n hn
  obtain ⟨u,hu,he⟩ := h₂ n hn.le
  obtain ⟨v,hv',he'⟩ := h₂ (n+1) hn
  push_cast at hv'
  rw [he,he']
  have huv := hu.2.trans hv'.1
  have hu₀ := (Nat.cast_nonneg _).trans hu.1.le
  obtain ⟨w,hw,hw'⟩ := h.step 1 hu₀ huv
  have hvZ : v ≤ Z := hv'.2.le.trans (by
    have h : (n:ℝ)+1 ≤ N := by exact_mod_cast hn
    linarith)
  have hw₀ := h₁ 1 le_rfl w ⟨hu₀.trans hw.1.le, hw.2.le.trans hvZ⟩
  exact sub_nonneg.mp (hw'.symm ▸ mul_nonneg (sub_nonneg.mpr huv.le) hw₀.le)

private lemma power_margin (hT : 16 ≤ T) (hP : T^6 ≤ P) :
    2*T^2 + T^3 ≤ P ∧ 4*T ≤ P ∧ 16 ≤ (P:ℝ) := by
  have hT' : 1 ≤ T := by linarith
  have hp : 3*T^3 ≤ P := by
    have h₀ : 3 ≤ T^3 := by linarith [pow_le_pow_right₀ hT' (show 1 ≤ 3 by decide)]
    calc
      _ ≤ T^3*T^3 := mul_le_mul_of_nonneg_right h₀ (by positivity)
      _ = _ := by ring
      _ ≤ P := hP
  have h₂ : T ≤ T^2 := le_self_pow₀ hT' (by decide)
  have h₃ : 2*T ≤ T^2 := by nlinarith
  have := pow_le_pow_right₀ hT' (show 2 ≤ 3 by decide)
  refine ⟨?_,?_,?_⟩ <;> linarith

private lemma small (h : Regular F r Z L V C) (hN : (N:ℝ)+1 ≤ Z)
    (hT : 16 ≤ T) (hP : T^6 ≤ P) (hc : 0 < C) (hc' : C ≤ T)
    (hn : N ≤ T*L) (hv : P ≤ V) (hs : V*P ≤ L) :
    ‖∑ n ∈ range N, osc (F 0 n)‖ ≤ L/T := by
  obtain ⟨h₁,h₂,h₃⟩ := power_margin hT hP
  have hp : 0 < (P:ℝ) := by linarith
  have hv' : 0 < V := hp.trans_le hv
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hs
  have ht : 0 < T := by linarith
  have hh : C * V ≤ L := by
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_left (by linarith : C ≤ P) hv'.le).trans hs
  refine (h.base hN hl hc hv' hh).trans ?_
  have h₄ : 2 / (V/(C*L)) ≤ 2 * T * L / P := by
    rw [div_div_eq_mul_div]
    rw [← mul_assoc]; gcongr
  have h₅ : C * V / L ≤ T / P := by
    rw [div_le_div_iff₀ hl hp,mul_assoc]
    exact mul_le_mul hc' hs (by positivity) ht.le
  refine (add_le_add h₄ (mul_le_mul hn h₅ (by positivity) (by positivity))).trans ?_
  rw [← mul_div_assoc,← add_div,div_le_div_iff₀ hp ht]
  linarith only [mul_le_mul_of_nonneg_left h₁ hl.le]

private lemma spaced (hP : 16 ≤ (P:ℝ)) (hl : (P:ℝ)^5 ≤ L) :
    ∃ H : ℕ, L ≤ 2 * P^2 * (H:ℝ) ∧ (P:ℝ)^2 * H ≤ L := by
  have hp : 1 ≤ (P:ℝ) := by linarith
  have h : 2 * (P:ℝ)^2 ≤ L := by
    have h' := pow_le_pow_right₀ hp (by decide : 3 ≤ 5)
    rw [pow_succ _ 2,mul_comm] at h'
    exact (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ P) (sq_nonneg _)).trans
      (h'.trans hl)
  have h₀ : 0 < (P:ℝ) := by linarith
  let x := L/(P:ℝ)^2
  have hx : 2 ≤ x := (le_div_iff₀ (by positivity)).mpr h
  refine ⟨⌊x⌋₊,?_,?_⟩
  · have : x ≤ 2 * ↑⌊x⌋₊ := by linarith [Nat.lt_floor_add_one x]
    linarith only [(div_le_iff₀ (show 0 < (P:ℝ)^2 by positivity)).mp this]
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by linarith : 0 ≤ x))

private lemma step_bound (hT : 16 ≤ T) (hP : T^6 ≤ P) (hl : 0 < L)
    (hn : (N:ℝ) ≤ T*L) :
    Real.sqrt (N*(P*((N:ℝ)+P*(L/T^6)))) + 2*L ≤ P*(L/T) := by
  obtain ⟨_,h₂,h₃⟩ := power_margin hT hP
  have hp : 0 < (P:ℝ) := by linarith
  have ht : 0 < T := by linarith
  have h₄ : (N:ℝ)+P*(L/T^6) ≤ 2*T*P*L/T^6 := by
    rw [le_div_iff₀ (by positivity),add_mul, mul_assoc (P:ℝ), div_mul_cancel₀ _ (by positivity : T^6 ≠ 0)]
    have hu : (N:ℝ)*T^6 + P*L ≤ 2*T*P*L := by
      have h := mul_le_mul hn hP (by positivity) (by positivity)
      linarith only [h,mul_le_mul_of_nonneg_right (show 1 ≤ T by linarith) (show 0 ≤ (P:ℝ)*L by positivity)]
    exact hu
  have hx : Real.sqrt (N*(P*((N:ℝ)+P*(L/T^6)))) ≤ P*L/(2*T) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    refine (mul_le_mul hn (mul_le_mul_of_nonneg_left h₄ hp.le) (by positivity) (by positivity)).trans ?_
    field_simp
    nlinarith
  have hy : 2*L ≤ P*L/(2*T) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₂ hl.le]
  exact (add_le_add hx hy).trans (by field_simp; linarith)

/-- Enough available iterations to reduce to a first difference. -/
private lemma many (h : Regular F r ((N:ℝ)+1+r*L) L V C) (hT : 16 ≤ T)
    (hP : T^(6^(r+1)) ≤ P) (hc : 0 < C) (hc' : C ≤ T)
    (hn : N ≤ T*L) (hv : P ≤ V) (hl : (P:ℝ)^5 ≤ L) (hu : V*P ≤ L*P^r) :
    ‖∑ n ∈ range N, osc (F 0 n)‖ ≤ L/T := by
  induction r generalizing V T F with
  | zero =>
    simp only [pow_zero,mul_one] at hu
    exact small h (by simp) hT (by simpa using hP) hc hc' hn hv hu
  | succ r ih =>
    have ht : 1 ≤ T := by linarith
    have he : T^6 ≤ P := (pow_le_pow_right₀ ht
      (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero (r+1)))).trans hP
    obtain ⟨_,_,h₃⟩ := power_margin hT he
    have hp : 0 < (P:ℝ) := by linarith
    have hl' : 0 < L := lt_of_lt_of_le (by positivity) hl
    by_cases hs : V*P ≤ L
    · exact small h (by simp; positivity) hT he hc hc' hn hv hs
    obtain ⟨H,ha,hb⟩ := spaced h₃ hl
    have ht' : T ≤ T^6 := le_self_pow₀ ht (by decide)
    have hp' : (T^6)^(6^(r+1)) ≤ P := by
      rw [← pow_mul,← pow_succ']; exact hP
    have hhi : (P:ℝ) * H ≤ L := (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by linarith : 1 ≤ (P:ℝ)) (by decide : 2 ≠ 0)) (by positivity)).trans hb
    have hH : 0 < (H:ℝ) := pos_of_mul_pos_right (hl'.trans_le ha) (by positivity)
    have hg (i j : ℕ) (hij : i < j) (hj : j < P) :
        ‖∑ n ∈ range N, osc (F 0 (↑(i*H+n:ℕ)) - F 0 (↑(j*H+n:ℕ)))‖ ≤ L/T^6 := by
      let a := (↑(i*H:ℕ):ℝ)
      let b := (↑(j*H:ℕ):ℝ)
      have hb' : b ≤ (P:ℝ)*H := by unfold b; exact_mod_cast Nat.mul_le_mul_right H hj.le
      have he₀ : (H:ℝ) ≤ b-a := by
        rw [le_sub_iff_add_le']
        unfold a b
        exact_mod_cast (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right H (show i+1 ≤ j from hij) :
          i*H+H ≤ j*H)
      have ha' : 0 ≤ a := by unfold a; positivity
      have hd := h.shift hl' ha' (sub_pos.mp (hH.trans_le he₀)) (hb'.trans hhi)
      rw [Nat.cast_succ,show (N:ℝ)+1+(r+1:ℝ)*L-L = N+1+r*L by ring] at hd
      have hv' : (P:ℝ) ≤ V*(b-a)/L := by
        rw [le_div_iff₀ hl']
        have hx : 2*(P:ℝ)^4 ≤ L := by
          rw [pow_succ, mul_comm] at hl
          exact (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ P) (by positivity)).trans hl
        have hz : 2*(P:ℝ)^3 ≤ V := by
          apply le_of_mul_le_mul_right _ hp
          linarith only [not_le.mp hs,hx]
        have h₀ := mul_le_mul_of_nonneg_left ha hp.le
        have h₁ := mul_le_mul hz he₀ (by positivity) (by linarith : 0 ≤ V)
        linarith only [h₀,h₁]
      have hu' : V*(b-a)/L*P ≤ L*P^r := by
        have hd' : (b-a)*P ≤ L := by
          have := mul_le_mul_of_nonneg_right (show b-a ≤ P*H by linarith) hp.le
          linarith only [this,hb]
        rw [pow_succ (P:ℝ) r, ← mul_assoc] at hu
        refine le_trans ?_ (le_of_mul_le_mul_right hu hp)
        rw [div_mul_eq_mul_div,div_le_iff₀ hl',mul_assoc]
        exact mul_le_mul_of_nonneg_left hd' (by linarith : 0 ≤ V)
      have := ih hd (hT.trans ht') hp' (hc'.trans ht')
        (hn.trans (mul_le_mul_of_nonneg_right ht' hl'.le)) hv' hu'
      simpa only [a,b,Nat.cast_add,add_comm] using this
    let f (n : ℕ) := osc (F 0 n)
    have hh (i : ℕ) (hi : i < P) (j : ℕ) (hj : j < P) (hne : i ≠ j) :
        ‖∑ n ∈ range N, f (i*H+n)*conj (f (j*H+n))‖ ≤ L/T^6 := by
      simp only [f,← osc_sub]
      obtain h|h := lt_or_gt_of_ne hne
      · exact hg i j h hj
      simpa only [neg_sub] using (osc_neg_norm (range N) (fun n : ℕ =>
        F 0 (↑(j*H+n:ℕ)) - F 0 (↑(i*H+n:ℕ)))).le.trans (hg j i h hi)
    apply le_of_mul_le_mul_left _ hp
    have hh' : 2*(P:ℝ)^2*H ≤ 2*L := by linarith only [hb]
    exact (differ f (fun _ => norm_osc _) (by positivity) hh).trans
      ((add_le_add le_rfl hh').trans (step_bound hT he hl' hn))

private def phases (M V : ℝ) : ℕ → ℝ → ℝ
  | 0, x => -V * Real.log (M+x)
  | i+1, x => i.factorial * V / (M+x)^(i+1)

private lemma log_regular {M A : ℝ} (hM : L ≤ M) (hl : 0 < L) (hv : 0 ≤ V)
    (hA : 1 ≤ A) (hz : M+Z ≤ A * L) (hc : A^(r+2) ≤ C)
    (hf : (r+1).factorial ≤ C) : Regular (phases M V) r Z L V C where
  der i x hx := by
    have he : 0 < M+x := by linarith
    cases i with
    | zero =>
      have h := ((Real.hasDerivAt_log he.ne').comp_const_add M x).const_mul (-V)
      change HasDerivAt (fun y => -V * Real.log (M+y)) _ x
      simpa [phases,div_eq_mul_inv] using h
    | succ i =>
      have h := ((hasDerivAt_pow (i+1) (M+x)).comp_const_add M x).inv
        (show (M+x)^(i+1) ≠ 0 by positivity)
      have hh := h.const_mul ((i.factorial:ℝ) * V)
      change HasDerivAt (fun y => i.factorial * V / (M+y)^(i+1)) _ x
      apply HasDerivAt.congr_deriv (by simpa [phases,div_eq_mul_inv] using hh :
        HasDerivAt (fun y => i.factorial * V / (M+y)^(i+1)) _ x)
      simp only [phases,Nat.factorial_succ,Nat.cast_mul, Nat.cast_succ]
      field_simp
      simp only [pow_succ]; ring
  lo i hi x hx := by
    have h₁ : 0 < M+x := by linarith [hx.1]
    have h₂ : 1 ≤ (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos i
    have h₃ : (M+x)^(i+1) ≤ C*L^(i+1) := calc
      _ ≤ (A*L)^(i+1) := pow_le_pow_left₀ h₁.le (by linarith [hx.2]) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hA (by omega : i+1 ≤ r+2)).trans hc)
          (by positivity)
    rw [phases,← mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [mul_comm V]
    exact mul_le_mul h₃ (le_mul_of_one_le_left hv h₂) hv ((show 0 ≤ (M+x)^(i+1) by positivity).trans h₃)
  hi i hi x hx := by
    have h₁ : L ≤ M+x := by linarith [hx.1]
    have hx₀ := hl.trans_le h₁
    have h₂ : (i.factorial:ℝ) ≤ C := (show (i.factorial:ℝ) ≤ (r+1).factorial by
      exact_mod_cast Nat.factorial_le hi).trans hf
    rw [phases,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ ((M+x)^(i+1))]
    exact mul_le_mul (pow_le_pow_left₀ hl.le h₁ _) (mul_le_mul_of_nonneg_right h₂ hv)
      (by positivity) (by positivity)

/-- The fixed threshold in the estimate for a band of relative width `B`. -/
def threshold (B : ℝ) (r : ℕ) := (B+1+r)^(r+2) + (r+1).factorial + B + 16

/-- Uniform power saving for Mellin phases on subintervals of `[L, B L]`.
`P` controls the minimum frequency, and `T` the saving. -/
theorem log_sum {B t : ℝ} {m n : ℕ} (hB : 0 ≤ B) (hT : threshold B r ≤ T)
    (hP : T^(6^(r+1)) ≤ P) (hl : (P:ℝ)^5 ≤ L) (hm : L ≤ m) (hn : n ≤ B*L)
    (ht : P ≤ |t|) (hu : |t| * P ≤ L * P^r) :
    ‖∑ k ∈ Ico m n, osc (t * Real.log k)‖ ≤ L/T := by
  let A := B+1+(r:ℝ)
  let C := A^(r+2) + (r+1).factorial
  have hA : 1 ≤ A := by unfold A; linarith
  have h₀ : 0 < C := by unfold C; positivity
  have h₁ : C+B+16 ≤ T := hT
  have h₂ : 16 ≤ T := by linarith
  have h₃ : (1:ℝ) ≤ P := (one_le_pow₀ (by linarith : 1 ≤ T)).trans hP
  have hl' : 1 ≤ L := (one_le_pow₀ h₃).trans hl
  have hl₀ : 0 < L := by linarith
  obtain hmn|hmn := le_or_gt m n
  · have he : (↑(n-m:ℕ):ℝ) = n-(m:ℝ) := Nat.cast_sub hmn
    have hz : m+((↑(n-m:ℕ):ℝ)+1+r*L) ≤ A*L := by unfold A; linarith only [he,hn,hl']
    have hc : A^(r+2) ≤ C := le_add_of_nonneg_right (by positivity)
    have hf : ((r+1).factorial:ℝ) ≤ C := le_add_of_nonneg_left (by positivity)
    have hw : (↑(n-m:ℕ):ℝ) ≤ T*L := by
      have h := mul_le_mul_of_nonneg_right (show B ≤ T by linarith) hl₀.le
      linarith
    have hh := many (log_regular hm hl₀ (abs_nonneg t) hA hz hc hf) h₂ hP h₀ (by linarith)
      hw ht hl hu
    rw [sum_Ico_eq_sum_range]
    rcases le_total 0 t with ht'|ht'
    · simpa only [phases,abs_of_nonneg ht',Nat.cast_add,neg_mul,osc_neg_norm] using hh
    · simpa only [phases,abs_of_nonpos ht',Nat.cast_add,neg_neg] using hh
  rw [Ico_eq_empty_of_le hmn.le,sum_empty,norm_zero]; positivity

end Erdos972.VDC
