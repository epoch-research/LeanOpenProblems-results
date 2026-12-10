import Submission.Base

/-! # Finite descriptor budgets for the rolling-wall construction

Every prime factor `c` has a cheap hue alphabet, of size bounded by
`palette c ^ m ≤ p c ^ a`.  `profile_log` controls simultaneously all
root-pair and carry tests for the labels on a given sum layer; `tag_log`
controls the actual sizes of endpoint key alphabets. Neither estimate
contains the raw cyclic group sizes in the resulting leading term.
-/
namespace Erdos66.Roll.Budget30
open Finset Real
open scoped BigOperators

variable (M : Model)

private lemma upos (t : ℕ) : 0 < M.U t := by
  induction t with
  | zero => exact M.seed_pos
  | succ t ih => exact Nat.mul_pos ih (Nat.pow_pos (Nat.mul_pos (M.b_pos t) (M.prime_p t).pos))

lemma palette_pos (c : ℕ) : 0 < M.palette c := Nat.zero_lt_of_lt (M.hue_lt c 0 0)

lemma mul_wall_rad {l t : ℕ} (hlt : l ≤ t) :
    M.U l * (∏ c ∈ Ico l t, M.rad c) = M.U t := by
  induction t, hlt using Nat.le_induction with
  | base => simp
  | succ t h ih => rw [prod_Ico_succ_top h M.rad, ← mul_assoc, ih, Model.U]

lemma wall_product_eq (t : ℕ) :
    M.L t * ((∏ c ∈ M.wall t, M.b c) * M.den t)^2 = M.U t := by
  have h := mul_wall_rad M (M.left_le t)
  simpa [Model.L, Model.den, Model.rad, Model.wall, prod_pow, prod_mul_distrib] using h

private lemma sum_logs_range (t : ℕ) :
    (2:ℝ) * (∑ c ∈ range t, Real.log (M.p c)) ≤ Real.log (M.U t) := by
  induction t with
  | zero => simp [Model.U, Real.log_natCast_nonneg]
  | succ t ih =>
    have hU : (M.U t:ℝ) ≠ 0 := by exact_mod_cast (upos M t).ne'
    have hb : (M.b t:ℝ) ≠ 0 := by exact_mod_cast (M.b_pos t).ne'
    have hp : (M.p t:ℝ) ≠ 0 := by exact_mod_cast (M.prime_p t).pos.ne'
    rw [Model.U, Model.rad, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
      Real.log_mul hU (pow_ne_zero _ (mul_ne_zero hb hp)), Real.log_pow,
      Real.log_mul hb hp, sum_range_succ]
    push_cast
    linarith [Real.log_natCast_nonneg (M.b t)]

/-- A subset of old prime factors costs at most half of the integer period's logarithm. -/
lemma sum_logs_le {C : Finset ℕ} {t : ℕ} (h : C ⊆ range t) :
    (∑ c ∈ C, Real.log (M.p c)) ≤ Real.log (M.U t)/2 := by
  have hsub := sum_le_sum_of_subset_of_nonneg h (fun c _ _ => Real.log_natCast_nonneg (M.p c))
  linarith [sum_logs_range M t]

lemma sum_log_palette_le {C : Finset ℕ} {t H a : ℕ} (hC : C ⊆ range t) (hH : 0 < H)
    (hpal : ∀ c ∈ C, M.palette c ^ H ≤ M.p c ^ a) :
    (∑ c ∈ C, Real.log (M.palette c)) ≤ (a:ℝ)/(2*H) * Real.log (M.U t) := by
  have hcast : (0:ℝ) < H := by exact_mod_cast hH
  have hsum : (H:ℝ) * (∑ c ∈ C, Real.log (M.palette c)) ≤ (a:ℝ) * (∑ c ∈ C, Real.log (M.p c)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    have hcp : (0:ℝ) < M.palette c := by exact_mod_cast palette_pos M c
    have hval : (M.palette c:ℝ)^H ≤ (M.p c:ℝ)^a := by exact_mod_cast hpal c hc
    simpa [Real.log_pow] using Real.log_le_log (pow_pos hcp H) hval
  have hbase := mul_le_mul_of_nonneg_left (sum_logs_le M hC) (by positivity : 0 ≤ (a:ℝ))
  calc
    _ = ((H:ℝ) * (∑ c ∈ C, Real.log (M.palette c)))/H := by field_simp
    _ ≤ ((a:ℝ) * (Real.log (M.U t)/2))/H := div_le_div_of_nonneg_right (hsum.trans hbase) hcast.le
    _ = _ := by ring

/-- Local multiplicity count for all slope labels, initial carry choices and the
buffers seen in a target (cf. the concrete `Model.bad` and field-root profiles). -/
def profileFactor (c k : ℕ) := M.b c ^ 2 * (1+4*M.palette c^2)^(8*k) * 2^(4*k)

/-- Total raw endpoint descriptor cap. Slot position and epoch are outside this count. -/
def tagCap (C : Finset ℕ) := ∏ c ∈ C, M.b c ^ 2 * M.palette c

private lemma log_prod_nat (C : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ c ∈ C, 0 < f c) :
    Real.log (∏ c ∈ C, f c : ℕ) = ∑ c ∈ C, Real.log (f c) := by
  rw [Nat.cast_prod, Real.log_prod fun c hc => by exact_mod_cast (hf c hc).ne']

lemma profileFactor_pos (c k : ℕ) : 0 < profileFactor M c k := by
  have h := M.b_pos c
  unfold profileFactor
  positivity

lemma log_profileFactor_le {c k B : ℕ} (hb : M.b c ≤ B) :
    Real.log (profileFactor M c k) ≤
      2*Real.log B + (8*k:ℝ)*Real.log 5 + (4*k:ℝ)*Real.log 2 + (16*k:ℝ)*Real.log (M.palette c) := by
  have hbz : (M.b c:ℝ) > 0 := by exact_mod_cast M.b_pos c
  have hp : (1:ℝ) ≤ M.palette c := by exact_mod_cast palette_pos M c
  have hpz : (0:ℝ) < M.palette c := by linarith
  have hr := Real.log_le_log hbz (show (M.b c:ℝ) ≤ B by exact_mod_cast hb)
  have hbd : 1 + 4*(M.palette c:ℝ)^2 ≤ 5*(M.palette c:ℝ)^2 := by
    nlinarith [sq_nonneg ((M.palette c:ℝ)-1)]
  have hpos : (0:ℝ) < 1+4*(M.palette c:ℝ)^2 := by positivity
  have hl := Real.log_le_log hpos hbd
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hpz.ne'), Real.log_pow] at hl
  simp only [profileFactor, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast at hl ⊢
  nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0≤(8*k:ℝ))]

/-- Numerical entropy of a whole slice of actual field profiles. `k` is the larger of
the (comparable) label moduli, and `H` is a lower bound for the local hue depths. -/
lemma profile_log {C : Finset ℕ} {t H a B k : ℕ} (hC : C ⊆ range t)
    (hH : 0 < H) (hpal : ∀ c ∈ C, M.palette c ^ H ≤ M.p c ^ a) (hb : ∀ c ∈ C, M.b c ≤ B) :
    Real.log (∏ c ∈ C, profileFactor M c k : ℕ) ≤
      C.card*(2*Real.log B + (8*k:ℝ)*Real.log 5 + (4*k:ℝ)*Real.log 2) +
        ((8*k*a:ℝ)/H)*Real.log (M.U t) := by
  rw [log_prod_nat _ _ (fun c _ => profileFactor_pos M c k)]
  calc
    _ ≤ ∑ c ∈ C, ((2*Real.log B + (8*k:ℝ)*Real.log 5 + (4*k:ℝ)*Real.log 2) +
      (16*k:ℝ)*Real.log (M.palette c)) := sum_le_sum fun c hc => log_profileFactor_le M (hb c hc)
    _ = C.card*(2*Real.log B + (8*k:ℝ)*Real.log 5 + (4*k:ℝ)*Real.log 2) +
      (16*k:ℝ) * ∑ c ∈ C, Real.log (M.palette c) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
      ring
    _ ≤ _ := by
      have hl := mul_le_mul_of_nonneg_left (sum_log_palette_le M hC hH hpal) (by positivity : 0≤(16*k:ℝ))
      ring_nf at hl ⊢
      linarith

/-- Numerical entropy of endpoint key descriptors over any subset of the wall. -/
lemma tag_log {C : Finset ℕ} {t H a B : ℕ} (hC : C ⊆ range t)
    (hH : 0 < H) (hpal : ∀ c ∈ C, M.palette c ^ H ≤ M.p c ^ a) (hb : ∀ c ∈ C, M.b c ≤ B) :
    Real.log (tagCap M C) ≤ C.card*(2*Real.log B) + (a:ℝ)/(2*H)*Real.log (M.U t) := by
  unfold tagCap
  rw [log_prod_nat _ _ (fun c _ => Nat.mul_pos (Nat.pow_pos (M.b_pos c)) (palette_pos M c))]
  calc
    _ ≤ ∑ c ∈ C, (2*Real.log B + Real.log (M.palette c)) := by
      apply Finset.sum_le_sum
      intro c hc
      have hbz : (M.b c:ℝ)>0 := by exact_mod_cast M.b_pos c
      have hpz : (M.palette c:ℝ)>0 := by exact_mod_cast palette_pos M c
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [Real.log_mul (by positivity) hpz.ne', Real.log_pow]
      have hz := Real.log_le_log hbz (show (M.b c:ℝ) ≤ B by exact_mod_cast hb c hc)
      norm_num; linarith
    _ = C.card*(2*Real.log B) + ∑ c ∈ C, Real.log (M.palette c) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add_right (sum_log_palette_le M hC hH hpal) _


/-- Each bound from `profile_log` and `tag_log` has two costs: an utterly
stage-local constant, and a small multiple of log U. This numerical splitter
works with the actual margin log L of the target epoch (including neighbors). -/
lemma split_budget {K A H X T R F E : ℝ} (he : E ≤ K + (A / H)*X) (hH : 0 < H)
    (hxis : X ≤ R*T) (ha : 0 ≤ A) (ht : 0 ≤ T) (hf : 0 ≤ F)
    (hfix : F*K ≤ T) (hfrac : F*A*R ≤ H) : F*E ≤ 2*T := by
  have h₁ := mul_le_mul_of_nonneg_left he hf
  have h₂ := mul_le_mul_of_nonneg_left hxis (mul_nonneg hf (div_nonneg ha hH.le))
  have h₃ : F*(A/H)*R ≤ 1 := by
    have hz := (div_le_one hH).mpr hfrac
    calc
      _ = (F*A*R)/H := by ring
      _ ≤ _ := hz
  have h₄ := mul_le_mul_of_nonneg_right h₃ ht
  linarith only [h₁, h₂, h₄, hfix]

/-- Expected schedule application with `T = log L` and `R` = window size (`log U ≤ R T`);
the choice of later stage thresholds only enters `hfix`.  `F` may be a large
fixed reciprocal required by the neighbor-degree cutoff. -/
lemma profile_log_budget {C : Finset ℕ} {t H a B k : ℕ} (hC : C ⊆ range t)
    (hH : 0 < H) (hpal : ∀ c ∈ C, M.palette c ^ H ≤ M.p c ^ a) (hb : ∀ c ∈ C, M.b c ≤ B)
    {T R F : ℝ} (hu : Real.log (M.U t) ≤ R*T) (ht : 0≤T) (hf : 0≤F)
    (hfix : F*(C.card*(2*Real.log B + (8*k:ℝ)*Real.log 5 + (4*k:ℝ)*Real.log 2)) ≤ T)
    (hfrac : F*(8*k*a)*R ≤ H) :
    F * Real.log (∏ c ∈ C, profileFactor M c k : ℕ) ≤ 2*T :=
  split_budget (profile_log M hC hH hpal hb) (by exact_mod_cast hH) hu (by positivity)
    ht hf hfix hfrac

lemma tag_log_budget {C : Finset ℕ} {t H a B : ℕ} (hC : C ⊆ range t)
    (hH : 0 < H) (hpal : ∀ c ∈ C, M.palette c ^ H ≤ M.p c ^ a) (hb : ∀ c ∈ C, M.b c ≤ B)
    {T R F : ℝ} (hu : Real.log (M.U t) ≤ R*T) (ht : 0≤T) (hf : 0≤F)
    (hfix : F*(C.card*(2*Real.log B)) ≤ T) (hfrac : F*a*R ≤ 2*H) :
    F * Real.log (tagCap M C) ≤ 2*T := by
  apply split_budget (tag_log M hC hH hpal hb) _ hu (by positivity) ht hf hfix hfrac
  exact mul_pos (by norm_num) (by exact_mod_cast hH)


open Filter

/-- Envelopes valid also for the two preceding rounds. -/
def Kmax (j : ℕ) := 2^(j+1)
def Bmax (j : ℕ) := 2^(j+2)
def Hmin (j : ℕ) := 2^((j-2)+(j-2)/2+2)
def depthPenalty (d : ℕ) := 200*(d+2)^10

noncomputable def stageFixed (d j : ℕ) : ℝ :=
  (d+2 : ℝ) * (2*Real.log (Bmax j) + (8*Kmax j:ℝ)*Real.log 5 + (4*Kmax j:ℝ)*Real.log 2)

/-- One predicate added to the global slow clock, for coefficient `a` in
`palette(c)^H(c) ≤ p(c)^a`. Fix `d` before `j`, and fix `j` before `ell`. -/
def stageGood (a d j : ℕ) (ell : ℝ) : Prop :=
  0 ≤ ell ∧ 2*depthPenalty d*(8*Kmax j*a) ≤ Hmin j ∧
    ((2*depthPenalty d : ℕ):ℝ) * stageFixed d j ≤ ell

lemma Hmin_Kmax_eventually (m : ℕ) : ∀ᶠ j : ℕ in atTop, m*Kmax j ≤ Hmin j := by
  filter_upwards [eventually_ge_atTop (4*m+2)] with j hj
  have ht : 2*m ≤ 2^((j-2)/2) := (show 2*m ≤ (j-2)/2 by omega).trans
    ((j-2)/2).lt_two_pow_self.le
  have hx : (j-2)+(j-2)/2+2 = j + (j-2)/2 := by omega
  rw [Kmax, Hmin, hx, pow_succ, pow_add]
  nlinarith [Nat.mul_le_mul_left (2^j) ht]

lemma eventually_stageGood (a d : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ ell : ℝ in atTop, stageGood a d j ell := by
  filter_upwards [Hmin_Kmax_eventually (2*depthPenalty d*8*a)] with j hj
  filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop
    (((2*depthPenalty d : ℕ):ℝ) * stageFixed d j)] with ell he0 hbound
  exact ⟨he0, by convert! hj using 1; ring, hbound⟩

lemma stageFixed_dom {d j k : ℕ} {C : Finset ℕ} (hc : C.card ≤ d+2) (hk : k ≤ Kmax j) :
    C.card*(2*Real.log (Bmax j) + (8*k:ℝ)*Real.log 5 + (4*k:ℝ)*Real.log 2) ≤ stageFixed d j := by
  have h5 : (0:ℝ) ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hb := Real.log_natCast_nonneg (Bmax j)
  unfold stageFixed
  gcongr
  · exact_mod_cast hc

/-- A clock instance's per-factor profile log estimate for any nearby endpoint/sum.
`d` = current window-width upper bound, `j` = current round, `ell` = log N.
`C` can be the common wall, or the entire two-chart union (two spare positions).
- `hr` from monotonicity of U and `U top ≤ N`;
- `hpal`/`hb` from the factor menu and lookback-to-adjacent-round property. -/
lemma stage_profile_log {t d j k a : ℕ} {C : Finset ℕ} {ell : ℝ}
    (hg : stageGood a d j ell) (hC : C ⊆ range t) (hc : C.card ≤ d+2) (hk : k ≤ Kmax j)
    (hr : Real.log (M.U t) ≤ ell)
    (hpal : ∀ c ∈ C, M.palette c ^ Hmin j ≤ M.p c ^ a) (hb : ∀ c ∈ C, M.b c ≤ Bmax j) :
    Real.log (∏ c ∈ C, profileFactor M c k : ℕ) ≤ ell/(depthPenalty d) := by
  obtain ⟨he, hH, hfix⟩ := hg
  have hz : 0 < depthPenalty d := by unfold depthPenalty; positivity
  have hF : 0 ≤ ((2*depthPenalty d:ℕ):ℝ) := by positivity
  have hp : 2*depthPenalty d*(8*k*a) ≤ Hmin j := by
    exact (by gcongr : 2*depthPenalty d*(8*k*a) ≤ 2*depthPenalty d*(8*Kmax j*a)).trans hH
  have hl := profile_log_budget M hC (show 0<Hmin j by unfold Hmin; positivity) hpal hb
    (R:=1) (by simpa using hr) he hF ((mul_le_mul_of_nonneg_left (stageFixed_dom hc hk) hF).trans hfix)
    (by rw [mul_one]; exact_mod_cast hp)
  apply (le_div_iff₀ (show 0 < (depthPenalty d:ℝ) by exact_mod_cast hz)).mpr
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hl
  linarith

/-- Same-stage and intermediate remote *key descriptor* cost, without any boundary
or graph estimate assumption. Tiny compared even with ell·d^(-1/4). -/
lemma stage_tag_log {t d j a : ℕ} {C : Finset ℕ} {ell : ℝ}
    (hg : stageGood a d j ell) (hC : C ⊆ range t) (hc : C.card ≤ d+2)
    (hr : Real.log (M.U t) ≤ ell)
    (hpal : ∀ c ∈ C, M.palette c ^ Hmin j ≤ M.p c ^ a) (hb : ∀ c ∈ C, M.b c ≤ Bmax j) :
    Real.log (tagCap M C) ≤ ell/(depthPenalty d) := by
  have hk : (1:ℕ) ≤ Kmax j := Nat.one_le_pow _ _ (by decide)
  have ht := stage_profile_log M hg hC hc hk hr hpal hb
  refine le_trans (Real.log_le_log ?_ ?_) ht
  · have hp : 0 < tagCap M C := Finset.prod_pos fun c _ =>
      Nat.mul_pos (Nat.pow_pos (M.b_pos c)) (palette_pos M c)
    exact_mod_cast hp
  · exact_mod_cast (Finset.prod_le_prod' (s:=C) fun c _ => (show
      M.b c^2 * M.palette c ≤ profileFactor M c 1 by
        unfold profileFactor
        have hpos := palette_pos M c
        have h1 : M.palette c ≤ 1 + 4*M.palette c^2 := by nlinarith
        have h2 : 1 + 4*M.palette c^2 ≤ (1+4*M.palette c^2)^(8*1) :=
          Nat.le_self_pow (by decide) _
        have hu := Nat.mul_le_mul_left (M.b c^2) (h1.trans h2)
        exact hu.trans (by simp only [Nat.mul_one]; omega)))

end Erdos66.Roll.Budget30
