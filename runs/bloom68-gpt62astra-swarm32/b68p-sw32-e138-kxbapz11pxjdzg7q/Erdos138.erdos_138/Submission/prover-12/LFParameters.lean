import FormalConjecturesUtil

/-! # Parameter slack for a large-radix progression coloring

All the density and height constants below are chosen before the progression length `k`.
The progression length is `n¹⁶`, the height is `n³`, and the bound on the number of
bad distinct prime divisors is `J = O_A(n²)`.
-/

namespace Erdos138.LF
open Filter Real
open scoped Topology

/-- Reciprocal integer Bernoulli parameters may be chosen as small as necessary, first F,
then G, and independently of the dimension. -/
lemma exists_density_denoms (C K : ℝ) :
    ∃ F G : ℕ, 2 ≤ F ∧ 2 ≤ G ∧ K*C < Real.log F ∧ K*(F:ℝ)*C < Real.log G := by
  obtain ⟨F,hF⟩ := exists_nat_gt (max (2:ℝ) (exp (K*C)))
  obtain ⟨G,hG⟩ := exists_nat_gt (max (2:ℝ) (exp (K*F*C)))
  have hf : (2:ℝ) < F := lt_of_le_of_lt (le_max_left ..) hF
  have hg : (2:ℝ) < G := lt_of_le_of_lt (le_max_left ..) hG
  refine ⟨F,G,by exact_mod_cast hf.le,by exact_mod_cast hg.le,?_,?_⟩
  · exact (lt_log_iff_exp_lt (by linarith)).2 ((le_max_right ..).trans_lt hF)
  · exact (lt_log_iff_exp_lt (by linarith)).2 ((le_max_right ..).trans_lt hG)

/-- Exponential slack absorbs any one fixed polynomial overhead, with an arbitrary
constant in front independent of `k`. -/
lemma eventually_poly_exp_lt {a b : ℝ} (hab : a < b) (A : ℝ) (D : ℕ) :
    ∀ᶠ k : ℕ in atTop, A*(k:ℝ)^D*exp (a*k) < exp (b*k) := by
  have H := (tendsto_exp_mul_div_rpow_atTop (D:ℝ) (b-a) (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [H.eventually_gt_atTop A, eventually_gt_atTop 0] with k hk hkpos
  change A < exp ((b-a)*k) / (k:ℝ)^(D:ℝ) at hk
  rw [rpow_natCast] at hk
  have h' := (lt_div_iff₀ (by positivity : 0 < (k:ℝ)^D)).mp hk
  calc
    _ < exp ((b-a)*k) * exp (a*k) := mul_lt_mul_of_pos_right h' (exp_pos _)
    _ = _ := by rw [← exp_add]; ring_nf


/-- Counts negligible on the `exp(n^e)` scale; useful independently of all progression
geometry. Counts need not be positive. -/
def SmallCat (e : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ exp (ε*(n:ℝ)^e)

lemma SmallCat.mono {f g : ℕ→ℕ} {e : ℕ} (h : SmallCat e g)
    (he : ∀ᶠ n in atTop, f n ≤ g n) : SmallCat e f := by
  intro ε hε
  filter_upwards [h ε hε,he] with n hn hd using (Nat.cast_le.mpr hd).trans hn

lemma SmallCat.weaken {f : ℕ→ℕ} {e d : ℕ} (h : SmallCat e f) (hd : e≤d) : SmallCat d f := by
  intro ε hε
  filter_upwards [h ε hε,eventually_ge_atTop 1] with n hn hpos
  exact hn.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hpos) hd) hε.le))

lemma smallCat_poly {e:ℕ} (he : 0<e) (A D:ℕ) : SmallCat e (fun n => A*n^D) := by
  apply SmallCat.weaken (e:=1) _ he
  intro ε hε
  filter_upwards [eventually_poly_exp_lt (a:=0) hε (A:ℝ) D] with n hn
  simpa using hn.le

lemma smallCat_const {e:ℕ} (he : 0<e) (A:ℕ) : SmallCat e (fun _ => A) := by
  simpa using smallCat_poly he A 0

lemma SmallCat.mul {f g:ℕ→ℕ} {e:ℕ} (hf:SmallCat e f) (hg:SmallCat e g) :
    SmallCat e (fun n => f n * g n) := by
  intro ε hε
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity)] with n h1 h2
  push_cast
  calc
    _ ≤ exp (ε/2*(n:ℝ)^e) * exp (ε/2*(n:ℝ)^e) := mul_le_mul h1 h2 (by positivity) (exp_pos _).le
    _ = _ := by rw [←exp_add]; ring_nf

lemma SmallCat.expPow {f:ℕ→ℕ} {e:ℕ} (hf:SmallCat e f) (s:ℕ) :
    SmallCat (e+s) (fun n => f n ^ (n^s)) := by
  intro ε hε
  filter_upwards [hf ε hε] with n hn
  push_cast
  calc
    _ ≤ exp (ε*n^e) ^ (n^s) := pow_le_pow_left₀ (by positivity) hn _
    _ = _ := by rw [← exp_nat_mul,Nat.cast_pow,pow_add]; ring_nf

lemma SmallCat.pow {f:ℕ→ℕ} {e:ℕ} (hf:SmallCat e f) (s:ℕ) :
    SmallCat e (fun n => (f n)^s) := by
  cases s with
  | zero => intro ε hε; filter_upwards with n; simp; positivity
  | succ s =>
    intro ε hε
    have hpos : (0:ℝ)<s+1 := by positivity
    filter_upwards [hf (ε/(s+1)) (by positivity)] with n hn
    push_cast
    calc
      _ ≤ exp (ε/(s+1)*n^e) ^ (s+1) := pow_le_pow_left₀ (by positivity) hn _
      _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; field_simp

lemma SmallCat.add {f g:ℕ→ℕ} {e:ℕ} (he : 0<e) (hf:SmallCat e f) (hg:SmallCat e g) :
    SmallCat e (fun n => f n + g n) := by
  intro ε hε
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity),smallCat_const he 2 (ε/2) (by positivity)] with n h1 h2 h3
  push_cast
  calc
    _ ≤ 2* exp (ε/2*n^e) := by linarith
    _ ≤ exp (ε/2*n^e) * exp (ε/2*n^e) := by gcongr; exact_mod_cast h3
    _ = _ := by rw [←exp_add]; ring_nf

lemma smallCat_of_exp_le {e:ℕ} {C : ℝ} {f:ℕ→ℕ}
    (h : ∀ᶠ n:ℕ in atTop, (f n:ℝ) ≤ exp (C*(n:ℝ)^e)) : SmallCat (e+1) f := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (C/ε)
  filter_upwards [h,eventually_ge_atTop N] with n hn hn'
  apply hn.trans (exp_le_exp.mpr ?_)
  have hge : C ≤ ε*n := by nlinarith [(div_lt_iff₀ hε).mp hN, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn' : (N:ℝ)≤n) hε.le]
  rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hge (by positivity : 0≤(n:ℝ)^e)]


/-- Variable-height parameters; `n` is the subsequence index, not the interval endpoint. -/
def stageLen (n : ℕ) := n^16
def stageHeight (n : ℕ) := n^3
def stageThreshold (n : ℕ) := n^4
def stageMod (n : ℕ) := 4*(stageLen n)^2+1
def stageRadix (A n : ℕ) := 1+stageMod n*2^(A*n^13)
def stageJ (A n : ℕ) := (4*A+7)*n^2

lemma stage_coprime (A n:ℕ) : (stageRadix A n).Coprime (stageMod n) :=
  (Nat.coprime_add_mul_left_left ..).2 (Nat.coprime_one_left _)

lemma stage_mod_gt (n : ℕ) : 2 * stageLen n ^ 2 < stageMod n := by unfold stageMod; omega

lemma stage_mod_pos (n : ℕ) : 0 < stageMod n := by unfold stageMod; positivity

lemma stage_radix_ge_two (A n:ℕ) : 2 ≤ stageRadix A n := by
  have := stage_mod_pos n
  have hp : 0 < stageMod n * 2^(A*n^13) := by positivity
  unfold stageRadix; omega

lemma stage_width_lower (A n:ℕ) : 2^(A*stageLen n) ≤ stageRadix A n ^ stageHeight n := by
  have mh := stage_mod_pos n
  have h : 2^(A*n^13) ≤ stageRadix A n := by
    unfold stageRadix
    have := Nat.mul_le_mul_right (2^(A*n^13)) (show 1 ≤ stageMod n by omega)
    simpa using (show 1*2^(A*n^13) ≤ 1 + stageMod n*2^(A*n^13) by omega)
  convert Nat.pow_le_pow_left h (stageHeight n) using 1
  rw [← pow_mul]; unfold stageHeight stageLen; ring_nf

lemma stageModSmall : SmallCat 1 stageMod := by
  apply SmallCat.mono (smallCat_poly (by decide : 0<1) 5 32)
  filter_upwards [eventually_ge_atTop 1] with n hn
  unfold stageMod stageLen
  have h : 1 ≤ n^32 := Nat.one_le_pow _ _ hn
  calc
    4*(n^16)^2+1 ≤ 4*(n^16)^2+n^32 := by omega
    _ = _ := by ring

lemma stage_radix_upper (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, (stageRadix A n:ℝ) ≤ exp (((A:ℝ)+1)*(n:ℝ)^13) := by
  have h := (stageModSmall.add (by decide) (smallCat_const (by decide) 1)).weaken (by decide : 1≤13)
  filter_upwards [h 1 one_pos] with n hn
  simp only [Nat.cast_add, Nat.cast_one, one_mul] at hn
  unfold stageRadix
  push_cast
  have hpow : 1 ≤ (2:ℝ)^(A*n^13) := one_le_pow₀ (by norm_num)
  have hpow' : (2:ℝ) ^ (A*n^13) ≤ exp ((A:ℝ)*(n:ℝ)^13) := by
    calc
      _ ≤ exp 1 ^ (A*n^13) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [←exp_nat_mul]; push_cast; rw [mul_one]
  calc
    _ ≤ ((stageMod n:ℝ)+1) * 2^(A*n^13) := by linarith
    _ ≤ exp ((n:ℝ)^13) * exp ((A:ℝ)*n^13) := mul_le_mul hn hpow' (by positivity) (exp_pos _).le
    _ = _ := by rw [←exp_add]; ring_nf

lemma small_stageRadix (A:ℕ) : SmallCat 14 (stageRadix A) :=
  smallCat_of_exp_le (stage_radix_upper A)

lemma stage_gamma_upper (A:ℕ) : ∀ᶠ n:ℕ in atTop,
    ((stageHeight n * (stageLen n)^2 * stageRadix A n^2:ℕ):ℝ) ≤ exp ((4*(A:ℝ)+6)*n^13) := by
  have p : SmallCat 13 (fun n : ℕ => stageHeight n * stageLen n^2) := by
    convert smallCat_poly (by decide : 0<13) 1 35 using 1
    funext n; unfold stageHeight stageLen; ring
  filter_upwards [stage_radix_upper A, p 1 one_pos] with n hb hp
  push_cast at hp ⊢
  simp only [one_mul] at hp
  calc
    _ ≤ exp ((n:ℝ)^13) * exp (((A:ℝ)+1)*n^13)^2 := by gcongr
    _ = exp ((2*(A:ℝ)+3)*n^13) := by rw [sq,←exp_add,←exp_add]; ring_nf
    _ ≤ _ := by apply exp_le_exp.mpr; apply mul_le_mul_of_nonneg_right _ (by positivity); linarith

lemma stage_width_sq_upper (A:ℕ) : ∀ᶠ n:ℕ in atTop,
    (((stageRadix A n ^ stageHeight n)^2:ℕ):ℝ) ≤ exp ((4*(A:ℝ)+6)*(n:ℝ)^16) := by
  filter_upwards [stage_radix_upper A] with n hb
  push_cast
  calc
    _ ≤ (exp (((A:ℝ)+1)*n^13) ^ (stageHeight n)) ^ 2 := by gcongr
    _ = exp ((2*(A:ℝ)+2)*n^16) := by rw [←exp_nat_mul, sq, ←exp_add]; unfold stageHeight; push_cast; ring_nf
    _ ≤ _ := by apply exp_le_exp.mpr; apply mul_le_mul_of_nonneg_right _ (by positivity); linarith


/-- Tuning both masks costs only constants: the first mask is rare on all
`exp(D*k)` upper probes, as is the second at a finer density threshold. -/
lemma exists_flip_densities {D σ : ℝ} (hD : 0 ≤ D) (hσ : 0 < σ) :
    ∃ δF δG : ℝ, 0 < δF ∧ δF ≤ 1/2 ∧ 0 < δG ∧ δG ≤ 1/2 ∧
      D+2 ≤ (σ/16)*log (1/δF) ∧ D+2 ≤ ((δF/8)*σ/16)*log (1/δG) := by
  obtain ⟨F,G,hF,hG,f,g⟩ := exists_density_denoms (D+3) (128/σ)
  have f2 : (2:ℝ) ≤ F := by exact_mod_cast hF
  have g2 : (2:ℝ) ≤ G := by exact_mod_cast hG
  have f0 : (0:ℝ)<F := by linarith
  have g0 : (0:ℝ)<G := by linarith
  refine ⟨1/F,1/G,by positivity,by gcongr,by positivity,by gcongr,?_,?_⟩
  · simp only [one_div_one_div]; field_simp at f ⊢; linarith
  · simp only [one_div_one_div]; field_simp at g ⊢; nlinarith

/-- Uniform upper+lower budget for `exists_sparse_mask`; the catalog sizes may depend
on local choices at `n`.  A probe of length at least `l*n^e` costs `exp(-δ*l*n^e/4)`.
It suffices for its catalog to belong to `SmallCat e`. -/
lemma eventual_mask_budget {e : ℕ} (he:0<e) {D u δ l : ℝ} (hδ:0<δ) (hl:0<l)
    (hu:D+2≤u*log (1/δ)) : ∀ᶠ n : ℕ in atTop, ∀ H I : ℕ,
    (H:ℝ) ≤ exp (D*(n:ℝ)^16) → (I:ℝ) ≤ exp ((δ*l/8)*(n:ℝ)^e) →
    (H:ℝ)*exp ((stageLen n:ℝ) - (u*stageLen n)*log (1/δ)) +
      2*(I:ℝ)*exp (-(δ*(l*(n:ℝ)^e)/4)) < 1 := by
  filter_upwards [smallCat_const (by decide : 0<16) 4 1 one_pos,
    smallCat_const he 8 (δ*l/8) (by positivity)] with n h4 h8
  simp only [one_mul,Nat.cast_ofNat] at h4 h8
  intro H I hH hI
  have high : (H:ℝ) * exp ((stageLen n:ℝ) - (u*stageLen n)*log (1/δ)) ≤ 1/4 := by
    unfold stageLen; push_cast
    calc
      _ ≤ exp (D*n^16) * exp ((n:ℝ)^16-u*n^16*log (1/δ)) := by gcongr
      _ ≤ exp (-((n:ℝ)^16)) := by
        rw [←exp_add]; apply exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (n:ℝ)^16)]
      _ ≤ _ := by rw [exp_neg,←one_div]; gcongr
  have low : 2*(I:ℝ)*exp (-(δ*(l*(n:ℝ)^e)/4)) ≤ 1/4 := by
    calc
      _ ≤ 2*exp ((δ*l/8)*(n:ℝ)^e) *exp (-(δ*(l*(n:ℝ)^e)/4)) := by gcongr
      _ = 2*exp (-((δ*l/8)*(n:ℝ)^e)) := by rw [mul_assoc,←exp_add]; ring_nf
      _ ≤ 2*(1/8) := by rw [exp_neg,←one_div]; gcongr
      _ = _ := by norm_num
  linarith

lemma eventual_primary_budget : ∀ᶠ n : ℕ in atTop, ∀ I:ℕ,
    (I:ℝ) ≤ exp ((n:ℝ)^4/16) → 2*(I:ℝ)*exp (-(((1/2:ℝ)*stageThreshold n)/4)) < 1 := by
  filter_upwards [smallCat_const (by decide : 0<4) 4 (1/16) (by norm_num)] with n hn
  intro I hI
  unfold stageThreshold; push_cast
  calc
    _ ≤ 2*exp ((n:ℝ)^4/16)*exp (-(1 / 2 * (n:ℝ)^4 / 4)) := by gcongr
    _ = 2 / exp ((1/16)*(n:ℝ)^4) := by rw [mul_assoc,←exp_add,show (n:ℝ)^4/16 + -(1/2*(n:ℝ)^4/4) = -((1/16)*(n:ℝ)^4) by ring, exp_neg]; simp only [div_eq_mul_inv]
    _ < _ := by apply (div_lt_one (exp_pos _)).mpr; norm_num at hn; linarith

lemma stage_f_length (n:ℕ) (hn:0<n) : (stageLen n:ℝ)/(20*stageThreshold n) = (1/20)*(n:ℝ)^12 := by
  unfold stageLen stageThreshold; push_cast; field_simp

lemma stage_g_length (A n:ℕ) (hn:0<n) (σ:ℝ) : σ*(stageLen n:ℝ)/(16*stageJ A n) =
    (σ/(16*(4*(A:ℝ)+7)))*(n:ℝ)^14 := by
  unfold stageLen stageJ; push_cast; field_simp

end Erdos138.LF
