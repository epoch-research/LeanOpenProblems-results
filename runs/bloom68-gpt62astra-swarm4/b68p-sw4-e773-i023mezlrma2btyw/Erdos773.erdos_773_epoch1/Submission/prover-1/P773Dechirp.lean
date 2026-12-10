import Submission.P773Glue
import Submission.P773NativeData

/-!
# From a dense affine strip of genuine derivative peaks to a real quadratic chirp

We use the ordinary, unnormalized integer ambiguity sum `MidpointCombGram773.amb`.
Both the input ordinates and the output phases are real. All Fourier sums in the
proof are finite; the auxiliary sampling grid is only used for orthogonality.

* `common_peaks`: choose one ordinate per horizontal, undo its integer alias,
  and freeze a residual bin of width `1/(128KN)` after dechirping at `σ/2`.
* `amb_horizontal_parseval`: exact two-factor Parseval for the cropped native
  ambiguity, with an arbitrary real residual frequency.
* `strip_chirp`: one coefficient with `N ≤ K^9 * ‖chirp sum‖`, for all `N>0`.
  `strip_chirp_uniform` quantifies the exponent first and also covers `N=0`.
-/
namespace P773Dechirp
noncomputable section
open Finset MidpointCombGram773
open scoped ComplexConjugate
local notation "ibox" => MidpointCombGram773.box

private theorem box_card (N : ℕ) : (ibox N).card = 2*N+1 := by
  rw [MidpointCombGram773.box, Int.card_Icc]; omega

private theorem box_abs {N : ℕ} {x : ℤ} (hx : x ∈ ibox N) : |(x:ℝ)| ≤ N := by
  exact_mod_cast abs_le.mpr (mem_Icc.mp hx)

private theorem norm_e (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- Lipschitz estimate for the literal `exp(2πit)` character. -/
theorem e_lipschitz (t s : ℝ) : ‖e t - e s‖ ≤ 8*|t-s| := by
  rw [show e t - e s = (e (t-s)-1)*e s by rw [sub_mul, ←e_add, sub_add_cancel, one_mul],
    norm_mul, norm_e, mul_one]
  have h : ‖e (t-s)-1‖ ≤ ‖2*Real.pi*(t-s)‖ := by
    unfold e; rw [mul_comm _ Complex.I]; exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _))

/-- Adding an integer to the real ordinate does not change the ambiguity sum. -/
theorem amb_add_int (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (t : ℝ) (z : ℤ) :
    amb N f h (t+z) = amb N f h t := by
  apply sum_congr rfl
  intro x _
  rw [show -(t+(z:ℝ))*(x:ℝ) = -t*x + ((-(z*x):ℤ):ℝ) by push_cast; ring,
    e_add, e_int, mul_one]

/-- An ordinate perturbation acts on the *original* cropped waveform. -/
theorem amb_lipschitz (N : ℕ) (f : ℤ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (h : ℤ) (t s : ℝ) :
    ‖amb N f h t - amb N f h s‖ ≤ (2*(N:ℝ)+1)*(8*N*|t-s|) := by
  unfold amb
  rw [←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ (ibox N).card • (8*(N:ℝ)*|t-s|) := by
      apply sum_le_card_nsmul
      intro x hx
      rw [←mul_sub, norm_mul]
      have ha : ‖f (x+h)*conj (f x)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj]; simpa using mul_le_mul (hf (x+h)) (hf x) (norm_nonneg _) zero_le_one
      have he := e_lipschitz (-t*(x:ℝ)) (-s*(x:ℝ))
      rw [show -t*(x:ℝ)- -s*x = -(x*(t-s)) by ring, abs_neg, abs_mul] at he
      calc
        _ ≤ 1*(8*(|(x:ℝ)| * |t-s|)) := mul_le_mul ha he (norm_nonneg _) zero_le_one
        _ ≤ 8*N*|t-s| := by rw [one_mul, ←mul_assoc]; gcongr; exact box_abs hx
    _ = _ := by rw [box_card, nsmul_eq_mul]; push_cast; ring

/-- Dechirp without circularly shifting, wrapping, or extending the integer slot. -/
def dechirp (a : ℝ) (f : ℤ → ℂ) (x : ℤ) : ℂ := f x * e (-a*(x:ℝ)^2)

theorem slot_dechirp {N : ℕ} {f : ℤ → ℂ} (hf : P773Native.slot N f) (a : ℝ) :
    P773Native.slot N (dechirp a f) := by
  refine ⟨fun x => ?_,fun x hx => ?_⟩
  · simpa [dechirp, norm_mul, norm_e] using hf.1 x
  · simp [dechirp,hf.2 x hx]

/-- Exact quadratic differentiation, including the horizontal phase factor. -/
theorem amb_dechirp (N : ℕ) (f : ℤ → ℂ) (a : ℝ) (h : ℤ) (c : ℝ) :
    amb N (dechirp a f) h c = e (-a*(h:ℝ)^2) * amb N f h (2*a*h+c) := by
  simp only [amb, dechirp, map_mul, conj_e, mul_sum]
  apply sum_congr rfl
  intro x _
  have hh : e (-a*((x+h:ℤ):ℝ)^2)*e (-(-a*(x:ℝ)^2))*e (-c*(x:ℝ)) =
      e (-a*(h:ℝ)^2)*e (-(2*a*h+c)*(x:ℝ)) := by
    simp only [←e_add]; congr 1; push_cast; ring
  linear_combination (f (x+h)*conj (f x)) * hh

/-- Choose one true marked ordinate on each horizontal, remove its integer
alias, then pigeonhole its residual in bins of width `1/(128*K*N)`.
There is no graph, degree, or horizontal-support hypothesis on `X`. -/
theorem common_offset {N K : ℕ} (hN : 0<N) (hK : 0<K) {X : Finset (ℤ × ℝ)} {σ lam : ℝ}
    (dense : N ≤ K*(P773Glue.horizontals (P773Glue.strip X σ lam ((K:ℝ)/N))).card) :
    ∃ (c : ℝ) (H : Finset ℤ), N ≤ 257*K^3*H.card ∧ ∀ h ∈ H,
      ∃ y : ℝ, (h,y) ∈ X ∧ ∃ z : ℤ, |y-z-(σ*(h:ℝ)+c)| < 1/(128*(K:ℝ)*N) := by
  classical
  let S := P773Glue.strip X σ lam ((K:ℝ)/N)
  let A := P773Glue.horizontals S
  have liftMark (h : ℤ) (hh : h ∈ A) : ∃ y : ℝ, (h,y) ∈ X ∧
      ∃ z : ℤ, |y-σ*(h:ℝ)-lam-z| ≤ (K:ℝ)/N := by
    obtain ⟨⟨_,y⟩,hp,rfl⟩ := mem_image.mp hh
    exact ⟨y,(mem_filter.mp hp).1,P773Glue.strip_spec hp⟩
  choose! y hy z hz using liftMark
  let r (h : ℤ) := y h-σ*(h:ℝ)-lam-z h
  let D : ℝ := 128*(K:ℝ)*N
  have hD : 0 < D := by dsimp [D]; positivity
  let col (h : ℤ) := ⌊r h*D⌋
  have hD' : (K:ℝ)/N*D = 128*(K:ℝ)^2 := by dsimp [D]; field_simp
  have hcol (h : ℤ) (hh : h∈A) : col h ∈ ibox (128*K^2) := by
    have hr : |r h| ≤ (K:ℝ)/N := hz h hh
    have hr' : |r h*D| ≤ 128*(K:ℝ)^2 := by
      rw [abs_mul,abs_of_pos hD,←hD']; exact mul_le_mul_of_nonneg_right hr hD.le
    refine mem_Icc.mpr ⟨Int.le_floor.mpr ?_,Int.floor_le_iff.mpr ?_⟩
    · push_cast; exact (abs_le.mp hr').1
    · push_cast; linarith [(abs_le.mp hr').2]
  have hnon : (ibox (128*K^2)).Nonempty := ⟨0,mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg _),Int.natCast_nonneg _⟩⟩
  obtain ⟨u,_,H,hH,hsize,hu⟩ := P773Glue.popular hnon col hcol
  have hcard : (ibox (128*K^2)).card ≤ 257*K^2 := by
    rw [box_card]; have : 0<K^2 := by positivity
    omega
  refine ⟨lam+(u:ℝ)/D,H,?_,fun h hh => ⟨y h, hy h (hH hh), z h, ?_⟩⟩
  · calc N ≤ K*A.card := dense
         _ ≤ K*((ibox (128*K^2)).card*H.card) := Nat.mul_le_mul_left K hsize
         _ ≤ K*((257*K^2)*H.card) := Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ hcard)
         _ = _ := by ring
  · have hc : ⌊r h*D⌋ = u := hu h hh
    have hlo := Int.floor_le (r h*D); have hhi := Int.lt_floor_add_one (r h*D)
    rw [hc] at hlo hhi
    change |y h-z h-(σ*(h:ℝ)+(lam+(u:ℝ)/D))| < 1/D
    rw [show y h-z h-(σ*(h:ℝ)+(lam+(u:ℝ)/D)) = (r h*D-u)/D by
      dsimp [r]; field_simp; ring, abs_div, abs_of_pos hD, abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact (div_lt_div_iff_of_pos_right hD).mpr (by linarith)

/-- Many distinct integer displacements remain large for the same dechirped
function at the same (unrestricted real) offset. -/
theorem common_peaks {N K : ℕ} (hN : 0<N) (hK : 0<K) {f : ℤ → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {X : Finset (ℤ × ℝ)} {σ lam : ℝ}
    (peak : ∀ p ∈ X, (N:ℝ)/K ≤ ‖amb N f p.1 p.2‖)
    (dense : N ≤ K*(P773Glue.horizontals (P773Glue.strip X σ lam ((K:ℝ)/N))).card) :
    ∃ (c : ℝ) (H : Finset ℤ), N ≤ 257*K^3*H.card ∧
      ∀ h ∈ H, (N:ℝ)/(2*K) ≤ ‖amb N (dechirp (σ/2) f) h c‖ := by
  obtain ⟨c,H,hsize,hH⟩ := common_offset hN hK dense
  refine ⟨c,H,hsize,fun h hh => ?_⟩
  obtain ⟨y,hy,z,hz⟩ := hH h hh
  have hp : (N:ℝ)/K ≤ ‖amb N f h y‖ := peak (h,y) hy
  have per : amb N f h y = amb N f h (y-z) := by
    simpa using amb_add_int N f h (y-z) z
  rw [per] at hp
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have err : (2*(N:ℝ)+1)*(8*N*|y-z-(σ*h+c)|) ≤ (N:ℝ)/(2*K) := calc
    _ ≤ (3*(N:ℝ))*(8*N*(1/(128*(K:ℝ)*N))) := by gcongr; linarith
    _ ≤ _ := by field_simp; nlinarith
  have hl := (norm_sub_norm_le (amb N f h (y-z)) (amb N f h (σ*h+c))).trans
    ((amb_lipschitz N f hf h (y-z) (σ*h+c)).trans err)
  rw [amb_dechirp,norm_mul,norm_e,one_mul,show 2*(σ/2)*(h:ℝ)+c = σ*h+c by ring]
  have half : (N:ℝ)/K = N/(2*K)+N/(2*K) := by field_simp; ring
  linarith only [hp, hl, half]

/-- Exact Parseval for an arbitrary non-wrapping finite set of integer modes.
The transform `trig` has the negative-exponent convention and is unnormalized. -/
theorem grid_parseval (S : Finset ℤ) (g : ℤ → ℂ) (L : ℕ)
    (hL : ∀ k ∈ S, ∀ m ∈ S, |m-k| < (L:ℤ)) :
    (∑ j ∈ range L, ‖trig S g ((j:ℝ)/L)‖^2) = (L:ℝ)*∑ k ∈ S, ‖g k‖^2 := by
  have h := grid_translate S g 0 L hL
  simp only [add_zero, Complex.mul_conj, zero_mul, e_zero, mul_one] at h
  apply Complex.ofReal_inj.mp
  simpa only [Complex.sq_norm, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using h

private theorem box_spacing {N L : ℕ} (hL : 2*N<L) (k : ℤ) (hk : k∈ibox N) (m : ℤ) (hm : m∈ibox N) :
    |m-k| < (L:ℤ) := by
  simp only [MidpointCombGram773.box,mem_Icc] at hk hm
  exact abs_lt.mpr ⟨by omega,by omega⟩

/-- Nonzero ambiguity coefficients force the displacement into `[-2N,2N]`. -/
theorem amb_support {N : ℕ} {g : ℤ → ℂ} (hs : ∀ x, x ∉ ibox N → g x = 0) {h : ℤ} {c : ℝ}
    (hh : amb N g h c ≠ 0) : h ∈ ibox (2*N) := by
  obtain ⟨x,hx,hv⟩ := exists_ne_zero_of_sum_ne_zero hh
  have hy : x+h ∈ ibox N := by by_contra hy; simp [hs _ hy] at hv
  simp only [MidpointCombGram773.box,mem_Icc,Nat.cast_mul,Nat.cast_ofNat] at hx hy ⊢
  omega

/-- Fourier transform in the **integer displacement**, at any real frequency.
The change of variables `n=x+h` is justified on the actual support, not modulo L. -/
theorem amb_transform {N : ℕ} {g : ℤ → ℂ} (hs : ∀ x, x ∉ ibox N → g x = 0) (c t : ℝ) :
    trig (ibox (2*N)) (fun h => amb N g h c) t = trig (ibox N) g t * conj (trig (ibox N) g (t-c)) := by
  unfold trig
  rw [map_sum,mul_sum]
  simp only [amb,sum_mul,map_mul,conj_e]
  rw [sum_comm (s:=ibox (2*N)) (t:=ibox N)]
  apply sum_congr rfl
  intro x hx
  let F (h : ℤ) := g (x+h)*conj (g x)*e (-c*(x:ℝ))*e (-t*(h:ℝ))
  have rr := recrop (ibox (2*N)) (ibox N) (Equiv.addLeft x) F (by
    intro h hh
    have hy : x+h ∈ ibox N := by by_contra hy; simp [F,hs _ hy] at hh
    refine ⟨?_,hy⟩
    simp only [MidpointCombGram773.box,mem_Icc,Nat.cast_mul,Nat.cast_ofNat] at hx hy ⊢
    omega)
  change (∑ h ∈ ibox (2*N), F h) = _
  rw [rr]
  apply sum_congr rfl
  intro n _
  change g (x+(-x+n))*conj (g x)*e (-c*(x:ℝ))*e (-t*((-x+n:ℤ):ℝ)) = _
  rw [show x+(-x+n)=n by abel]
  have he : e (-c*(x:ℝ))*e (-t*((-x+n:ℤ):ℝ)) = e (-t*(n:ℝ))*e (-(-(t-c)*(x:ℝ))) := by
    rw [←e_add,←e_add]; congr 1; push_cast; ring
  linear_combination (g n*conj (g x)) * he

/-- Exact finite cross-correlation Parseval with a real, not necessarily rational,
modulation `c`. Only distinct integer modes in the same crop need separation. -/
theorem amb_horizontal_parseval {N L : ℕ} (hL : 4*N<L) {g : ℤ → ℂ}
    (hs : ∀ x, x ∉ ibox N → g x = 0) (c : ℝ) :
    (L:ℝ)*(∑ h ∈ ibox (2*N), ‖amb N g h c‖^2) =
      ∑ j ∈ range L, ‖trig (ibox N) g ((j:ℝ)/L)‖^2 * ‖trig (ibox N) g ((j:ℝ)/L-c)‖^2 := by
  rw [←grid_parseval (ibox (2*N)) (fun h => amb N g h c) L (box_spacing (by omega))]
  simp only [amb_transform hs, norm_mul, Complex.norm_conj, mul_pow]

/-- An actual single real Fourier coefficient bounds the entire horizontal
energy. This is Parseval twice, not an assumption about an inverse/energy norm. -/
theorem amb_energy_le_peak {N : ℕ} {g : ℤ → ℂ} (hs : ∀ x, x ∉ ibox N → g x = 0) (c : ℝ) :
    ∃ b : ℝ, (∑ h ∈ ibox (2*N), ‖amb N g h c‖^2) ≤
      ‖trig (ibox N) g b‖^2 * ∑ n ∈ ibox N, ‖g n‖^2 := by
  let L := 8*N+1
  have hL : 4*N < L := by dsimp [L]; omega
  have hL0 : 0 < L := by omega
  obtain ⟨j,_,hj⟩ := (range L).exists_max_image (fun i : ℕ => ‖trig (ibox N) g ((i:ℝ)/L-c)‖^2)
    ⟨0,mem_range.mpr hL0⟩
  refine ⟨(j:ℝ)/L-c, le_of_mul_le_mul_left (a:=(L:ℝ)) ?_ (by positivity)⟩
  calc
    _ = _ := amb_horizontal_parseval hL hs c
    _ ≤ ∑ i ∈ range L, ‖trig (ibox N) g ((i:ℝ)/L)‖^2 * ‖trig (ibox N) g ((j:ℝ)/L-c)‖^2 := by
      apply sum_le_sum; intro i hi; exact mul_le_mul_of_nonneg_left (hj i hi) (sq_nonneg _)
    _ = _ := by rw [←sum_mul,grid_parseval _ _ L (box_spacing (by omega))]; ring

/-- The Fourier coefficients of the dechirped slot are precisely the requested
real chirp correlations (one quadratic coefficient, one linear coefficient). -/
theorem trig_dechirp (N : ℕ) (f : ℤ → ℂ) (a b : ℝ) : trig (ibox N) (dechirp a f) b =
    ∑ n ∈ ibox N, f n * e (-(a*(n:ℝ)^2+b*(n:ℝ))) := by
  apply sum_congr rfl
  intro n _
  change (f n*e (-a*(n:ℝ)^2))*e (-b*n) = _
  rw [mul_assoc,←e_add]; congr 2; ring

/-- The literal quadratic sum, with the quadratic coefficient prescribed by the
slope of the strip. No lower bound of the form `K^C ≤ N` is needed. -/
theorem strip_chirp {N K : ℕ} (hN : 0<N) (hK : 2≤K) {f : ℤ → ℂ} (hf : P773Native.slot N f)
    {X : Finset (ℤ × ℝ)} {σ lam : ℝ}
    (peak : ∀ p ∈ X, (N:ℝ)/K ≤ ‖amb N f p.1 p.2‖)
    (dense : N ≤ K*(P773Glue.horizontals (P773Glue.strip X σ lam ((K:ℝ)/N))).card) :
    ∃ b : ℝ, (N:ℝ) ≤ (K:ℝ)^9 * ‖∑ n ∈ ibox N, f n * e (-(σ/2*(n:ℝ)^2+b*(n:ℝ)))‖ := by
  have hK0 : 0 < K := by omega
  let g := dechirp (σ/2) f
  have hg : P773Native.slot N g := slot_dechirp hf _
  obtain ⟨c,H,hd,pk⟩ := common_peaks hN hK0 hf.1 peak dense
  have pk' (h : ℤ) (hh : h ∈ H) : (N:ℝ)/(2*K) ≤ ‖amb N g h c‖ := pk h hh
  have hH : H ⊆ ibox (2*N) := by
    intro h hh
    apply amb_support hg.2 (h:=h) (c:=c)
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (pk' h hh))
  obtain ⟨b,hb⟩ := amb_energy_le_peak hg.2 c
  let M := ‖trig (ibox N) g b‖
  have hM : 0 ≤ M := norm_nonneg _
  have he : (∑ n ∈ ibox N, ‖g n‖^2) ≤ 3*(N:ℝ) := calc
    _ ≤ (ibox N).card • (1:ℝ) := by
      apply sum_le_card_nsmul; intro n _; simpa using pow_le_pow_left₀ (norm_nonneg _) (hg.1 n) 2
    _ ≤ _ := by rw [box_card,nsmul_eq_mul,mul_one]; push_cast; have : 1 ≤ (N:ℝ) := by exact_mod_cast hN
                linarith
  have hmass : (H.card:ℝ)*((N:ℝ)/(2*K))^2 ≤ 3*N*M^2 := calc
    _ = ∑ _ ∈ H, ((N:ℝ)/(2*K))^2 := by simp
    _ ≤ ∑ h ∈ H, ‖amb N g h c‖^2 := sum_le_sum fun h hh => pow_le_pow_left₀ (by positivity) (pk' h hh) 2
    _ ≤ ∑ h ∈ ibox (2*N), ‖amb N g h c‖^2 := sum_le_sum_of_subset_of_nonneg hH fun _ _ _ => sq_nonneg _
    _ ≤ M^2 * ∑ n ∈ ibox N, ‖g n‖^2 := hb
    _ ≤ M^2*(3*N) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := by ring
  rw [div_pow,←mul_div_assoc] at hmass
  have hc := (div_le_iff₀ (by positivity)).mp hmass
  have hd' : (N:ℝ) ≤ 257*(K:ℝ)^3*H.card := by exact_mod_cast hd
  have raw : (N:ℝ)^2 ≤ 3084*(K:ℝ)^5*M^2 := by
    apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ (by positivity)
    calc
      _ ≤ (257*(K:ℝ)^3*H.card)*N^2 := mul_le_mul_of_nonneg_right hd' (sq_nonneg _)
      _ = 257*(K:ℝ)^3*((H.card:ℝ)*N^2) := by ring
      _ ≤ 257*(K:ℝ)^3*(3*N*M^2*(2*K)^2) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  have hpow : (3084:ℝ) ≤ (K:ℝ)^13 := calc
    _ ≤ (2:ℝ)^13 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hK) _
  refine ⟨b,?_⟩
  rw [←trig_dechirp]
  change (N:ℝ) ≤ (K:ℝ)^9*M
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ ≤ 3084*(K:ℝ)^5*M^2 := raw
    _ ≤ (K:ℝ)^13*K^5*M^2 := by gcongr
    _ = _ := by ring

/-- Uniform-exponent version. The displacement set may be multivalued and
unbounded; density counts distinct integer horizontals in the genuine strip. -/
theorem strip_chirp_uniform : ∃ C : ℕ, ∀ {N K : ℕ}, 2 ≤ K → ∀ {f : ℤ → ℂ}, P773Native.slot N f →
    ∀ {X : Finset (ℤ × ℝ)}, (∀ p ∈ X, (N:ℝ)/K ≤ ‖amb N f p.1 p.2‖) →
    (∃ σ lam : ℝ, N ≤ K*(P773Glue.horizontals (P773Glue.strip X σ lam ((K:ℝ)/N))).card) →
    ∃ a b : ℝ, (N:ℝ) ≤ (K:ℝ)^C * ‖∑ n ∈ ibox N, f n * e (-(a*(n:ℝ)^2+b*(n:ℝ)))‖ := by
  refine ⟨9,?_⟩
  rintro N K hK f hf X peak ⟨σ,lam,dense⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0,0,by rw [Nat.cast_zero]; positivity⟩
  · obtain ⟨b,hb⟩ := strip_chirp hN hK hf peak dense
    exact ⟨σ/2,b,hb⟩

/-- Direct native-normalization API. In particular the `K^d` conclusion of
`P773Glue.gluing_of_doubling` can be consumed without changing the graph or
assuming that its marked heights are `K^d`-normalized at the outset. -/
theorem strip_chirp_of_power {N K d : ℕ} (hN : 0<N) (hK : 2≤K) (hd : 1≤d)
    {f : ℤ → ℂ} (hf : P773Native.slot N f) {X : Finset (ℤ × ℝ)} {σ lam : ℝ}
    (peak : ∀ p ∈ X, 1/(K:ℝ) ≤ P773Native.av N f p.1 p.2)
    (dense : N ≤ K^d*(P773Glue.horizontals (P773Glue.strip X σ lam ((K:ℝ)^d/N))).card) :
    ∃ b : ℝ, (N:ℝ) ≤ (K:ℝ)^(d*9) * ‖∑ n ∈ ibox N, f n * e (-(σ/2*(n:ℝ)^2+b*(n:ℝ)))‖ := by
  have hKN : K ≤ K^d := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<K) hd
  have hKr : (0:ℝ) < K := by exact_mod_cast (by omega : 0<K)
  have hKNr : (K:ℝ) ≤ ((K^d:ℕ):ℝ) := by exact_mod_cast hKN
  have peak' (p : ℤ × ℝ) (hp : p ∈ X) : (N:ℝ)/((K^d:ℕ):ℝ) ≤ ‖amb N f p.1 p.2‖ := calc
    _ ≤ (N:ℝ)/K := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hKr hKNr
    _ = (1/(K:ℝ))*N := by ring
    _ ≤ _ := (le_div_iff₀ (by positivity : 0<(N:ℝ))).mp (peak p hp)
  have ds : N ≤ K^d*(P773Glue.horizontals (P773Glue.strip X σ lam (((K^d:ℕ):ℝ)/N))).card := by
    simpa only [Nat.cast_pow] using dense
  obtain ⟨b,hb⟩ := strip_chirp hN (hK.trans hKN) hf peak' ds
  exact ⟨b,by simpa only [Nat.cast_pow,←pow_mul] using hb⟩

/-- If a cardinal lower bound uses *truncated natural division*, one still
gets a uniform power loss as soon as `K ≤ N`. (When `N<K`, the truncated
lower bound alone can be zero and gives no such result.) -/
theorem strip_chirp_natDiv {N K : ℕ} (hK : 2≤K) (hKN : K≤N) {f : ℤ → ℂ} (hf : P773Native.slot N f)
    {X : Finset (ℤ × ℝ)} {σ lam : ℝ} (peak : ∀ p ∈ X, (N:ℝ)/K ≤ ‖amb N f p.1 p.2‖)
    (dense : N/K ≤ (P773Glue.horizontals (P773Glue.strip X σ lam ((K:ℝ)/N))).card) :
    ∃ b : ℝ, (N:ℝ) ≤ (K:ℝ)^18 * ‖∑ n ∈ ibox N, f n * e (-(σ/2*(n:ℝ)^2+b*(n:ℝ)))‖ := by
  let H := P773Glue.horizontals (P773Glue.strip X σ lam ((K:ℝ)/N))
  have hKp : 0<K := by omega
  have hNp := hKp.trans_le hKN
  have hHp : 0 < H.card := (Nat.div_pos hKN hKp).trans_le dense
  have hKK : 2*K ≤ K^2 := by simpa only [sq] using Nat.mul_le_mul_right K hK
  have hd : N ≤ K^2*H.card := calc
    _ = N%K+K*(N/K) := (Nat.mod_add_div ..).symm
    _ ≤ K*H.card+K*H.card := Nat.add_le_add ((Nat.mod_lt _ hKp).le.trans (Nat.le_mul_of_pos_right K hHp))
      (Nat.mul_le_mul_left K dense)
    _ = (2*K)*H.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hKK
  have hw : (K:ℝ)/N ≤ (K:ℝ)^2/N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact_mod_cast (show K ≤ K^2 by omega)
  have hd' := hd.trans (Nat.mul_le_mul_left (K^2) (card_le_card (image_subset_image
    (P773Glue.strip_mono (G:=X) (σ:=σ) (lam:=lam) hw))))
  apply strip_chirp_of_power hNp hK (by decide : 1≤2) hf _ hd'
  intro p hp
  apply (le_div_iff₀ (by positivity : 0<(N:ℝ))).mpr
  calc _ = (N:ℝ)/K := by ring
       _ ≤ _ := peak p hp

end
end P773Dechirp
