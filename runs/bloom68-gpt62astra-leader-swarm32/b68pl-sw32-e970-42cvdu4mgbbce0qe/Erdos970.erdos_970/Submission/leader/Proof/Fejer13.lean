import FormalConjecturesUtil
import Submission.Proof.Height20

/-! # A finite cardinal Fejér interpolant for frequency-tested measures

The squared modulus of the length-`N` geometric sum gives interpolation weights
at the roots of unity. Their total mass is one; their second moment in chord
distance is at most `4/N`. No continuous Fourier inversion is required.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
open scoped Classical ComplexConjugate
namespace Fejer13
variable {N : ℕ} [NeZero N]

noncomputable def node (j : ZMod N) : ℂ := ZMod.stdAddChar j

private lemma nnode (j : ZMod N) : ‖node j‖ = 1 := Circle.norm_coe (ZMod.toCircle j)

private lemma cnode (j : ZMod N) : conj (node j) = node (-j) := by
  rw [node,node,AddChar.map_neg_eq_inv]
  apply eq_inv_of_mul_eq_one_left
  change conj (node j) * node j = 1
  simpa only [nnode,Complex.ofReal_one,one_pow] using Complex.conj_mul' (node j)

noncomputable def kernel (u : ℂ) (j : ZMod N) : ℂ :=
  ∑ r ∈ range N, u^r * node (j * -(r : ZMod N))

noncomputable def weight (u : ℂ) (j : ZMod N) : ℝ := ‖kernel u j‖^2 / (N:ℝ)^2

lemma weight_nonneg (u : ℂ) (j : ZMod N) : 0≤weight u j := by unfold weight; positivity

/-- Pointwise Fourier expansion. Frequencies are the integers `r-s` when
`u` lies on the unit circle. -/
theorem expansion (u : ℂ) (j : ZMod N) : ((‖kernel u j‖^2 : ℝ):ℂ) =
    ∑ r ∈ range N, ∑ s ∈ range N, u^r * conj (u^s) * node (j * ((s:ZMod N)-(r:ZMod N))) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,kernel,map_sum,sum_mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  rw [map_mul,cnode]
  have hc : node (j * ((s:ZMod N)-(r:ZMod N))) = node (j * -(r:ZMod N)) * node (-(j * -(s:ZMod N))) := by
    unfold node
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hc]
  ring

private lemma orth {r s : ℕ} (hr : r<N) (hs : s<N) :
    (∑ j : ZMod N, node (j * ((s:ZMod N)-(r:ZMod N)))) = if r=s then (N:ℂ) else 0 := by
  have h : ((s:ZMod N)-(r:ZMod N)=0) ↔ r=s := by
    constructor
    · intro he
      have h' := congrArg ZMod.val (sub_eq_zero.mp he)
      simpa [ZMod.val_natCast_of_lt hs,ZMod.val_natCast_of_lt hr] using h'.symm
    · rintro rfl; simp
  unfold node
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  simp [h]

theorem partition {u : ℂ} (hu : ‖u‖=1) : ∑ j : ZMod N, weight u j = 1 := by
  have hc : (∑ j : ZMod N, ((‖kernel u j‖^2 : ℝ):ℂ)) = (N:ℂ)^2 := by
    simp_rw [expansion]
    rw [sum_comm]
    simp_rw [sum_comm (s:=univ) (t:=range N)]
    calc
      _ = ∑ r ∈ range N, ∑ s ∈ range N, (u^r * conj (u^s)) * (if r=s then (N:ℂ) else 0) := by
        refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
        rw [← mul_sum,orth (mem_range.mp hr) (mem_range.mp hs)]
      _ = _ := by
        simp only [mul_ite,mul_zero,sum_ite_eq,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hu,one_pow,Complex.ofReal_one,one_mul]
        rw [sum_congr rfl (fun r hr => (if_pos hr : (if r ∈ range N then (N:ℂ) else 0) = N))]
        simp [sq]
  have h : (∑ j : ZMod N, ‖kernel u j‖^2) = (N:ℝ)^2 := by exact_mod_cast hc
  simp only [weight,← sum_div,h]
  have hn : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  exact div_self (pow_ne_zero _ hn)

private lemma node_mul_nat (j : ZMod N) (r : ℕ) : node (j*(r:ZMod N)) = node j ^ r := by
  unfold node
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_comm]

private lemma kernel_geom (u : ℂ) (j : ZMod N) : kernel u j = ∑ r ∈ range N, (u/node j)^r := by
  refine sum_congr rfl fun r _ => ?_
  rw [div_pow,div_eq_mul_inv,mul_neg]
  change u^r * ZMod.stdAddChar (-(j*(r:ZMod N))) = _
  rw [AddChar.map_neg_eq_inv]
  congr 2
  exact node_mul_nat j r

private lemma kernel_local {u : ℂ} (hu : ‖u‖=1) (j : ZMod N) : ‖kernel u j‖ * ‖u-node j‖ ≤ 2 := by
  have hn : node j ≠ 0 := by
    intro h
    have hx := nnode j
    rw [h,norm_zero] at hx
    norm_num at hx
  have hh : ‖u/node j - 1‖ = ‖u-node j‖ := by rw [div_sub_one hn,norm_div,nnode,div_one]
  rw [← hh,kernel_geom,← norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans (by norm_num [norm_pow,hu,nnode])

/-- The grid weights are concentrated in squared chord distance. -/
theorem second {u : ℂ} (hu : ‖u‖ = 1) :
    (∑ j : ZMod N, weight u j * ‖u-node j‖^2) ≤ 4/(N:ℝ) := by
  have hn : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  calc
    _ ≤ ∑ _j : ZMod N, 4/(N:ℝ)^2 := by
      refine sum_le_sum fun j _ => ?_
      rw [weight,div_mul_eq_mul_div,← mul_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [sq_le_sq' (by linarith [mul_nonneg (norm_nonneg (kernel u j)) (norm_nonneg (u-node j))] : -(2:ℝ) ≤ ‖kernel u j‖*‖u-node j‖) (kernel_local hu j)]
    _ = _ := by simp [field]

noncomputable def interp (f : ZMod N → ℂ) (u : ℂ) : ℂ := ∑ j, (weight u j:ℂ) * f j

/-- Local target `z` need only agree to Lipschitz precision with the function
values at the `N` nodes. -/
theorem approx (f : ZMod N → ℂ) {u z : ℂ} (hu : ‖u‖=1) {L : ℝ}
    (hf : ∀ j, ‖f j-z‖ ≤ L*‖u-node j‖) :
    ‖interp f u-z‖^2 ≤ L^2*(4/(N:ℝ)) := by
  have hh : interp f u-z = ∑ j, (weight u j:ℂ)*(f j-z) := by
    simp only [interp,mul_sub,sum_sub_distrib,← sum_mul,(Complex.ofReal_sum ..).symm,
      partition hu,Complex.ofReal_one,one_mul]
  have hL1 : ‖interp f u-z‖ ≤ L*(∑ j : ZMod N, weight u j * ‖u-node j‖) := by
    rw [hh,mul_sum]
    refine (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg u j)]
    exact (mul_le_mul_of_nonneg_left (hf j) (weight_nonneg u j)).trans_eq (by ring)
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f:=fun j : ZMod N => weight u j)
    (g:=fun j => weight u j * ‖u-node j‖^2) (r:=fun j => weight u j*‖u-node j‖)
    (fun j _ => weight_nonneg u j) (fun j _ => mul_nonneg (weight_nonneg _ _) (sq_nonneg _))
    (fun j _ => le_of_eq (by ring))
  rw [partition hu,one_mul] at hCS
  calc ‖interp f u-z‖^2 ≤ (L*(∑ j : ZMod N, weight u j * ‖u-node j‖))^2 := by
         apply sq_le_sq' _ hL1
         linarith [norm_nonneg (interp f u-z)]
       _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hCS.trans (second hu)) (sq_nonneg L)

/-- Fourier coefficient attached to each ordered pair of grid frequencies. -/
noncomputable def coeff (f : ZMod N → ℂ) (r s : ℕ) : ℂ :=
    (∑ j : ZMod N, node (j*((s:ZMod N)-(r:ZMod N))) * f j) / (N:ℂ)^2

lemma interp_expand (f : ZMod N → ℂ) (u : ℂ) :
    interp f u = ∑ r ∈ range N, ∑ s ∈ range N, coeff f r s * (u^r * conj (u^s)) := by
  simp only [interp,coeff,weight,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  have ee (j : ZMod N) : (‖kernel u j‖:ℂ)^2 =
      ∑ r ∈ range N, ∑ s ∈ range N, u^r*conj (u^s)*node (j*((s:ZMod N)-(r:ZMod N))) := by
    simpa only [Complex.ofReal_pow] using expansion u j
  simp_rw [ee,div_mul_eq_mul_div,← sum_div,sum_mul]
  congr 1
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=range N)]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma coeff_bound (f : ZMod N → ℂ) :
    (∑ r ∈ range N, ∑ s ∈ range N, ‖coeff f r s‖) ≤ ∑ j, ‖f j‖ := by
  have hz : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  calc
    _ ≤ ∑ _r ∈ range N, ∑ _s ∈ range N, (∑ j, ‖f j‖)/(N:ℝ)^2 := by
      refine sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
      unfold coeff
      rw [norm_div,norm_pow,Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa only [norm_mul,nnode,one_mul] using norm_sum_le univ (fun j => node (j*((s:ZMod N)-(r:ZMod N))) * f j)
    _ = _ := by simp [field]

/-- Finite frequency-to-window transference for arbitrary complex sample
weights. Applies also to any difference of two finite samples after disjoint
union. The test frequencies `r-s` have absolute value less than `N`. -/
theorem test_sum {ι : Type*} (I : Finset ι) (a u target : ι → ℂ) (f : ZMod N → ℂ)
    {L E : ℝ} (hu : ∀ x ∈ I, ‖u x‖=1) (hE : 0≤E)
    (hf : ∀ x ∈ I, ∀ j, ‖f j-target x‖ ≤ L*‖u x-node j‖)
    (ht : ∀ r ∈ range N, ∀ s ∈ range N,
        ‖∑ x ∈ I, a x * (u x^r * conj (u x^s))‖ ≤ E) :
    ‖∑ x ∈ I, a x * target x‖ ≤
      (∑ x ∈ I, ‖a x‖) * Real.sqrt (L^2*(4/(N:ℝ))) + (∑ j, ‖f j‖)*E := by
  have hz (x : ι) (hx : x∈I) : ‖target x-interp f (u x)‖ ≤ Real.sqrt (L^2*(4/(N:ℝ))) := by
    rw [norm_sub_rev]
    exact Real.le_sqrt_of_sq_le (approx f (hu x hx) (hf x hx))
  have hin : (∑ x ∈ I, a x * interp f (u x)) =
      ∑ r ∈ range N, ∑ s ∈ range N, coeff f r s * ∑ x ∈ I, a x * (u x^r * conj (u x^s)) := by
    simp_rw [interp_expand,mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s:=I) (t:=range N)]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  have herr : ‖∑ x ∈ I, a x * (target x-interp f (u x))‖ ≤
      (∑ x ∈ I, ‖a x‖) * Real.sqrt (L^2*(4/(N:ℝ))) := by
    rw [sum_mul]
    apply (norm_sum_le ..).trans
    exact sum_le_sum fun x hx => (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (hz x hx) (norm_nonneg _))
  have hfreq : ‖∑ x ∈ I, a x * interp f (u x)‖ ≤ (∑ j, ‖f j‖)*E := by
    rw [hin]
    apply (norm_sum_le ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (coeff_bound f) hE)
    rw [sum_mul]
    refine sum_le_sum fun r hr => ?_
    rw [sum_mul]
    apply (norm_sum_le ..).trans
    exact sum_le_sum fun s hs => (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (ht r hr s hs) (norm_nonneg _))
  have heq : (∑ x ∈ I, a x * target x) =
      (∑ x ∈ I, a x * (target x-interp f (u x))) + ∑ x ∈ I, a x * interp f (u x) := by
    simp [mul_sub, sum_sub_distrib]
  exact heq ▸ (norm_add_le ..).trans (add_le_add herr hfreq)

/-- One full turn of the circle; the input is measured in turns, not radians. -/
noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (2*Real.pi*x : ℝ))

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma node_eq_phase (j : ZMod N) : node j = phase ((j.val:ℝ)/N) := by
  rw [node,ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp,phase,mul_comm Complex.I]

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase,mul_add,Complex.ofReal_add,Complex.exp_add]

lemma phase_periodic : Function.Periodic phase 1 := by
  intro x
  have h1 : phase 1 = 1 := by
    rw [phase,mul_one,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_comm Complex.I,Complex.exp_two_pi_mul_I]
  rw [phase_add,h1,mul_one]

private lemma chord_short {d : ℝ} (hd : |d| ≤ 1/2) : 4*|d| ≤ ‖phase d - 1‖ := by
  have hπ := Real.pi_pos
  have hbound : |Real.pi*d| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hπ]
    linarith [mul_le_mul_of_nonneg_left hd hπ.le]
  have hh := Real.mul_abs_le_abs_sin hbound
  rw [abs_mul,abs_of_pos hπ] at hh
  rw [phase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*Real.pi*d/2=Real.pi*d by ring,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  calc
    _ = 2 * (2 / Real.pi * (Real.pi * |d|)) := by field_simp; ring
    _ ≤ _ := by linarith

lemma chord_near (x y : ℝ) :
    4 * |x-y-(round (x-y):ℝ)| ≤ ‖phase x - phase y‖ := by
  set n := round (x-y)
  set d := x-y-(n:ℝ) with hd
  have hd' : |d| ≤ 1/2 := abs_sub_round _
  have he : phase d = phase (x-y) := by simpa only [mul_one] using phase_periodic.sub_int_mul_eq (x:=x-y) n
  have hx : phase x = phase (x-y) * phase y := by rw [← phase_add,sub_add_cancel]
  calc _ ≤ ‖phase d - 1‖ := chord_short hd'
       _ = ‖(phase (x-y)-1) * phase y‖ := by rw [norm_mul,norm_phase,mul_one,he]
       _ = _ := by rw [sub_mul,one_mul,hx]

/-- A periodic function which is `K`-Lipschitz in number of turns is
`K/4`-Lipschitz in chord distance, uniformly also across the period seam. -/
lemma periodic_chord {g : ℝ → ℂ} {K : ℝ} (hp : Function.Periodic g 1) (hK : 0≤K)
    (hg : ∀ x y, ‖g x-g y‖ ≤ K*|x-y|) (x y : ℝ) :
    ‖g x-g y‖ ≤ K/4 * ‖phase x-phase y‖ := by
  set n := round (x-y)
  have hh := hg (x-(n:ℝ)) y
  rw [show g (x-(n:ℝ)) = g x by simpa only [mul_one] using hp.sub_int_mul_eq (x:=x) n,
    show x-(n:ℝ)-y=x-y-(n:ℝ) by ring] at hh
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left (chord_near x y) hK])

/-- Real-coordinate frequency-to-window estimate, with inputs in turns. -/
theorem real_test {ι : Type*} (I : Finset ι) (a : ι → ℂ) (x : ι → ℝ) (g : ℝ → ℂ)
    (hp : Function.Periodic g 1) {K E : ℝ} (hK : 0≤K) (hE : 0≤E)
    (hg : ∀ s t, ‖g s-g t‖ ≤ K*|s-t|)
    (ht : ∀ r ∈ range N, ∀ s ∈ range N,
        ‖∑ i ∈ I, a i * (phase (x i)^r * conj (phase (x i)^s))‖ ≤ E) :
    ‖∑ i ∈ I, a i * g (x i)‖ ≤
      (∑ i ∈ I, ‖a i‖) * Real.sqrt ((K/4)^2*(4/(N:ℝ))) +
      (∑ j : ZMod N, ‖g ((j.val:ℝ)/N)‖)*E := by
  apply test_sum I a (fun i => phase (x i)) (fun i => g (x i)) (fun j => g ((j.val:ℝ)/N))
    (fun i _ => norm_phase _) hE _ ht
  intro i _ j
  rw [node_eq_phase,norm_sub_rev (g ((j.val:ℝ)/N))]
  exact periodic_chord hp hK hg _ _

/-- Single-frequency formulation of the pair `(r,s)` appearing in `expansion`. -/
lemma phase_freq (r s : ℕ) (x : ℝ) :
    phase x^r * conj (phase x^s) = phase (((r:ℝ) - (s:ℝ))*x) := by
  unfold phase
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,map_natCast,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_ofNat,map_ofNat]
  ring

open Filter Topology in
/-- Frequency estimates are required only for the *entire* absolutely summable
series, not uniformly for partial sums. Uniform boundedness of `g` is used
just for its summability and to price the Fourier coefficients. -/
theorem real_tsum (a : ℕ → ℂ) (ha : Summable (fun i => ‖a i‖)) (x : ℕ → ℝ) (g : ℝ → ℂ)
    (hp : Function.Periodic g 1) {K B E : ℝ} (hK : 0≤K) (hE : 0≤E)
    (hg : ∀ s t, ‖g s-g t‖ ≤ K*|s-t|) (hb : ∀ t, ‖g t‖ ≤ B)
    (ht : ∀ r ∈ range N, ∀ s ∈ range N,
        ‖∑' i, a i * phase (((r:ℝ) - (s:ℝ))*x i)‖ ≤ E) :
    ‖∑' i, a i * g (x i)‖ ≤
      (∑' i, ‖a i‖) * Real.sqrt ((K/4)^2*(4/(N:ℝ))) + (N:ℝ)*B*E := by
  have htend := (Summable.of_norm_bounded (ha.mul_right B) (fun i =>
    (norm_mul (a i) (g (x i))).le.trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))).tendsto_sum_tsum_nat.norm
  have hh (r s : ℕ) := (Summable.of_norm_bounded ha (fun i =>
    (norm_mul (a i) (phase (((r:ℝ) - (s:ℝ))*x i))).le.trans_eq (by rw [norm_phase,mul_one]))).tendsto_sum_tsum_nat.norm
  have hgB : (∑ j : ZMod N, ‖g ((j.val:ℝ)/N)‖) ≤ (N:ℝ)*B := by
    simpa using sum_le_sum (s:=(univ : Finset (ZMod N))) (fun j _ => hb ((j.val:ℝ)/N))
  suffices h : ∀ e > 0, ‖∑' i, a i * g (x i)‖ ≤
      (∑' i, ‖a i‖) * Real.sqrt ((K/4)^2*(4/(N:ℝ))) + (N:ℝ)*B*(E+e) by
    let Q := fun e : ℝ => (∑' i, ‖a i‖)*Real.sqrt ((K/4)^2*(4/(N:ℝ)))+(N:ℝ)*B*(E+e)
    have hc : Continuous Q := by unfold Q; fun_prop
    have hf : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
    have hl : Tendsto Q (𝓝[>] 0) (𝓝 (Q 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [Q,add_zero] using ge_of_tendsto hl (hf.mono fun e he => h e he)
  intro e he
  have hall : ∀ᶠ n : ℕ in atTop, ∀ r ∈ range N, ∀ s ∈ range N,
      ‖∑ i ∈ range n, a i * phase (((r:ℝ) - (s:ℝ))*x i)‖ ≤ E+e := by
    refine (eventually_all_finset _).mpr (fun r hr => (eventually_all_finset _).mpr (fun s hs => ?_))
    exact ((hh r s).eventually_lt_const (lt_of_le_of_lt (ht r hr s hs) (by linarith))).mono fun _ h => h.le
  apply le_of_tendsto_of_tendsto htend ((ha.tendsto_sum_tsum_nat.mul_const _).add_const _)
  filter_upwards [hall] with n hn
  exact (real_test (range n) a x g hp hK (by linarith : 0 ≤ E+e) hg
    (by simpa only [phase_freq] using hn)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hgB (by linarith : 0≤E+e)) _)

end Fejer13
