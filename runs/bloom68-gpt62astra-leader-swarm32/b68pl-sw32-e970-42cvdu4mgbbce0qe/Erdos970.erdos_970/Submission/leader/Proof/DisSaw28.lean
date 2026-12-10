import Submission.Proof.SawLem28
import Submission.Proof.Fejer13
import Submission.Proof.EndCrt28

/-! # Finite signed Fourier tests for discontinuous sawtooth and CRT discrepancies. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
open scoped Classical ComplexConjugate
namespace Erdos970.Saw28
open Fejer13

private lemma zrange {m:ℕ} [NeZero m] {G : Type*} [AddCommMonoid G]
    (f : ℕ→G) : ∑ j : ZMod m, f j.val = ∑ j∈range m, f j := by
  have he : univ.image (ZMod.val (n:=m)) = range m := by
    ext j;simp only [mem_image,mem_univ,true_and,mem_range];constructor
    · rintro ⟨z,rfl⟩;exact ZMod.val_lt z
    · intro h;exact ⟨(j:ZMod m),ZMod.val_natCast_of_lt h⟩
  rw [←he,sum_image (ZMod.val_injective m).injOn]

private lemma wapprox {m h : ℕ} [NeZero m] (hh : 0<h) (hm : h ≤ m)
    (F : ℝ→ℝ) (hf : F∈({up ((m:ℝ)/h),dn ((m:ℝ)/h)}:Finset _)) (x : ℝ) :
    |F (Int.fract x) - ∑ j∈range m, F (j/m)*weight (phase x) (j:ZMod m)| ≤
        Real.sqrt ((((m:ℝ)/h)/4)^2*(4/(m:ℝ))) := by
  let k := (m:ℝ)/h
  let f : ZMod m → ℂ := fun j ↦ (F (j.val/m):ℂ)
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have hm' : (0:ℝ) < m := by exact_mod_cast hh.trans_le hm
  have hk : 1≤k := by dsimp [k];rw [le_div_iff₀ hh',one_mul];exact_mod_cast hm
  have H (j : ZMod m) : ‖f j - (F (Int.fract x):ℂ)‖ ≤ (k/4)*‖phase x-node j‖ := by
    let z := (j.val:ℝ)/m
    have hj : Int.fract z = z := Int.fract_eq_self.mpr ⟨by dsimp [z];positivity,by dsimp [z];rw [div_lt_one hm'];exact_mod_cast ZMod.val_lt j⟩
    have a := ramp_lip hk F hf x z (round (x-z))
    have b := chord_near x z
    rw [hj] at a
    change ‖(F z:ℂ) - (F (Int.fract x):ℂ)‖ ≤ _
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm, node_eq_phase]
    change _ ≤ _*‖phase x-phase z‖
    nlinarith [mul_le_mul_of_nonneg_left b (show 0≤k by linarith)]
  have T := Real.le_sqrt_of_sq_le (approx f (norm_phase x) H)
  have he : interp f (phase x) = ((∑ j∈range m,F (j/m)*weight (phase x) (j:ZMod m):ℝ):ℂ) := by
    rw [interp, ←zrange];push_cast;apply sum_congr rfl;intro j _;dsimp only [f];rw [ZMod.natCast_zmod_val,mul_comm]
  rw [he,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at T;exact T

private lemma kerelim {m:ℕ} [NeZero m] (j : ZMod m) (x : ℝ) :
    ((weight (phase x) j:ℝ):ℂ) - (m:ℂ)⁻¹ =
      (∑ r∈range m, ∑ s∈range m, if r=s then (0:ℂ) else
        phase (((r:ℝ)-(s:ℝ))*x) * node (j*((s:ZMod m)-(r:ZMod m))))/(m:ℂ)^2 := by
  have hM : (m:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have he (r s : ℕ) : phase (((r:ℝ)-(s:ℝ))*x)*node (j*((s:ZMod m)-(r:ZMod m))) -
      (if r=s then (1:ℂ) else 0) = if r=s then 0 else
        phase (((r:ℝ)-(s:ℝ))*x)*node (j*((s:ZMod m)-(r:ZMod m))) := by
    split_ifs with h; · subst s;simp [phase,node]
    exact sub_zero ..
  simp only [←he,sum_sub_distrib]
  have diag : (∑ r∈range m, ∑ s∈range m, if r=s then (1:ℂ) else 0) = m := by simp [filter_true_of_mem (fun i hi ↦ mem_range.mp hi)]
  rw [diag];unfold weight;rw [Complex.ofReal_div,expansion,Complex.ofReal_pow,Complex.ofReal_natCast];simp only [phase_freq]
  field_simp; simp only [mul_comm]

/-- Uniform nonzero low Fourier modes control every Fejér kernel mass around its
correct mean, without any assumption on the zero Fourier mode. -/
theorem kernel_test {m : ℕ} [NeZero m] {ι : Type*} (I : Finset ι) (a : ι→ℂ) (x : ι→ℝ)
    {B : ℝ} (hB : 0≤B) (h : ∀ l : ℤ, 0<l.natAbs → l.natAbs < m →
        ‖∑ i∈I, a i * phase ((l:ℝ)*x i)‖ ≤ B) (j : ZMod m) :
    ‖∑ i∈I, a i*((weight (phase (x i)) j:ℂ)-(m:ℂ)⁻¹)‖ ≤ B := by
  let u (r s : ℕ) (i:ι) : ℂ := if r=s then 0 else
        phase (((r:ℝ)-(s:ℝ))*x i) * node (j*((s:ZMod m)-(r:ZMod m)))
  have E (r s : ℕ) (hr : r∈range m) (hs : s∈range m) : ‖∑ i∈I, a i * u r s i‖ ≤ B := by
    by_cases he : r=s
    · simpa [u,he] using hB
    · have h1 : 0<((r:ℤ)-(s:ℤ)).natAbs := by omega
      have h2 : ((r:ℤ)-(s:ℤ)).natAbs < m := by rw [mem_range] at hr hs;omega
      have hx := h ((r:ℤ)-(s:ℤ)) h1 h2
      push_cast at hx
      simp only [u,he,if_false,←mul_assoc,←sum_mul,norm_mul]
      rw [show ‖node (j*((s:ZMod m)-(r:ZMod m)))‖=1 from Circle.norm_coe _,mul_one];exact hx
  have nn : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have aeq : (∑ i∈I, a i * ((weight (phase (x i)) j:ℂ)-(m:ℂ)⁻¹)) =
    (∑ r∈range m, ∑ s∈range m, ∑ i∈I, a i*u r s i)/(m:ℂ)^2 := by
    simp only [kerelim,mul_div_assoc',←sum_div,mul_sum,u]
    rw [sum_comm (s:=I) (t:=range m)];simp_rw [sum_comm (s:=I) (t:=range m)]
  rw [aeq,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (sq_pos_of_pos nn)]
  calc _ ≤ ∑ r∈range m, ∑ s∈range m, ‖∑ i∈I,a i*u r s i‖ := (norm_sum_le ..).trans <| sum_le_sum (fun _ _ ↦ norm_sum_le ..)
       _ ≤ ∑ _r∈range m, ∑ _s∈range m, B := sum_le_sum (fun r hr ↦ sum_le_sum (fun s hs ↦ E r s hr hs))
       _ = _ := by simp;ring

/-- Pointwise nonnegative and negative parts inherit the two low-mode estimates for
`a` and `abs ∘ a`; unlike an arbitrary sign cut, the latter preserves products. -/
private lemma mode_part {ι : Type*} (I : Finset ι) (a : ι→ℝ) (z : ι→ℂ)
    (b : ℝ) (hb : b∈({1,-1}:Finset ℝ)) {B : ℝ}
    (hs : ‖∑ i∈I,(a i:ℂ)*z i‖ ≤ B) (ha : ‖∑ i∈I,((|a i|:ℝ):ℂ)*z i‖ ≤ B) :
    ‖∑ i∈I, ((max (b*a i) 0:ℝ):ℂ)*z i‖ ≤ B := by
  have hnorm : |b|=1 := by
    rcases mem_insert.mp hb with rfl|h
    · norm_num
    · obtain rfl := mem_singleton.mp h;norm_num
  have h0 (y:ℝ) : 2*max (b*y) 0= |y|+b*y := by
    have h1 : |b*y|=|y| := by rw [abs_mul,hnorm,one_mul]
    by_cases h : b*y≤0
    · rw [max_eq_right h,abs_of_nonpos h] at *;linarith
    · have e := le_of_not_ge h;rw [max_eq_left e,abs_of_nonneg e] at *;linarith
  have he : (2:ℂ)*(∑ i∈I, ((max (b*a i) 0:ℝ):ℂ)*z i) =
      (∑ i∈I,((|a i|:ℝ):ℂ)*z i)+(b:ℂ)*(∑ i∈I,(a i:ℂ)*z i) := by
    simp only [mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _
    have ht : (2:ℂ)*(max (b*a i) 0:ℝ) = ((|a i|:ℝ):ℂ) + (b:ℂ)*(a i:ℂ) := by exact_mod_cast h0 (a i)
    rw [←mul_assoc,ht];ring
  have S := norm_add_le (∑ i∈I,((|a i|:ℝ):ℂ)*z i) ((b:ℂ)*(∑ i∈I,(a i:ℂ)*z i))
  rw [←he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,hnorm,one_mul] at S;norm_num at S;linarith

/-- Honest signed discontinuous sawtooth estimate for true sample points, including
at the discontinuity. Requires only nonzero signed and absolute-weight Fourier modes
at integer frequencies `|l| < m`. In particular, no Vaaler or BV hypothesis. -/
theorem low_saw {ι : Type*} (I : Finset ι) (a x : ι→ℝ) {m h : ℕ}
    (hh : 0<h) (hm : h ≤ m) {B : ℝ} (hB : 0≤B)
    (hs : ∀ l : ℤ, 0 < l.natAbs → l.natAbs < m →
        ‖∑ i∈I,(a i:ℂ)*phase ((l:ℝ)*x i)‖ ≤ B ∧
        ‖∑ i∈I,((|a i|:ℝ):ℂ)*phase ((l:ℝ)*x i)‖ ≤ B) :
    |∑ i∈I,a i*(Int.fract (x i)-1/2)| ≤
      (∑ i∈I,|a i|)*(Real.sqrt ((((m:ℝ)/h)/4)^2*(4/(m:ℝ))) + (h+1:ℝ)/m) + 2*m*B := by
  let _ : NeZero m := ⟨(hh.trans_le hm).ne'⟩
  apply signed_test I a x hh hm (fun i j ↦ weight (phase (x i)) (j:ZMod m))
  · intro F hf i _;exact wapprox hh hm F hf (x i)
  intro b hb j _
  have H := kernel_test I (fun i ↦ ((max (b*a i) 0:ℝ):ℂ)) x hB
    (fun l hl hl' ↦ mode_part I a _ b hb (hs l hl hl').1 (hs l hl hl').2) (j:ZMod m)
  simpa only [←Complex.ofReal_natCast,←Complex.ofReal_inv,←Complex.ofReal_sub,←Complex.ofReal_mul,
    ←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using H

/-- Signed count of any number of true congruence classes compared to its model.
Two endpoints, each tested in signed and absolute-weight Fourier modes. -/
theorem low_floor {ι : Type*} (I : Finset ι) (a : ι→ℝ) (C : ι→ℤ) (M : ι→ℕ)
    (u v : ℤ) (hu : u≤v) (hM : ∀ i∈I, 0<M i) {m h : ℕ} (hh : 0<h) (hm : h ≤ m)
    {B : ℝ} (hB : 0≤B) (H : ∀ V ∈ ({u,v}:Finset ℤ), ∀ l : ℤ, 0 < l.natAbs → l.natAbs < m →
      ‖∑ i∈I,(a i:ℂ)*phase ((l:ℝ)*(((V:ℝ)-C i)/M i))‖ ≤ B ∧
      ‖∑ i∈I,((|a i|:ℝ):ℂ)*phase ((l:ℝ)*(((V:ℝ)-C i)/M i))‖ ≤ B) :
    |∑ i∈I,a i*(EndCrt28.ct u v (C i) (M i)-((v:ℝ)-u)/M i)| ≤
      2*((∑ i∈I,|a i|)*(Real.sqrt ((((m:ℝ)/h)/4)^2*(4/(m:ℝ))) + (h+1:ℝ)/m) + 2*m*B) := by
  let S (V:ℤ) := ∑ i∈I, a i*(Int.fract (((V:ℝ)-C i)/M i)-1/2)
  have he : (∑ i∈I,a i*(EndCrt28.ct u v (C i) (M i)-((v:ℝ)-u)/M i))=S u-S v := by
    dsimp only [S];rw [←sum_sub_distrib];apply sum_congr rfl;intro i hi
    rw [EndCrt28.floor_error u v (C i) (M i) hu (hM i hi)];ring
  rw [he];apply (abs_sub ..).trans
  have t (V:ℤ) (hv : V∈({u,v}:Finset ℤ)) := low_saw I a (fun i ↦ ((V:ℝ)-C i)/M i) hh hm hB (H V hv)
  have U := t u (by simp);have V := t v (by simp);change |S u|≤_ at U;change |S v|≤_ at V;linarith

private lemma tune (t : ℕ) (ht : 0<t) :
    Real.sqrt ((((t^4:ℕ):ℝ)/(t^3:ℕ)/4)^2*(4/((t^4:ℕ):ℝ))) + ((t^3:ℕ)+1:ℝ)/(t^4:ℕ) ≤ 3/(t:ℝ) := by
  have T : (1:ℝ) ≤ t := by exact_mod_cast ht
  have Tp : (0:ℝ) < t := by exact_mod_cast ht
  push_cast
  have h : ((((t:ℝ)^4/t^3)/4)^2*(4/(t:ℝ)^4)) = (1/(2*(t:ℝ)))^2 := by field_simp;ring
  rw [h,Real.sqrt_sq (by positivity)]
  have H1 : 1 ≤ (t:ℝ)^3 := one_le_pow₀ T
  field_simp; nlinarith

/-- Archimedean phase times a primitive additive character with unit numerator
and invertible cofactor. Exactly the separable budget required by inverse estimates. -/
noncomputable def split_mode {q : ℕ} [NeZero q] (U : (ZMod q)ˣ) {M : ℕ} (h : M.Coprime q)
    (v w : ℕ) (A l V : ℤ) : ℂ :=
  phase ((l:ℝ)*(((V:ℝ)-(A:ℝ)/v)/(w*M))) * ZMod.stdAddChar (U.val*(ZMod.unitOfCoprime M h)⁻¹.val)

/-- Actual rational-host counts from signed and unsigned bilinear modes, with an
arbitrary reduced unit numerator on periods `q=(v*w)/d`, `d` dividing a tested
nonzero frequency. All physical floors and both endpoint jumps are included.
The tuning parameter costs only `O(t^4)` modes and `O(1/t)` zeroth-order error. -/
theorem host_floor {ι : Type*} (I : Finset ι) (a : ι→ℝ) (M : ι→ℕ) (x y A c : ℤ)
    (hxy : x≤y) (v w : ℕ) (vp : 0<v) (wp : 0<w) (mp : ∀ i, 0<M i)
    (cp : ∀ i, (M i).Coprime (v*w)) (red : IsCoprime A (v:ℤ))
    (bad : ∀ p : ℕ, p.Prime → p∣w → ¬(p:ℤ)∣A-(v:ℤ)*c) (t : ℕ) (tp : 0<t)
    {B : ℝ} (hB : 0≤B)
    (H : ∀ V∈({x,y}:Finset ℤ), ∀ l:ℤ, 0 < l.natAbs → l.natAbs < t^4 →
      ∀ (d q:ℕ) [NeZero q], 0<d → d∣l.natAbs → d*q=v*w → ∀ hq : q∣v*w, ∀ U : (ZMod q)ˣ,
      ‖∑ i∈I,(a i:ℂ)*split_mode U ((cp i).of_dvd_right hq) v w A l V‖ ≤ B ∧
      ‖∑ i∈I,((|a i|:ℝ):ℂ)*split_mode U ((cp i).of_dvd_right hq) v w A l V‖ ≤ B) :
    |∑ i∈I, a i*((#{z∈Ioc x y | (w:ℤ)∣z-c ∧ (M i:ℤ)∣v*z-A}:ℝ) - ((y:ℝ)-x)/(w*M i))| ≤
      6/(t:ℝ)*(∑ i∈I, |a i|) + 4*(t:ℝ)^4*B := by
  classical
  choose C hcw hcm using fun i ↦ EndCrt28.lift_class v w (M i) A c (mp i) (cp i).symm
  have he (i : ι) : (#{z∈Ioc x y | (w:ℤ)∣z-c ∧ (M i:ℤ)∣v*z-A}:ℝ) = EndCrt28.ct x y (C i) (w*M i) := by
    unfold EndCrt28.ct;congr 2;ext z;simp only [mem_filter,EndCrt28.class_iff (cp i).symm (hcw i) (hcm i)]
  simp_rw [he,← Nat.cast_mul]
  have hm (i : ι) (_ : i∈I) : 0<w*M i := Nat.mul_pos wp (mp i)
  have hd : t^3≤t^4 := Nat.pow_le_pow_right tp (by norm_num)
  have hM := low_floor I a C (fun i ↦ w*M i) x y hxy hm (pow_pos tp 3) hd hB
  have hmodes (V:ℤ) (hV:V∈({x,y}:Finset ℤ)) (l:ℤ) (hl:0<l.natAbs) (hm':l.natAbs<t^4) :
      ‖∑ i∈I,(a i:ℂ)*phase ((l:ℝ)*(((V:ℝ)-C i)/(w*M i:ℕ)))‖ ≤ B ∧
      ‖∑ i∈I,((|a i|:ℝ):ℂ)*phase ((l:ℝ)*(((V:ℝ)-C i)/(w*M i:ℕ)))‖ ≤ B := by
    obtain ⟨d,q,j,hpd,hpq,hqd,hlj,hj,hdd⟩ := EndCrt28.conductor (v*w) (Nat.mul_pos vp wp) l
    let _ : NeZero q := ⟨hpq.ne'⟩
    have hq : q∣v*w := hqd ▸ dvd_mul_left q d
    obtain ⟨U,hU⟩ := EndCrt28.phase_unit hq hj red bad
    have Em (i : ι) : phase ((l:ℝ)*(((V:ℝ)-C i)/(w*M i:ℕ))) = split_mode U ((cp i).of_dvd_right hq) v w A l V := by
      have E := EndCrt28.endpoint_reduced vp wp (mp i) ((cp i).of_dvd_right hq) (hcw i) (hcm i)
        hpd hqd hlj (V:ℝ)
      unfold phase split_mode;unfold phase;rw [hU]
      convert E using 2 <;> push_cast <;> ring
    simp only [Em];exact H V hV l hl hm' d q hpd hdd hqd.symm hq U
  apply (hM hmodes).trans
  push_cast
  have T := tune t tp;push_cast at T
  have Z := mul_le_mul_of_nonneg_left T (sum_nonneg (s:=I) (fun i _ ↦ abs_nonneg (a i)))
  calc _ ≤ 2*((∑ i∈I,|a i|)*(3/(t:ℝ)) + 2*(t:ℝ)^4*B) := by linarith only [Z]
       _ = _ := by ring

end Erdos970.Saw28
