import FormalConjecturesUtil
import Submission.Proof.FiscalLength13

/-! # Exact floor adapter for a rational-host residue class and its Fourier modes. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
namespace Erdos970.EndCrt28
open scoped Classical

/-- Natural interval of a signed progression, with honest endpoint conventions. -/
noncomputable def ct (a b C : ℤ) (N : ℕ) : ℝ :=
  #{x∈Ioc a b | x≡C [ZMOD (N:ℤ)]}

/-- The error in a progression count is exactly a difference of fractional parts, even
at integers and even for negative starts. -/
theorem floor_error (a b C : ℤ) (N : ℕ) (hab : a≤b) (hN : 0<N) :
    ct a b C N - ((b:ℝ)-a)/N = Int.fract (((a:ℝ)-C)/N) - Int.fract (((b:ℝ)-C)/N) := by
  have hn : (0:ℚ)<N := by exact_mod_cast hN
  have hab' : (((a:ℚ)-C)/N) ≤ (((b:ℚ)-C)/N) := by gcongr
  have hc := Int.Ioc_filter_modEq_card a b (r:=(N:ℤ)) (by exact_mod_cast hN) C
  simp only [Int.cast_natCast,max_eq_left (sub_nonneg.mpr (Int.floor_le_floor hab'))] at hc
  have hfa (j : ℤ) : ⌊((j:ℝ)-C)/N⌋ = ⌊((j:ℚ)-C)/N⌋ := by
    rw [←Rat.floor_cast (α:=ℝ) (((j:ℚ)-C)/N)];push_cast; rfl
  have he : ct a b C N = (⌊((b:ℝ)-C)/N⌋:ℝ) - (⌊((a:ℝ)-C)/N⌋:ℝ) := by
    dsimp only [ct]; rw [hfa,hfa]; exact_mod_cast hc
  rw [he];dsimp only [Int.fract]; ring

/-- Any specified matched and unmatched residue conditions admit a simultaneous lift. -/
theorem lift_class (v w M : ℕ) (A c : ℤ) (hM : 0<M) (h : (v*w).Coprime M) :
    ∃ C : ℤ, (w:ℤ)∣C-c ∧ (M:ℤ)∣v*C-A := by
  let _ : NeZero M := ⟨hM.ne'⟩
  let U := ZMod.unitOfCoprime (v*w) h
  let k : ZMod M := U⁻¹.val * ((A:ZMod M)- v*c)
  have lk : (k.val:ZMod M) = k := ZMod.natCast_zmod_val k
  refine ⟨c+(w:ℤ)*k.val,?_,?_⟩
  · exact ⟨k.val,by ring⟩
  · rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [lk,show (v:ZMod M)*(c+w*k)-A = (v*w)*k-((A:ZMod M)-v*c) by ring]
    change (v:ZMod M)*w * (U⁻¹.val * _) - _ = 0
    rw [←Nat.cast_mul, ←ZMod.coe_unitOfCoprime (v*w) h];change U.val * (U⁻¹.val * _) - _ = 0
    rw [←mul_assoc,show U.val*U⁻¹.val=1 from U.val_inv,one_mul,sub_self]

/-- The joined residue class is characterized by the two partial congruences; it
uses the full product modulus, not merely two independent indicators. -/
theorem class_iff {v w M : ℕ} {A c C : ℤ} (h : (v*w).Coprime M)
    (hw : (w:ℤ)∣C-c) (hM : (M:ℤ)∣v*C-A) (x : ℤ) :
    (x≡C [ZMOD ((w*M:ℕ):ℤ)]) ↔ (w:ℤ)∣x-c ∧ (M:ℤ)∣v*x-A := by
  have hp := Nat.coprime_mul_iff_left.mp h
  rw [Int.modEq_comm,Int.modEq_iff_dvd,Nat.cast_mul]; constructor
  · intro H
    have Wx := (dvd_mul_right (w:ℤ) (M:ℤ)).trans H
    have Mx := (dvd_mul_left (M:ℤ) (w:ℤ)).trans H
    constructor
    · simpa only [sub_add_sub_cancel] using dvd_add Wx hw
    · rw [show (v:ℤ)*x-A=v*(x-C)+(v*C-A) by ring];exact dvd_add (dvd_mul_of_dvd_right Mx (v:ℤ)) hM
  · rintro ⟨hx,hy⟩
    apply hp.2.isCoprime.mul_dvd
    · convert dvd_sub hx hw using 1;ring
    · apply hp.1.isCoprime.symm.dvd_of_dvd_mul_left
      convert dvd_sub hy hM using 1;ring

/-- Integer quotient which controls the finite part of the endpoint phase. -/
theorem finite_phase {v w M : ℕ} {A c C : ℤ} (h : M.Coprime (v*w))
    (hw : (w:ℤ)∣C-c) (hM : (M:ℤ)∣v*C-A) :
    (((A-v*C)/(M:ℤ):ℤ):ZMod (v*w)) = ((A:ZMod (v*w))-v*c) * (ZMod.unitOfCoprime M h)⁻¹.val := by
  let k := (A-v*C)/(M:ℤ)
  let U := ZMod.unitOfCoprime M h
  have hk : k*(M:ℤ)=A-v*C := Int.ediv_mul_cancel (by rwa [←neg_sub,dvd_neg])
  have hk' := congrArg (fun z:ℤ ↦ (z:ZMod (v*w))) hk
  push_cast at hk'
  have hw' : ((A-v*C:ℤ):ZMod (v*w))=((A-v*c:ℤ):ZMod (v*w)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Nat.cast_mul];rw [show A-(v:ℤ)*c-(A-v*C)=v*(C-c) by ring];exact mul_dvd_mul_left (v:ℤ) hw
  push_cast at hw'
  change (k:ZMod (v*w)) = _*U⁻¹.val
  rw [←hw',←hk'];change (k:ZMod (v*w))=k*U.val*U⁻¹.val
  rw [mul_assoc,show U.val*U⁻¹.val=1 from U.val_inv,mul_one]

/-- The true endpoint Fourier mode is the product of the real reciprocal-height
factor and a standard character at an inverse modulo `v*w`. -/
theorem endpoint {v w M : ℕ} {A c C : ℤ} (vpos : 0<v) (wpos : 0<w) (mpos : 0<M)
    (h : M.Coprime (v*w)) (hw : (w:ℤ)∣C-c) (hM : (M:ℤ)∣v*C-A)
    {Q : ℕ} [NeZero Q] (hq : Q=v*w) (l : ℤ) (V : ℝ) :
    Complex.exp (2*Real.pi*Complex.I*(l:ℂ)*((V-C)/(w*M):ℝ)) =
      Complex.exp (2*Real.pi*Complex.I*(l:ℂ)*((V-A/v)/(w*M):ℝ)) *
      ZMod.stdAddChar (N:=Q) ((l:ZMod Q)*((A:ZMod Q)-(v:ZMod Q)*(c:ZMod Q))*
        (ZMod.unitOfCoprime M (hq ▸ h))⁻¹.val) := by
  subst Q
  let k := (A-v*C)/(M:ℤ)
  have hk : k*(M:ℤ)=A-v*C := Int.ediv_mul_cancel (by rwa [←neg_sub,dvd_neg])
  have HK : (k:ℝ)*M=(A:ℝ)-(v:ℝ)*(C:ℝ) := by exact_mod_cast hk
  have vv : (v:ℝ)≠0 := Nat.cast_ne_zero.mpr vpos.ne'
  have ww : (w:ℝ)≠0 := Nat.cast_ne_zero.mpr wpos.ne'
  have mm : (M:ℝ)≠0 := Nat.cast_ne_zero.mpr mpos.ne'
  have he : (V-C)/(w*M) = (V-(A:ℝ)/v)/(w*M) + k/(v*w:ℝ) := by field_simp; linarith
  rw [he,Complex.ofReal_add,mul_add,Complex.exp_add]; congr 1
  have H := finite_phase h hw hM
  change (k:ZMod (v*w)) = _ at H
  rw [mul_assoc (l:ZMod (v*w)),←H,←Int.cast_mul,ZMod.stdAddChar_coe]
  push_cast; congr 1; ring

theorem finite_phase_at {v w M q : ℕ} {A c C : ℤ} (hq : q∣v*w) (h : M.Coprime q)
    (hw : (w:ℤ)∣C-c) (hM : (M:ℤ)∣v*C-A) :
    (((A-v*C)/(M:ℤ):ℤ):ZMod q) = ((A:ZMod q)-v*c) * (ZMod.unitOfCoprime M h)⁻¹.val := by
  let k := (A-v*C)/(M:ℤ)
  let U := ZMod.unitOfCoprime M h
  have hk : k*(M:ℤ)=A-v*C := Int.ediv_mul_cancel (by rwa [←neg_sub,dvd_neg])
  have hk' := congrArg (fun z:ℤ ↦ (z:ZMod q)) hk
  push_cast at hk'
  have hw' : ((A-v*C:ℤ):ZMod q)=((A-v*c:ℤ):ZMod q) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub];apply dvd_trans (Int.natCast_dvd_natCast.mpr hq);rw [Nat.cast_mul];rw [show A-(v:ℤ)*c-(A-v*C)=v*(C-c) by ring];exact mul_dvd_mul_left (v:ℤ) hw
  push_cast at hw'
  change (k:ZMod q) = _*U⁻¹.val
  rw [←hw',←hk'];change (k:ZMod q)=k*U.val*U⁻¹.val
  rw [mul_assoc,show U.val*U⁻¹.val=1 from U.val_inv,mul_one]

theorem endpoint_reduced {v w M d q : ℕ} [NeZero q] {l t : ℤ} {A c C : ℤ} (vpos : 0<v) (wpos : 0<w) (mpos : 0<M)
    (h : M.Coprime q) (hw : (w:ℤ)∣C-c) (hM : (M:ℤ)∣v*C-A)
    (hd : 0<d) (hq : v*w = d*q) (hl : l=(d:ℤ)*t) (V : ℝ) :
    Complex.exp (2*Real.pi*Complex.I*(l:ℂ)*((V-C)/(w*M):ℝ)) =
      Complex.exp (2*Real.pi*Complex.I*(l:ℂ)*((V-A/v)/(w*M):ℝ)) *
      ZMod.stdAddChar (N:=q) ((t:ZMod q)*((A:ZMod q)-(v:ZMod q)*(c:ZMod q))*
        (ZMod.unitOfCoprime M h)⁻¹.val) := by
  let k := (A-v*C)/(M:ℤ)
  have hk : k*(M:ℤ)=A-v*C := Int.ediv_mul_cancel (by rwa [←neg_sub,dvd_neg])
  have HK : (k:ℝ)*M=(A:ℝ)-(v:ℝ)*(C:ℝ) := by exact_mod_cast hk
  have vv : (v:ℝ)≠0 := Nat.cast_ne_zero.mpr vpos.ne'
  have ww : (w:ℝ)≠0 := Nat.cast_ne_zero.mpr wpos.ne'
  have mm : (M:ℝ)≠0 := Nat.cast_ne_zero.mpr mpos.ne'
  have he : (V-C)/(w*M) = (V-(A:ℝ)/v)/(w*M) + k/(v*w:ℝ) := by field_simp; linarith
  rw [he,Complex.ofReal_add,mul_add,Complex.exp_add]; congr 1
  have H := finite_phase_at (hq ▸ dvd_mul_left q d) h hw hM
  change (k:ZMod q) = _ at H
  rw [mul_assoc (t:ZMod q),←H,←Int.cast_mul,ZMod.stdAddChar_coe]
  congr 1; push_cast
  have dd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have qq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have R : (v:ℂ)*w=(d:ℂ)*q := by exact_mod_cast hq
  have L : (l:ℂ)=(d:ℂ)*t := by exact_mod_cast hl
  rw [R,L];field_simp

/-- The finite numerator is a unit even in arbitrary imprimitive product periods:
genuine mismatch at every prime dividing the unmatched part, reduced host at `v`. -/
theorem numerator {v w q : ℕ} {A c : ℤ} (hq : q∣v*w) (red : IsCoprime A (v:ℤ))
    (bad : ∀ p : ℕ, p.Prime → p∣w → ¬(p:ℤ)∣A-(v:ℤ)*c) :
    IsUnit ((A:ZMod q) - (v:ZMod q)*(c:ZMod q)) := by
  have hw : (A-(v:ℤ)*c).natAbs.Coprime w := by
    by_contra hn;obtain ⟨p,hp,hd,hp'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact bad p hp hp' (Int.natCast_dvd.mpr hd)
  have hwz : IsCoprime (A-(v:ℤ)*c) (w:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one];exact hw
  have hv : IsCoprime (A-(v:ℤ)*c) (v:ℤ) := by simpa [sub_eq_add_neg] using red.add_mul_left_left (-c)
  have h := (hv.mul_right hwz).map (Int.castRingHom (ZMod q))
  have he : ((v*w:ℕ):ZMod q)=0 := (ZMod.natCast_eq_zero_iff (v*w) q).mpr hq
  rw [Nat.cast_mul] at he
  change IsCoprime ((A-(v:ℤ)*c:ℤ):ZMod q) (((v:ℤ)*(w:ℤ):ℤ):ZMod q) at h
  push_cast at h
  rwa [he,isCoprime_zero_right] at h

/-- Explicit conductor factorization for an integer frequency and positive period. -/
theorem conductor (Q : ℕ) (hQ:0<Q) (l : ℤ) :
    ∃ d q : ℕ, ∃ t : ℤ, 0 < d ∧ 0 < q ∧ Q=d*q ∧ l=(d:ℤ)*t ∧ t.natAbs.Coprime q ∧ d∣l.natAbs := by
  let d := l.natAbs.gcd Q
  have h : 0<d := Nat.gcd_pos_of_pos_right l.natAbs hQ
  have dv : d∣l.natAbs := Nat.gcd_dvd_left ..
  have dq : d∣Q := Nat.gcd_dvd_right ..
  have Qe : d * (Q/d) = Q := Nat.mul_div_cancel' dq
  have dd : (d:ℤ)∣l := Int.natCast_dvd.mpr dv
  refine ⟨d,Q/d,l/d,h,?_,Qe.symm,?_,?_,dv⟩
  · by_contra! e;rw [Nat.eq_zero_of_le_zero e,mul_zero] at Qe;omega
  · rw [mul_comm,Int.ediv_mul_cancel dd]
  · rw [Int.natAbs_ediv_of_dvd dd,Int.natAbs_natCast];exact Nat.coprime_div_gcd_div_gcd h

/-- Reduced frequency times the finite numerator is a unit in the actual conductor. -/
theorem phase_unit {v w q : ℕ} {t A c : ℤ} (hq : q∣v*w) (ht : t.natAbs.Coprime q)
    (red : IsCoprime A (v:ℤ)) (bad : ∀ p : ℕ, p.Prime → p∣w → ¬(p:ℤ)∣A-(v:ℤ)*c) :
    IsUnit ((t:ZMod q)*((A:ZMod q) - (v:ZMod q)*(c:ZMod q))) := by
  have hc : IsCoprime t (q:ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one];exact ht
  have h := hc.map (Int.castRingHom (ZMod q));change IsCoprime (t:ZMod q) (((q:ℕ):ℤ):ZMod q) at h
  rw [Int.cast_natCast,ZMod.natCast_self,isCoprime_zero_right] at h
  exact h.mul (numerator hq red bad)

/-- Genuine joint count from the two partial divisibilities: no independence or
abstract distribution hypothesis. -/
theorem joined_floor {a b C c A : ℤ} {v w M : ℕ} (hab : a≤b) (wpos : 0<w) (mpos : 0<M)
    (h : (v*w).Coprime M) (hw : (w:ℤ)∣C-c) (hM : (M:ℤ)∣v*C-A) :
    (#{x∈Ioc a b | (w:ℤ)∣x-c ∧ (M:ℤ)∣v*x-A}:ℝ) - ((b:ℝ)-a)/(w*M) =
      Int.fract (((a:ℝ)-C)/(w*M)) - Int.fract (((b:ℝ)-C)/(w*M)) := by
  have he : {x∈Ioc a b | (w:ℤ)∣x-c ∧ (M:ℤ)∣v*x-A} =
      {x∈Ioc a b | x≡C [ZMOD ((w*M:ℕ):ℤ)]} := by
    ext x;simp only [mem_filter,class_iff h hw hM]
  rw [he];simpa only [ct,Nat.cast_mul] using floor_error a b C (w*M) hab (Nat.mul_pos wpos mpos)

end Erdos970.EndCrt28
