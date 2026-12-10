import Submission.Proof.JoinClip28

/-! # Transport short arithmetic-progression controls to all frozen long cofactors -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset Filter
open scoped Classical
namespace Erdos970.Ledger28
open ClipCount31

/-- Actual signed restriction to a dyad of unit residue classes; the additive cost
need not include `1/q` here. Choosing a larger physical precision pays for it. -/
def UniformAP {ι : Type*} (f : ι→ℤ→ℝ) (a : ℝ) : Prop :=
  ∀ F T : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ᶠ m:ℕ in atTop, ∀ (j:ι) (q:ℕ), 0<q → (q:ℝ)≤(Real.log m)^T →
    APBound (f j) m (2*(m:ℤ)-1) q (C/(Real.log m)^a) (C*m/(Real.log m)^F)

lemma rescale_AP {ι : Type*} (f : ι→ℤ→ℝ) {s d κ : ℝ} (hs : d<s) (hd : 0≤d) (hκ : 0<κ)
    (h : UniformAP f s) (F T : ℕ) : ∀ᶠ X:ℝ in atTop, ∀ (m q:ℕ) (j:ι), 0<q →
      κ*X ≤ Real.log m → (q:ℝ)≤X^T → APBound (f j) m (2*(m:ℤ)-1) q (X^d)⁻¹ ((m:ℝ)/(q*X^F)) := by
  let D := T+F+1
  obtain ⟨C,hC,he⟩ := h D (T+1)
  obtain ⟨m0,hm0⟩ := eventually_atTop.mp he
  have K0 := pow_pos hκ D;have K1 := pow_pos hκ (T+1);have K2 := Real.rpow_pos_of_pos hκ s
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop ((m0+1:ℝ)/κ),
    eventually_ge_atTop ((κ^(T+1))⁻¹), eventually_ge_atTop (C/κ^D),
    (tendsto_rpow_atTop (sub_pos.mpr hs)).eventually_ge_atTop (C/κ^s)] with X X1 Hm HQ HD HC
  intro m q j hq hM hqX
  have Xp : 0<X := lt_of_lt_of_le zero_lt_one X1
  have mp : m0 ≤ m := by
    have h0 := (div_le_iff₀ hκ).mp Hm
    have h1 := Real.log_le_self (Nat.cast_nonneg (α:=ℝ) m)
    have hr : (m0:ℝ) ≤ m := by linarith only [h0,hM,h1]
    exact_mod_cast hr
  have Z : 0<Real.log m := (mul_pos hκ Xp).trans_le hM
  have Hq : (q:ℝ)≤(Real.log m)^(T+1) := by
    apply hqX.trans
    calc X^T = (1:ℝ)*X^T := by ring
         _ ≤ (κ^(T+1)*X)*X^T := by
           apply mul_le_mul_of_nonneg_right _ (pow_nonneg Xp.le _)
           rw [←div_le_iff₀' K1];simpa only [one_div] using HQ
         _ = (κ*X)^(T+1) := by rw [mul_pow,pow_succ X];ring
         _ ≤ _ := by gcongr
  have p := hm0 m mp j q hq Hq
  apply ap_mono (Int.natCast_pos.mpr hq) _ _ p
  · have E := (div_le_iff₀ K2).mp HC
    have hs0 : 0 ≤ s := hd.trans hs.le
    have S1 : C*X^d ≤ (Real.log m)^s := by
      calc _ ≤ (X^(s-d)*κ^s)*X^d := by gcongr
           _ = (κ*X)^s := by rw [Real.mul_rpow hκ.le Xp.le,Real.rpow_sub Xp];field_simp
           _ ≤ _ := Real.rpow_le_rpow (by positivity) hM hs0
    rw [←one_div,div_le_div_iff₀ (Real.rpow_pos_of_pos Z s) (Real.rpow_pos_of_pos Xp d),one_mul];exact S1
  · have E := (div_le_iff₀ K0).mp HD
    have e : C*((q:ℝ)*X^F) ≤ (Real.log m)^D := by
      calc _ ≤ (X*κ^D)*(X^T*X^F) := by gcongr
           _ = (κ*X)^D := by rw [mul_pow];dsimp only [D];rw [pow_succ X,pow_add X];ring
           _ ≤ _ := by gcongr
    rw [div_le_div_iff₀ (pow_pos Z D) (mul_pos (Nat.cast_pos.mpr hq) (pow_pos Xp F))]
    nlinarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) m)]

lemma ap_on {a b : ℤ→ℝ} {M N q : ℤ} {u v : ℝ} (h : APBound a M N q u v)
    (eq : ∀ n∈Icc M N, a n=b n) : APBound b M N q u v := by
  intro l r t hl h0 h1 ht
  convert h l r t hl h0 h1 ht using 2
  apply sum_congr rfl;intro x hx;obtain ⟨L,R⟩ := mem_Icc.mp (mem_filter.mp hx).1
  exact (eq x (mem_Icc.mpr ⟨hl.trans L,R.trans h1⟩)).symm

/-- Providing the true first cofactor as a restriction of an AP-controlled family
on *this dyad* is enough. It need not coincide at any other integers. -/
structure ClipCell.Sourced {ι : Type*} (u : ClipCell) (f : ι→ℤ→ℝ) (κ X C:ℝ)
    (Y v : ℕ) (A : ℤ) (z:Row) (i:ℕ×ℕ) (T J : ℕ) : Prop where
  wp : 0<u.w
  sp : 0<u.s
  factor : ws z=u.w*u.s
  unit : IsCoprime ((v:ℤ)*u.c-A) ((v:ℤ)*u.w)
  height : (|A|:ℝ)+(v:ℝ)*(Y:ℝ) ≤ X^T*(u.s*nsize i*msize i:ℕ)
  long : κ*X ≤ Real.log (msize i)
  small : (v*u.w:ℕ) ≤ X^T
  source : ∃ j : ι, ∃ l r : ℤ, ∀ m ∈ Icc (msize i:ℤ) (2*(msize i:ℤ)-1),
      u.a m = if m∈Icc l r then f j m else 0
  second : ∀ n∈Ico (nsize i:ℤ) (2*nsize i), |u.b n|≤u.B
  bp : 0≤u.B
  cost : |u.pref| *u.B ≤ C*(1+Real.log X)^J*((z 6).totient:ℝ)⁻¹*((z 7).totient:ℝ)⁻¹

/-- Uniform AP estimates in the true `log m` scale directly price ALL genuinely
sourced small-period boxes. Both the `q=1` model and proper modulus share the same
physical cofactor. -/
theorem sourced_sum {ι : Type*} (f : ι→ℤ→ℝ) (s κ:ℝ) (sp:0 < s) (κp:0<κ)
    (ha : UniformAP f s) (T J : ℕ) (δ c ε : ℝ) (hδ : 0<δ) (hc : 0≤c) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀ Y v : ℕ, 1<Y → 0<v → ∀ A:ℤ, ∀ K L R : ℕ,
      0<K → (K:ℝ)≤X^T → R≤L*K → (R:ℝ)^2≤Y*X^T → ∀ P:Finset ℕ,
      (∀ p∈P, p.Prime ∧ (Y:ℝ)^δ≤p ∧ p≤Y) → ∀ S:Finset Row,
      (∀ z∈S, ∀ k,z k∈allowed K P k) → ∀ Z : Row→Finset (ℕ×ℕ),
      (∀ z∈S, Z z ⊆ levels L R (arm1 z) ×ˢ levels L R (arm2 z)) →
      ∀ data : Row→ℕ×ℕ→ClipCell, (∀ z∈S, ∀ i∈Z z, (data z i).Sourced f κ X c Y v A z i T J) →
      |∑ z∈S, ∑ i∈Z z,(data z i).value Y v A i| ≤ ε*Y := by
  obtain ⟨F,hel⟩ := clip_sum T J δ (s/2) c ε hδ (by positivity) hc hε
  filter_upwards [hel,rescale_AP f (d:=s/2) (by linarith) (by positivity) κp ha F T,
    eventually_ge_atTop (1:ℝ)] with X hX hh' X1
  intro Y v hY hv A K L R hK hkr hR hhi P hP S hS Z hZ data hD
  apply hX Y v hY hv A K L R hK hkr hR hhi P hP S hS Z hZ data
  intro z hz i hi
  have h := hD z hz i hi;let u := data z i;change u.Sourced f κ X c Y v A z i T J at h
  let M := msize i
  obtain ⟨j,L',R',hj⟩ := h.source
  have ap (q : ℕ) (hq:0<q) (hqq:(q:ℝ)≤X^T) := hh' M q j hq h.long hqq
  have ap' (q : ℕ) (hq:0<q) (hqq:(q:ℝ)≤X^T) :
      APBound u.a M (2*(M:ℤ)-1) q (X^(s/2))⁻¹ ((M:ℝ)/(q*X^F)) := by
    apply ap_on (ap_clip (Int.natCast_pos.mpr hq) (by positivity) (by positivity) (ap q hq hqq) L' R')
    intro m hm;exact (hj m hm).symm
  refine ⟨h.wp,h.sp,h.factor,h.unit,h.height,?_,?_,h.second,h.bp,h.cost⟩
  · simpa only [Nat.cast_mul] using ap' (v*u.w) (Nat.mul_pos hv h.wp) h.small
  · simpa only [Nat.cast_one,one_mul] using ap' 1 (by decide) (by simpa only [Nat.cast_one] using one_le_pow₀ (n:=T) X1)

end Erdos970.Ledger28
