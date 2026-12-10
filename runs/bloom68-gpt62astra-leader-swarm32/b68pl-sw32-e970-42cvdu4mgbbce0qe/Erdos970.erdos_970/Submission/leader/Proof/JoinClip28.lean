import Submission.Proof.Fiscal28
import Submission.Proof.ClipCount31

/-! # Actual small-period CRT sum from the weighted restricted Möbius AP estimates -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset Filter
open scoped Classical
namespace Erdos970.Ledger28
open ClipCount31

/-- No restriction on a signed amplitude outside `[M,2M)` is ever needed. -/
lemma ap_mono {a : ℤ→ℝ} {M U q : ℤ} (hq : 0<q) {d e d' e' : ℝ} (hd : d≤d') (he : e≤e')
    (ha : APBound a M U q d e) : APBound a M U q d' e' := by
  intro l r t hl hr hr' ht
  apply (ha l r t hl hr hr' ht).trans;gcongr

/-- Intersecting an AP-controlled row with an arbitrary ordinary subwindow keeps
the same signed prefix bounds, uniformly even for empty or truncated subwindows. -/
lemma ap_clip {a : ℤ→ℝ} {M U q : ℤ} {d e : ℝ} (hq : 0<q) (hd : 0≤d) (he : 0≤e)
    (ha : APBound a M U q d e) (L R : ℤ) :
    APBound (fun n ↦ if n∈Icc L R then a n else 0) M U q d e := by
  intro l r t hl hr hr' ht
  rw [←sum_filter]
  have h : ({n∈Icc l r | n≡t [ZMOD q]}.filter (·∈Icc L R)) =
      {n∈Icc (max l L) (min r R) | n≡t [ZMOD q]} := by
    ext n;simp only [mem_filter,mem_Icc,max_le_iff,le_min_iff];tauto
  rw [h];by_cases h0 : max l L ≤ min r R
  · refine (ha _ _ _ (hl.trans (le_max_left ..)) h0 ((min_le_left ..).trans hr') ht).trans ?_
    have hh : min r R - max l L ≤ r-l := sub_le_sub (min_le_left ..) (le_max_left ..)
    gcongr
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge h0),filter_empty,sum_empty,abs_zero];positivity

/-- Clipped points `0<t ≤ Y`, v*t≠A; independent model is *not* clipped. -/
noncomputable def box (Y v w s M N : ℕ) (A c : ℤ) (a b : ℤ→ℝ) : ℝ :=
  ∑ n∈Ico (N:ℤ) (2*N), b n * ∑ m∈Ico (M:ℤ) (2*M), a m *
    (((clipped A c v w ((s:ℤ)*n*m) Y).card:ℝ) - (Y:ℝ)/((w:ℝ)*s*n*m))

/-- Normalize the *actual* f299 box; unlike a per-mode condition, the input `hap`
is precisely a short-unit-AP bound on the first cofactor sequence alone. -/
theorem small_box {Y v w s M N K : ℕ} {A c : ℤ} {a b : ℤ→ℝ} {d D B : ℝ}
    (hv : 0<v) (hw : 0<w) (hs : 0<s) (hm : 0 < M) (hn : 0 < N) (hk : 0<K)
    (unit : IsCoprime ((v:ℤ)*c-A) ((v:ℤ)*w)) (height : |A|+v*(Y:ℤ) ≤ K*((s:ℤ)*N*M))
    (hd : 0≤d) (hD : 0<D) (hB : 0≤B) (ub : ∀ n∈Ico (N:ℤ) (2*N), |b n| ≤ B)
    (hap : APBound a M (2*M-1) ((v:ℤ)*w) d (d*M/((v*w:ℕ)*D)))
    (hap₁ : APBound a M (2*M-1) 1 d (d*M))
    (price : (K:ℝ)*((M:ℝ)*N*((w:ℝ)*s)) ≤ D*Y) :
    |box Y v w s M N A c a b| ≤ B*d*(Y:ℝ)/((w:ℝ)*s)*(6+2*Real.log K) := by
  have v' : (0:ℤ)<v := by exact_mod_cast hv
  have w' : (0:ℤ)<w := by exact_mod_cast hw
  have s' : (0:ℤ)<s := by exact_mod_cast hs
  have m' : (0:ℤ)<M := by exact_mod_cast hm
  have n' : (0:ℤ)<N := by exact_mod_cast hn
  have mzz : (M:ℤ)≤2*M-1 := by omega
  have he : Ico (M:ℤ) (2*M) = Icc (M:ℤ) (2*M-1:ℤ) := by ext n;simp only [mem_Icc,mem_Ico];omega
  let β := d*M/((v*w:ℕ)*D:ℝ)
  have HH := signed_rectangle (hM:=m') v' w' s' (by positivity) mzz n' unit height hd
    (by positivity) hap hd (by positivity) hap₁ ub
  unfold box;rw [he];apply HH.trans
  have Qp : (1:ℝ)≤(v*w:ℕ) := by exact_mod_cast Nat.mul_pos hv hw
  have MM : (M:ℝ)≤2*M-1 := by exact_mod_cast mzz
  have U := short_box (M:=(M:ℝ)) (N:=(N:ℝ)) (K:=(K:ℝ)) (Y:=(Y:ℝ)) (WS:=(w:ℝ)*s)
    (Q:=((v*w:ℕ):ℝ)) (D:=D) (d:=d) (α:=d) (β:=β) (α₁:=d) (β₁:=d*M)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) Qp hD hd
    le_rfl le_rfl le_rfl le_rfl price (by exact_mod_cast hk) MM (by linarith)
  have T := mul_le_mul_of_nonneg_left U hB
  dsimp only [β] at T
  push_cast;push_cast at T
  convert T using 1 <;> ring

/-- A genuine frozen small-period box. Each amplitude may depend on all the frozen
data; factorization is only needed within this single rectangle. -/
structure ClipCell where
  w : ℕ
  s : ℕ
  c : ℤ
  a : ℤ→ℝ
  b : ℤ→ℝ
  pref : ℝ
  B : ℝ

def msize (i : ℕ×ℕ) := 2^i.1
def nsize (i : ℕ×ℕ) := 2^i.2
noncomputable def ClipCell.value (u : ClipCell) (Y v : ℕ) (A:ℤ) (i:ℕ×ℕ) : ℝ :=
  u.pref * box Y v u.w u.s (msize i) (nsize i) A u.c u.a u.b

/-- Only the slope+additive AP tests of the first amplitude, the independent
second-amplitude sup bound, and explicit size/height constraints remain. -/
structure ClipCell.Ready (u : ClipCell) (Y v : ℕ) (A : ℤ) (z : Row) (i : ℕ×ℕ)
    (X c d : ℝ) (T J F : ℕ) : Prop where
  wp : 0 < u.w
  sp : 0 < u.s
  factor : ws z=u.w*u.s
  unit : IsCoprime ((v:ℤ)*u.c-A) ((v:ℤ)*u.w)
  height : (|A|:ℝ)+(v:ℝ)*(Y:ℝ) ≤ X^T*(u.s*nsize i*msize i:ℕ)
  ap : APBound u.a (msize i) (2*(msize i:ℤ)-1) ((v:ℤ)*u.w)
    (X^d)⁻¹ ((msize i:ℝ)/((v*u.w:ℕ)*X^F))
  refAP : APBound u.a (msize i) (2*(msize i:ℤ)-1) 1
    (X^d)⁻¹ ((msize i:ℝ)/(X^F))
  second : ∀ n∈Ico (nsize i:ℤ) (2*nsize i), |u.b n|≤u.B
  bp : 0≤u.B
  cost : |u.pref| * u.B ≤ c*(1+Real.log X)^J*((z 6).totient:ℝ)⁻¹*((z 7).totient:ℝ)⁻¹

/-- End-to-end small-period sum on the arithmetic side: no abstract cell error, no
unverified arc-discrepancy inequality. The output is a signed sum of the actual
clipped counts minus their reciprocal model. The same shortening exponent `F` is
chosen before all intervals, prime labels and amplitudes. -/
theorem clip_sum (T J : ℕ) (δ d c ε : ℝ) (hδ : 0<δ) (hd : 0<d) (hc : 0≤c) (hε:0<ε) :
    ∃ F : ℕ, ∀ᶠ X : ℝ in atTop, ∀ Y v : ℕ, 1<Y → 0<v → ∀ A:ℤ, ∀ K L R : ℕ,
      0<K → (K:ℝ) ≤ X^T → R≤L*K → (R:ℝ)^2 ≤ Y*X^T → ∀ P:Finset ℕ,
      (∀ p∈P, p.Prime ∧ (Y:ℝ)^δ≤p ∧ p ≤ Y) → ∀ S:Finset Row,
      (∀ z∈S, ∀ k,z k∈allowed K P k) → ∀ Z : Row→Finset (ℕ×ℕ),
      (∀ z∈S, Z z ⊆ levels L R (arm1 z) ×ˢ levels L R (arm2 z)) →
      ∀ data : Row→ℕ×ℕ→ClipCell, (∀ z∈S, ∀ i∈Z z, (data z i).Ready Y v A z i X c d T J F) →
      |∑ z∈S, ∑ i∈Z z,(data z i).value Y v A i| ≤ ε*Y := by
  let n := ⌈d⌉₊;let E := (T+1)+T
  refine ⟨n+E,?_⟩
  let C := c*(6+2*((T:ℝ)+1))
  have C0 : 0≤C := by dsimp [C];positivity
  filter_upwards [small_eventually T (J+1) δ d C ε hδ hd C0 hε,eventually_ge_atTop (2:ℝ)] with X hX X2
  intro Y v yP vP A K L R Kp HK HR HR' P hP S hS Z hZ data ready
  have X1 : 1 ≤ X := by linarith only [X2]
  have Xp : 0<X := by linarith only [X2]
  have Yp : (1:ℝ)<Y := by exact_mod_cast yP
  apply hX Y Yp K L R Kp HK HR P (fun p hp ↦ ⟨(hP p hp).1,(hP p hp).2.1,by exact_mod_cast (hP p hp).2.2⟩) S hS Z hZ
  intro z hz i hi
  let u := data z i;let M := msize i;let N := nsize i
  have H := ready z hz i hi;change u.Ready Y v A z i X c d T J (n+E) at H
  have Mp : 0 < M := by dsimp only [M,msize];positivity
  have Np : 0 < N := by dsimp only [N,nsize];positivity
  let k := ⌈X^T⌉₊
  have kt : X^T ≤ (k:ℝ) := Nat.le_ceil _
  have kp : 0<k := Nat.ceil_pos.mpr (pow_pos Xp _)
  have kh : (k:ℝ) ≤ X^(T+1) := by
    have t := Nat.ceil_lt_add_one (pow_nonneg Xp.le T); change (k:ℝ)<X^T+1 at t
    rw [pow_succ];nlinarith only [t,one_le_pow₀ X1 (n:=T),mul_le_mul_of_nonneg_left X2 (pow_nonneg Xp.le T)]
  have den : X^d*X^E ≤ X^(n+E) := by
    rw [pow_add X n E];apply mul_le_mul_of_nonneg_right _ (pow_nonneg Xp.le _);rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le X1 (Nat.le_ceil d)
  have Xdp : 0<X^d := Real.rpow_pos_of_pos Xp _
  let q := v*u.w
  have Qp : (0:ℝ)<q := Nat.cast_pos.mpr (Nat.mul_pos vP H.wp)
  have Mβ : (M:ℝ)/((q:ℝ)*X^(n+E)) ≤ (X^d)⁻¹ *M/((q:ℝ)*X^E) := by
    calc _ ≤ (M:ℝ)/((q:ℝ)*(X^d*X^E)) := by gcongr
         _ = _ := by ring
  have Mβ₁ : (M:ℝ)/X^(n+E) ≤ (X^d)⁻¹ *M := by
    rw [inv_mul_eq_div];apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) Xdp
    exact (le_mul_of_one_le_right Xdp.le (one_le_pow₀ X1)).trans den
  have height : |A|+(v:ℤ)*Y ≤ (k:ℤ)*((u.s:ℤ)*N*M) := by
    have h := H.height.trans (mul_le_mul_of_nonneg_right kt (show (0:ℝ)≤(u.s*nsize i*msize i:ℕ) by positivity))
    exact_mod_cast h
  obtain ⟨Li,Ri⟩ := mem_product.mp (hZ z hz hi)
  have gp : 0<z 0 := (mem_Icc.mp (show z 0∈Icc 1 K by simpa [allowed] using hS z hz 0)).1
  have size := (volumes gp Li Ri).2
  have cap : (M:ℝ)*N*((u.w:ℝ)*u.s) ≤ (R:ℝ)^2 := by
    change ws z * M * N ≤ _ at size;rw [H.factor] at size
    have V := Nat.cast_le (α:=ℝ).mpr size;push_cast at V;linarith only [V]
  have price' : (k:ℝ)*((M:ℝ)*N*((u.w:ℝ)*u.s)) ≤ X^E*(Y:ℝ) := by
    calc _ ≤ X^(T+1)*((Y:ℝ)*X^T) := mul_le_mul kh (cap.trans HR') (by positivity) (pow_nonneg Xp.le _)
         _ = _ := by dsimp only [E];rw [pow_add];ring
  have B := small_box vP H.wp H.sp Mp Np kp H.unit height (inv_nonneg.mpr Xdp.le)
    (pow_pos Xp E) H.bp H.second (ap_mono (by exact_mod_cast Nat.mul_pos vP H.wp :0<(v:ℤ)*u.w) le_rfl Mβ H.ap)
    (ap_mono (by norm_num:0<(1:ℤ)) le_rfl Mβ₁ H.refAP) price'
  have hlog := Real.log_nonneg X1
  have logcap : 6+2*Real.log k ≤ (6+2*((T:ℝ)+1))*(1+Real.log X) := by
    have hh := Real.log_le_log (Nat.cast_pos.mpr kp) kh;rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hh
    nlinarith only [hh,hlog,Nat.cast_nonneg (α:=ℝ) T]
  have hn0 : 0≤Real.log k := Real.log_nonneg (by exact_mod_cast kp)
  change |u.pref*_|≤_;rw [abs_mul]
  calc _ ≤ |u.pref| * (u.B*(X^d)⁻¹*(Y:ℝ)/((u.w:ℝ)*u.s)*(6+2*Real.log k)) := mul_le_mul_of_nonneg_left B (abs_nonneg _)
       _ = (|u.pref| *u.B) * ((X^d)⁻¹*(Y:ℝ)/((u.w:ℝ)*u.s))*(6+2*Real.log k) := by ring
       _ ≤ (c*(1+Real.log X)^J*((z 6).totient:ℝ)⁻¹*((z 7).totient:ℝ)⁻¹)*((X^d)⁻¹*(Y:ℝ)/((u.w:ℝ)*u.s))*((6+2*((T:ℝ)+1))*(1+Real.log X)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right H.cost (by positivity)) logcap (by positivity) (by positivity)
       _ = _ := by unfold C price;rw [H.factor,Nat.cast_mul,pow_succ];ring

end Erdos970.Ledger28
