import Submission.Proof.Moderate4
import Submission.Proof.LargeBox4
import Submission.Proof.DisSaw28

/-! Actual signed CRT-count error on a frozen dyadic box at a moderate or a large period.
The count uses `(x,y]` and the model counts the whole interval, not the shorter product window.
The latter restricts only which moduli occur. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
namespace Erdos970.BoxCRT4
open ProductBox4
noncomputable section

/-- Signed sum, with the optional product slab imposed on the two modulus variables. -/
def sumBox {R : Type*} [AddCommMonoid R] (S T : Finset ℕ) (L H : ℕ) (f : ℕ → ℕ → R) : R :=
  ∑ m ∈ S, ∑ n ∈ T, if L ≤ m*n ∧ m*n < H then f m n else 0

/-- Discrepancy for one pair of moduli. -/
def jointErr (w s v : ℕ) (c A x y : ℤ) (m n : ℕ) : ℝ :=
  ((Ioc x y).filter (fun z : ℤ ↦ (w:ℤ)∣z-c ∧ ((s*m*n:ℕ):ℤ)∣v*z-A)).card -
    ((y:ℝ)-x)/((w:ℝ)*(s*m*n:ℕ))

def ang (v w s : ℕ) (A V l : ℤ) : ℝ :=
  2*Real.pi*l*((V:ℝ)-A/v)/((w:ℝ)*s)

private def mid (S T : Finset ℕ) (L H : ℕ) : Finset (S × T) :=
  univ.filter fun i ↦ L ≤ i.1.val*i.2.val ∧ i.1.val*i.2.val < H

private lemma mid_sum {R : Type*} [AddCommMonoid R] (S T : Finset ℕ) (L H : ℕ) (f : ℕ → ℕ → R) :
    (∑ i ∈ mid S T L H, f i.1.val i.2.val) = sumBox S T L H f := by
  classical
  simp only [mid,sum_filter,Fintype.sum_prod_type,sumBox]
  let F (m n : ℕ) := if L ≤ m*n ∧ m*n < H then f m n else 0
  have h1 (m : ℕ) : ∑ n : T, F m n.val = ∑ n ∈ T, F m n := sum_coe_sort T _
  exact (sum_congr rfl (fun m _ ↦ h1 m.val)).trans (sum_coe_sort S (fun m ↦ ∑ n ∈ T, F m n))

def kern {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (s : ℕ) (τ : ℝ) (m n : ℕ) : ℂ :=
  ZMod.stdAddChar ((u:ZMod q)*((s:ZMod q)*m*n)⁻¹)*phase τ m n

private lemma split_eq {q v w s m n : ℕ} [NeZero q] (u : (ZMod q)ˣ) (h : (s*m*n).Coprime q)
    (A l V : ℤ) :
    Saw28.split_mode u h v w A l V = kern u s (ang v w s A V l) m n := by
  unfold Saw28.split_mode Fejer13.phase kern phase ang
  change Complex.exp (Complex.I*(2*Real.pi*((l:ℝ)*(((V:ℝ)-A/v)/((w:ℝ)*(s*m*n:ℕ)))):ℝ)) *
    ZMod.stdAddChar ((u:ZMod q)*(((s*m*n:ℕ):ZMod q))⁻¹) = _
  push_cast
  rw [mul_comm]; congr 2; ring_nf

lemma height_bound {v w s M N t : ℕ} (hw : 0 < w) (hs : 0 < s) {A V l : ℤ} {F : ℝ}
    (hl : l.natAbs < t^4)
    (hgt : 2*Real.pi*(t:ℝ)^4*|(V:ℝ)-A/v| ≤ F*w*s*M*N) :
    |ang v w s A V l| ≤ F*M*N := by
  have wpos : (0:ℝ) < w := by exact_mod_cast hw
  have spos : (0:ℝ) < s := by exact_mod_cast hs
  have hlr : |(l:ℝ)| ≤ (t:ℝ)^4 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hl.le
  rw [ang,abs_div,abs_mul,abs_mul,abs_of_pos (show 0 < (2:ℝ)*Real.pi by positivity),
    abs_of_pos (mul_pos wpos spos), div_le_iff₀ (mul_pos wpos spos)]
  linarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlr (show 0 ≤ (2:ℝ)*Real.pi by positivity)) (abs_nonneg ((V:ℝ)-A/v))]

/-- Full-count versus independent-model comparison, relative to a bound on every reduced
endpoint Fourier mode for arbitrarily bounded coefficient functions. -/
theorem from_modes {M N s v w L H t : ℕ} (I K : Finset ℕ) (a b : ℕ → ℝ)
    (A c x y : ℤ) (hxy : x≤y) (vp : 0<v) (wp : 0<w) (sp : 0<s) (tp : 0<t)
    (hM : 0<M) (hN : 0<N) (hs : s.Coprime (v*w))
    (hI : I ⊆ Ico M (2*M)) (hK : K ⊆ Ico N (2*N))
    (ui : ∀ m∈I, m.Coprime (v*w)) (uk : ∀ n∈K, n.Coprime (v*w))
    (red : IsCoprime A (v:ℤ)) (bad : ∀ p : ℕ, p.Prime → p∣w → ¬(p:ℤ)∣A-(v:ℤ)*c)
    {U V eps : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (heps : 0 ≤ eps)
    (ha : ∀ m∈I, |a m| ≤ U) (hb : ∀ n∈K, |b n|≤V)
    (modes : ∀ Z ∈ ({x,y}:Finset ℤ), ∀ l : ℤ, 0 < l.natAbs → l.natAbs < t^4 →
      ∀ (d q : ℕ) [NeZero q], 0 < d → d∣l.natAbs → d*q=v*w → q∣v*w → ∀ u : (ZMod q)ˣ,
      ∀ f g : ℕ → ℂ, (∀ m∈I, ‖f m‖ ≤ U) → (∀ n∈K, ‖g n‖ ≤ V) →
      ‖sumBox I K L H (fun m n ↦ f m*g n*kern u s (ang v w s A Z l) m n)‖ ≤ U*V*M*N*eps) :
    |sumBox I K L H (fun m n ↦ a m*b n*jointErr w s v c A x y m n)| ≤ U*V*M*N*(6/t+4*t^4*eps) := by
  classical
  let cp (i : I×K) := ((hs.mul_left (ui _ i.1.2)).mul_left (uk _ i.2.2) : (s*i.1.val*i.2.val).Coprime (v*w))
  have ppos (i : I×K) : 0 < s*i.1.val*i.2.val :=
    Nat.mul_pos (Nat.mul_pos sp (hM.trans_le (mem_Ico.mp (hI i.1.2)).1))
      (hN.trans_le (mem_Ico.mp (hK i.2.2)).1)
  have h := Saw28.host_floor (mid I K L H) (fun i ↦ a i.1.val*b i.2.val) (fun i ↦ s*i.1.val*i.2.val)
    x y A c hxy v w vp wp ppos cp red bad t tp (B:=U*V*M*N*eps) (by positivity) ?_
  · change |∑ i ∈ mid I K L H,a i.1.val*b i.2.val*jointErr w s v c A x y i.1.val i.2.val| ≤ _ at h
    rw [mid_sum I K L H (fun m n ↦ a m*b n*jointErr w s v c A x y m n)] at h
    apply le_trans h
    have card1 : #(mid I K L H) ≤ M*N := calc
      _ ≤ #(univ:Finset (I×K)) := card_filter_le _ _
      _ = I.card*K.card := by simp
      _ ≤ _ := Nat.mul_le_mul ((card_le_card hI).trans (by simp; omega))
        ((card_le_card hK).trans (by simp; omega))
    have bound : ∑ i ∈ mid I K L H, |a i.1.val*b i.2.val| ≤ U*V*M*N := calc
      _ ≤ ∑ _i ∈ mid I K L H, U*V := by
        apply sum_le_sum; intro i _; rw [abs_mul]
        exact mul_le_mul (ha _ i.1.2) (hb _ i.2.2) (abs_nonneg _) hU
      _ = (#(mid I K L H):ℝ)*(U*V) := by simp
      _ ≤ (M*N:ℕ)*(U*V) := by gcongr
      _ = _ := by push_cast; ring
    calc _ ≤ 6/t*(U*V*M*N)+4*t^4*(U*V*M*N*eps) := by gcongr
         _ = _ := by ring
  · intro Z hZ l hl hlt d q _I hdp hd hq hqd u
    have hm := modes Z hZ l hl hlt d q hdp hd hq hqd u
    have hrep (f g : ℕ → ℂ) :
        ∑ i ∈ mid I K L H, f i.1.val*g i.2.val*Saw28.split_mode u ((cp i).of_dvd_right hqd) v w A l Z =
        sumBox I K L H (fun m n ↦ f m*g n*kern u s (ang v w s A Z l) m n) := by
      simp_rw [split_eq]; exact mid_sum I K L H (fun m n ↦ f m*g n*kern u s (ang v w s A Z l) m n)
    constructor
    · simp only [Complex.ofReal_mul]
      rw [hrep (fun m ↦ (a m:ℂ)) (fun n ↦ (b n:ℂ))]
      exact hm _ _ (by simpa [Real.norm_eq_abs] using ha) (by simpa [Real.norm_eq_abs] using hb)
    · simp only [abs_mul,Complex.ofReal_mul]
      rw [hrep (fun m ↦ ((|a m|:ℝ):ℂ)) (fun n ↦ ((|b n|:ℝ):ℂ))]
      exact hm _ _ (by simpa [Real.norm_eq_abs] using ha) (by simpa [Real.norm_eq_abs] using hb)

/-- When the original period exceeds one, clipping the possible integer anchor removes
no term, even if the fixed nonmatching modulus contains prime factors of `v`. -/
theorem anchor_free {v w : ℕ} {c A z : ℤ} (hvw : 1 < v*w) (red : IsCoprime A (v:ℤ))
    (bad : ∀ p : ℕ, p.Prime → p∣w → ¬(p:ℤ)∣A-(v:ℤ)*c) (hz : (w:ℤ)∣z-c) : (v:ℤ)*z ≠ A := by
  intro h
  have iv := Int.isUnit_iff.mp (red.symm.isUnit_of_dvd ⟨z,h.symm⟩)
  have hv : v=1 := by omega
  have hw : w≠1 := by simp [hv] at hvw; omega
  obtain ⟨p,hp,hpw⟩ := Nat.exists_prime_and_dvd hw
  apply bad p hp hpw
  rw [← h,← mul_sub]
  exact dvd_mul_of_dvd_right ((Int.natCast_dvd_natCast.mpr hpw).trans hz) _

/-- Actual dyadic signed CRT error with arbitrary unit coefficients on both axes at a
moderate original period `v*w`. The two explicit terms price the endpoint smoothing and
the nonzero Fourier modes. -/
theorem moderate_floor {M N D J s v w L H t : ℕ} (I K : Finset ℕ) (a b : ℕ → ℝ)
    (A c x y : ℤ) (hxy : x≤y) (vp : 0<v) (wp : 0<w) (sp : 0<s) (tp : 0<t)
    (dp : 0 < D) (jp : 0 < J) (hjm : J ≤ M) (hqd : t^4*(3*D*(J+1))^2 ≤ v*w)
    (hqM : v*w ≤ M) (hqN : v*w ≤ N) (hN : 2*D ≤ N) (hs : s.Coprime (v*w))
    (hI : I ⊆ Ico M (2*M)) (hK : K ⊆ Ico N (2*N))
    (ui : ∀ m∈I, m.Coprime (v*w)) (uk : ∀ n∈K, n.Coprime (v*w))
    (red : IsCoprime A (v:ℤ)) (bad : ∀ p : ℕ, p.Prime → p∣w → ¬(p:ℤ)∣A-(v:ℤ)*c)
    {U V F : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hF : 0 ≤ F) (hg : 2*(F+4)*D ≤ J)
    (hgt : ∀ Z∈({x,y}:Finset ℤ), 2*Real.pi*(t:ℝ)^4*|(Z:ℝ)-A/v| ≤ F*w*s*M*N)
    (ha : ∀ m∈I, |a m| ≤ U) (hb : ∀ n∈K, |b n|≤V) :
    |sumBox I K L H (fun m n ↦ a m*b n*jointErr w s v c A x y m n)| ≤ U*V*M*N*(6/t+12*t^4/D) := by
  have Mpos := jp.trans_le hjm
  have Npos : 0 < N := by omega
  apply (from_modes (L:=L) (H:=H) I K a b A c x y hxy vp wp sp tp Mpos Npos hs hI hK ui uk
    red bad hU hV (eps:=3/(D:ℝ)) (by positivity) ha hb ?_).trans_eq
  · ring
  · intro Z hZ l hl hlt d q _I hdp hd hq dq u f g hf hgg
    have dlow := (Nat.le_of_dvd hl hd).trans hlt.le
    have qlow : (3*D*(J+1))^2 ≤ q := by
      apply Nat.le_of_mul_le_mul_left (c:=d) _ hdp
      rw [hq]; exact (Nat.mul_le_mul_right _ dlow).trans hqd
    have qle := Nat.le_of_dvd (Nat.mul_pos vp wp) dq
    have e := Moderate4.moderate_saving (l:=L) (r:=H) dp jp hjm (qle.trans hqM) (qle.trans hqN) hN
      u (hs.of_dvd_right dq) 1 (by decide) I K f g hU hV hF (height_bound wp sp hlt (hgt Z hZ))
      hg (by simpa using (show ((3:ℝ)*D*(J+1))^2 ≤ q by exact_mod_cast qlow)) hI hK
      (fun m hm ↦ (ui _ hm).of_dvd_right dq) (fun n hn ↦ (uk _ hn).of_dvd_right dq) hf hgg
    simpa only [Int.cast_one,one_mul,sumBox,kern,mul_assoc] using e

/-- Actual dyadic signed CRT error for an arbitrary cofactor against one prime-tag side,
uniform up to a mildly super-square-root original period. -/
theorem large_floor {M N X s v w L H t : ℕ} (I K : Finset ℕ) (a b : ℕ → ℝ)
    (A c x y : ℤ) (hxy : x≤y) (vp : 0<v) (wp : 0<w) (sp : 0<s) (tp : 0<t)
    (hX : 8 ≤ X) (hM : X^20 ≤ M) (hN : 2*X ≤ N)
    (hbig : t^4*(16*M^3*X) < v*w) (hsmall : v*w ≤ M*N*X) (hs : s.Coprime (v*w))
    (hI : I ⊆ Ico M (2*M)) (hK : K ⊆ Ico N (2*N))
    (ui : ∀ m∈I, m.Prime ∧ m≠2 ∧ m.Coprime (v*w)) (uk : ∀ n∈K, n.Coprime (v*w))
    (red : IsCoprime A (v:ℤ)) (bad : ∀ p : ℕ, p.Prime → p∣w → ¬(p:ℤ)∣A-(v:ℤ)*c)
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hgt : ∀ Z∈({x,y}:Finset ℤ), 2*Real.pi*(t:ℝ)^4*|(Z:ℝ)-A/v| ≤ X*(w:ℝ)*s*M*N)
    (ha : ∀ m∈I, |a m| ≤ U) (hb : ∀ n∈K, |b n|≤V) :
    |sumBox I K L H (fun m n ↦ a m*b n*jointErr w s v c A x y m n)| ≤ U*V*M*N*(6/t+12*t^4/X) := by
  have xp : 0 < X := by omega
  have Mpos : 0 < M := (pow_pos xp 20).trans_le hM
  have Npos : 0 < N := by omega
  apply (from_modes (L:=L) (H:=H) I K a b A c x y hxy vp wp sp tp Mpos Npos hs hI hK
    (fun m hm ↦ (ui _ hm).2.2) uk red bad hU hV (eps:=3/(X:ℝ)) (by positivity) ha hb ?_).trans_eq
  · ring
  · intro Z hZ l hl hlt d q _I _hdp hd hq dq u f g hf hgg
    have dlow := (Nat.le_of_dvd hl hd).trans hlt.le
    have qhigh : 16*M^3*X < q := Nat.lt_of_mul_lt_mul_left (a:=d)
      (((Nat.mul_le_mul_right (16*M^3*X) dlow).trans_lt hbig).trans_eq hq.symm)
    have qle := Nat.le_of_dvd (Nat.mul_pos vp wp) dq
    have e := LargeBox4.large_power (l:=L) (r:=H) hX hM hN (qle.trans hsmall) qhigh
      u (hs.of_dvd_right dq) 1 (by decide) (by simp; omega) I K f g hU hV
      (height_bound wp sp hlt (hgt Z hZ)) hI hK
      (fun m hm ↦ ⟨(ui _ hm).1,(ui _ hm).2.1,(ui _ hm).2.2.of_dvd_right dq⟩)
      (fun n hn ↦ (uk _ hn).of_dvd_right dq) hf hgg
    simpa only [Int.cast_one,one_mul,sumBox,kern,mul_assoc] using e

#print axioms moderate_floor
#print axioms large_floor
end
end Erdos970.BoxCRT4
