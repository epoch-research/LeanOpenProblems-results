import Submission.Proof.KeyScale31
import Submission.Proof.Volume27

/-! # One non-circular choice of expenses for structured boxes

The two opened coefficient indices are priced **before** selecting the
floor saving. The later common ceiling for direct cofactors is never used
as an index bound in the other, coarse volume sum.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Real Filter Finset
noncomputable section
namespace Erdos970.HostPay31
open HostScale31

def cut (b Y:ℝ) : ℕ := ⌊√Y/(log Y)^(b+2)⌋₊
def upper (b Y:ℝ) : ℕ := ⌊√Y*(log Y)^b⌋₊
def idx (b Y:ℝ) := upper b Y / (cut b Y+1)
def tr (b Y:ℝ) : ℕ := ⌊(log Y)^(2*b+8)⌋₊
def direct (J:ℕ) (Y:ℝ) : ℕ := ⌈((log Y)^J)^108⌉₊

structure Radii (b δ₀ Y:ℝ) : Prop where
  l : 9 ≤ log Y
  Y1 : 1 ≤ Y
  x : 0 < cut b Y
  r : 0 < upper b Y
  xub : cut b Y ≤ upper b Y
  ru : (upper b Y:ℝ) ≤ √Y*(log Y)^b
  ry : (upper b Y:ℝ) ≤ Y
  rel : (upper b Y:ℝ) ≤ (cut b Y:ℝ)*(log Y)^(2*b+3)
  j : (idx b Y:ℝ) ≤ (log Y)^(2*b+3)
  trpos : 0 < tr b Y
  tru : (tr b Y:ℝ) ≤ (log Y)^(2*b+8)
  before : (log Y)^(2*b+8) < Y^δ₀

lemma radii (b δ₀:ℝ) (hb:0≤b) (hδ:0<δ₀) : ∀ᶠ Y:ℝ in atTop, Radii b δ₀ Y := by
  have htag := (isLittleO_log_rpow_rpow_atTop (2*b+8) hδ).bound (by norm_num : (0:ℝ)<1/2)
  have hroot := (isLittleO_log_rpow_rpow_atTop b (by norm_num : 0<(1/2:ℝ))).eventuallyLE
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 9,eventually_ge_atTop (1:ℝ),
    NatBox.eventual_radii b (b+3) hb le_rfl,htag,hroot] with Y h9 hY hr ht hy
  have hy0 := zero_lt_one.trans_le hY
  let l := log Y
  have hl9 : 9≤l := h9
  have hl : 1≤l := by linarith only [hl9]
  have hl0 := zero_lt_one.trans_le hl
  let d := 2*b+3
  have hd : 0≤d := by dsimp only [d]; linarith only [hb]
  have hd1 := Real.one_le_rpow hl hd
  have hpow := Real.one_le_rpow hl hb
  have hsqrt := Real.sqrt_pos.mpr hy0
  have hu : (upper b Y:ℝ) ≤ √Y*l^b := Nat.floor_le (by positivity)
  have hx : √Y ≤ l^(b+3)*(cut b Y:ℝ) := hr.2.1
  have hpos : 0<cut b Y := by
    by_contra! ho; have he := Nat.eq_zero_of_le_zero ho; simp [he] at hx; exact (not_le.mpr hsqrt) hx
  have hxu : cut b Y ≤ upper b Y := by
    apply Nat.floor_mono; apply (div_le_iff₀ (Real.rpow_pos_of_pos hl0 _)).mpr
    apply le_trans (le_mul_of_one_le_right hsqrt.le hpow)
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hl (by linarith only [hb]))
  have hrel : (upper b Y:ℝ) ≤ (cut b Y:ℝ)*l^d := calc
    _ ≤ √Y*l^b := hu
    _ ≤ (l^(b+3)*cut b Y)*l^b := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by rw [mul_right_comm,mul_comm _ (cut b Y:ℝ),←Real.rpow_add hl0,show d=(b+3)+b by dsimp only [d]; ring]
  have hidx : (idx b Y:ℝ) ≤ l^d := calc
    _ ≤ ↑(upper b Y)/((cut b Y:ℝ)+1) := by simpa [idx] using (Nat.cast_div_le (m:=upper b Y) (n:=cut b Y+1) (α:=ℝ))
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (hrel.trans (by rw [mul_comm (cut b Y:ℝ)]; gcongr; linarith))
  have hbd : l^b ≤ √Y := by
    simpa only [l,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hl0.le b),←Real.sqrt_eq_rpow,abs_of_nonneg hsqrt.le] using hy
  have hrex := (mul_le_mul_of_nonneg_left hbd hsqrt.le).trans_eq (Real.mul_self_sqrt hy0.le)
  have htu : (tr b Y:ℝ) ≤ l^(2*b+8) := Nat.floor_le (by positivity)
  have htr : 1 ≤ tr b Y := Nat.le_floor (by simp only [Nat.cast_one]; exact Real.one_le_rpow hl (by linarith only [hb]))
  have ht' : l^(2*b+8) ≤ (1/2:ℝ)*Y^δ₀ := by
    simpa only [l,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hl0.le _),abs_of_nonneg (Real.rpow_nonneg hy0.le _)] using ht
  exact ⟨h9,hY,hpos,hpos.trans_le hxu,hxu,hu,hu.trans hrex,hrel,hidx,htr,htu,
    ht'.trans_lt (by linarith only [Real.rpow_pos_of_pos hy0 δ₀])⟩


/-- The common logarithmic saving exponent; only the two opened indices,
NOT the later direct cofactor ceiling or the gcd-tail cap, enter here. -/
def bill (b:ℝ) := 2*b+2*(2*b+3)+20

def fee (τ D:ℕ) : ℝ := 6/(τ:ℝ)+44*(τ:ℝ)^4/((D:ℝ)/2)

def SummableCells (b:ℝ) (Y:ℕ) (τ D:ℕ) : Prop :=
  ∀ (S:Finset Volume27.Rect) (large:Volume27.Rect → Bool) (z:Volume27.Rect→ℝ),
    (∀x∈S,∀i,0<x.a i) → (∀x∈S,∀i,x.j i ≤ idx b Y) →
    (∀x∈S,x.left (large x)≤upper b Y) → (∀x∈S,x.right (large x)≤upper b Y) →
    (∀x∈S,|z x|≤(Real.log Y*fee τ D)*x.vol) → |∑x∈S,z x|≤Y

/-- Convert *the actual, less favorable* high-frequency price to a whole
signed sum over the original rectangular address type. -/
lemma sum_clock (b:ℝ) (hb:0≤b) : ∀ᶠ Y:ℕ in atTop,∀ (δ₀:ℝ) (τ D:ℕ), Radii b δ₀ Y →
    fee τ D ≤ 2*((log Y)^(bill b+2))⁻¹ → SummableCells b Y τ D := by
  have co : Tendsto (fun n:ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [co.eventually (Volume27.Rect.error_saving (E:=ℝ) 0 b (2*b+3) (by linarith only [hb]))] with Y h
  intro δ₀ τ D hr hp S large z ha hj h1 h2 he
  let l := log Y
  have hl2 : 2≤l := by dsimp only [l]; linarith only [hr.l]
  have hl0 : 0<l := by linarith
  have hfee : l*fee τ D ≤ l^(-(bill b)) := calc
    _ ≤ l*(2*(l^(bill b+2))⁻¹) := mul_le_mul_of_nonneg_left hp hl0.le
    _ = (2/l)*(l^(bill b))⁻¹ := by rw [Real.rpow_add hl0 (bill b) 2,Real.rpow_two]; field_simp
    _ ≤ 1*(l^(bill b))⁻¹ := mul_le_mul_of_nonneg_right ((div_le_one hl0).mpr hl2) (by positivity)
    _ = _ := by rw [one_mul,Real.rpow_neg hl0.le]
  have hh := h _ _ hr.ru hr.j S large z ha hj h1 h2 (fun x hx ↦ by
    rw [Real.norm_eq_abs,add_zero]
    exact (he x hx).trans (mul_le_mul_of_nonneg_right hfee (by positivity)))
  simpa only [neg_zero,Real.rpow_zero,mul_one,Real.norm_eq_abs] using hh

/-- A distinct, later cap for all delicate AP boxes; since it is chosen
after `J`, it must NOT increase the earlier `idx` in `sum_clock`. -/
structure DirectPaid (b:ℝ) (Y J:ℕ) : Prop where
  pos : 0 < direct J Y
  tr_le : tr b Y ≤ direct J Y
  idx_le : idx b Y ≤ direct J Y
  rel : upper b Y ≤ cut b Y*direct J Y
  bounded : (direct J Y:ℝ) ≤ (log Y)^(110*J)
  square : (upper b Y:ℝ)^2 ≤ Y*(log Y)^(110*J)

lemma direct_paid {b δ₀:ℝ} {Y J:ℕ} (h:Radii b δ₀ Y) (hb:0≤b) (hj:2*b+8 ≤ (J:ℝ)) : DirectPaid b Y J := by
  let l := log Y
  let L := l^J
  have hl9 : 9≤l := h.l
  have hl : 1≤l := by linarith only [hl9]
  have hl0 := zero_lt_one.trans_le hl
  have hJ1 : 1≤J := by exact_mod_cast (show (1:ℝ)≤J by linarith only [hj,hb])
  have hLl : l ≤ L := le_self_pow₀ hl (by omega : J≠0)
  have hL1 := hl.trans hLl
  have h1 := Real.rpow_le_rpow_of_exponent_le hl hj
  rw [Real.rpow_natCast] at h1
  have h3 : l^(2*b+3) ≤ L := (Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hj] : 2*b+3≤(J:ℝ))).trans_eq (Real.rpow_natCast ..)
  have h2 : l^(2*b) ≤ L := (Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hj] : 2*b≤(J:ℝ))).trans_eq (Real.rpow_natCast ..)
  have bd : L^108 ≤ (direct J Y:ℝ) := Nat.le_ceil _
  have hL := (le_self_pow₀ hL1 (by decide : 108≠0)).trans bd
  have one108 : 1≤ L^108 := one_le_pow₀ hL1
  have h110 : L^110 = l^(110*J) := by dsimp only [L]; rw [←pow_mul,mul_comm J]
  refine ⟨by exact_mod_cast (show (0:ℝ)<direct J Y by linarith only [one108,bd]),
    by exact_mod_cast h.tru.trans (h1.trans hL), by exact_mod_cast h.j.trans (h3.trans hL),?_,?_,?_⟩
  · exact_mod_cast h.rel.trans (mul_le_mul_of_nonneg_left (h3.trans hL) (by positivity))
  · change (direct J Y:ℝ) ≤ l^(110*J)
    calc
      _ ≤ L^108+1 := (Nat.ceil_lt_add_one (show 0≤L^108 by positivity)).le
      _ ≤ L^108*L := by linarith only [one108,mul_le_mul_of_nonneg_left (show 2≤L by linarith only [hl9,hLl]) (by positivity : 0≤L^108)]
      _ = L^109 := (pow_succ L 108).symm
      _ ≤ L^110 := pow_le_pow_right₀ hL1 (by decide)
      _ = _ := h110
  · calc
      _ ≤ (√(Y:ℝ)*l^b)^2 := pow_le_pow_left₀ (by positivity) h.ru _
      _ = Y*l^(2*b) := by rw [mul_pow,Real.sq_sqrt (by positivity),←Real.rpow_mul_natCast hl0.le  b 2,show b*(2:ℕ)=2*b by norm_num; ring]
      _ ≤ Y*L^110 := mul_le_mul_of_nonneg_left (h2.trans (le_self_pow₀ hL1 (by decide : 110≠0))) (by positivity)
      _ = _ := by rw [h110]

lemma direct_box {Z:NatBox} {Y J:ℕ} {δ:ℝ} (hl:1 ≤ (log Y)^J) (f:Z.Factors Y ((log Y)^J) δ)
    (hc:Z.LowInput Y ((log Y)^J)) :
    Z.period ≤ direct J Y ∧ Z.e ≤ direct J Y ∧ Z.e' ≤ direct J Y ∧
      |(Z.A:ℝ)|+Z.v*Y ≤ (direct J Y:ℝ)*(Z.loBase:ℝ)*Z.n*Z.t := by
  obtain ⟨hq,K,hK,hh⟩ := hc
  have hd : ((log Y)^J)^108 ≤ (direct J Y:ℝ) := Nat.le_ceil _
  have hq' : Z.period ≤ direct J Y := by exact_mod_cast hq.trans ((pow_le_pow_right₀ hl (by decide : 100≤108)).trans hd)
  have zpos : 0<Z.z := Nat.pos_of_mul_pos_right (by rw [f.split]; positivity [f.G,f.R])
  have hp : Z.off≤Z.period := Nat.le_mul_of_pos_left _ f.V
  refine ⟨hq', (show Z.e≤Z.off by unfold NatBox.off; exact (Nat.le_mul_of_pos_left _ zpos).trans (Nat.le_mul_of_pos_right _ f.E')).trans (hp.trans hq'),
    (show Z.e'≤Z.off by exact Nat.le_mul_of_pos_left _ (Nat.mul_pos zpos f.E)).trans (hp.trans hq'),?_⟩
  simpa only [mul_assoc] using hh.trans (mul_le_mul_of_nonneg_right (hK.trans hd) (by positivity))


open HostFreeze29 KeyScale31

/-- A ready-to-use scale choice over the *retained* original keys. -/
def Keys (b δ₀:ℝ) (Y J τ D:ℕ) := ∀ (δ:ℝ) (C:Palette) (A B:Arm), δ₀≤δ → δ≤1/5000 →
  (∀q∈C.T,(Y:ℝ)^δ≤q ∧ (q:ℝ)≤(Y:ℝ)^(1/5000:ℝ)) → A.tagged=true → A.U≤⌊(Y:ℝ)^(δ/200)⌋₊ →
  cut b Y≤A.mLo → cut b Y≤B.mLo → B.mHi≤upper b Y → ∀(j k g r X₁ X₂ e e' p n p' t v:ℕ) (a:ℤ),
  (e,p,n)∈keys C A j (g*r) X₁ → (e',p',t)∈keys C B k (g*r) X₂ →
  g≤tr b Y → r≤tr b Y → 0<v → (v:ℝ)≤(Y:ℝ)^(δ/1000) → |(a:ℝ)|≤(Y:ℝ)^(1+δ/1000)*v →
  Flags (addr true C g r e e' p n p' t v a) (addr false C g r e e' p n p' t v a)
    (v*offMod C g r e e') Y τ D ((log Y)^J)

structure Run (b δ₀:ℝ) (Y J τ D:ℕ) : Prop where
  rad : Radii b δ₀ Y
  cap : DirectPaid b Y J
  pay : Pay ((log Y)^(bill b+2)) ((log Y)^J) τ D
  far : 1≤(D:ℝ)/2 ∧ fee τ D ≤ 2*((log Y)^(bill b+2))⁻¹
  selections : Keys b δ₀ Y J τ D
  prices : SummableCells b Y τ D

/-- After `b,δ₀` are fixed, the layer cap floor(log^(2b+8)Y) and the
actual two j-indices are charged independently, then f419 provides one
pair `(τ,D)`. The remaining direct estimate may invoke its AP theorem at
the *fixed* natural exponent `110*J`. -/
lemma run (b δ₀:ℝ) (hb:0≤b) (hδ:0<δ₀) : ∃J:ℕ, 2*b+8≤J ∧ ∀ᶠ Y:ℕ in atTop, ∃ τ D:ℕ, Run b δ₀ Y J τ D := by
  have hs : 0 ≤ bill b + 2 := by unfold bill; linarith only [hb]
  obtain ⟨J,hJ,_,h⟩ := keys_schedule b (2*b+8) (bill b+2) δ₀ hb hs hδ
  refine ⟨J,hJ,?_⟩
  have co : Tendsto (fun n:ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h,co.eventually (radii b δ₀ hb hδ),sum_clock b hb] with Y h rad sum
  obtain ⟨τ,D,pay,far,sel⟩ := h
  refine ⟨τ,D,rad,direct_paid rad hb hJ,pay,far,?_,sum _ _ _ rad far.2⟩
  intro δ C A B hlo hhi hband tag hCap xl xr u j k g r X₁ X₂ e e' p n p' t v a k1 k2 hg hr hv vs num
  have hl : 1≤log (Y:ℝ) := by linarith only [rad.l]
  have htr : (tr b Y:ℝ) ≤ (log Y)^J := rad.tru.trans ((Real.rpow_le_rpow_of_exponent_le hl hJ).trans_eq (Real.rpow_natCast ..))
  exact sel δ C A B hlo hhi hband tag hCap xl xr u j k g r X₁ X₂ e e' p n p' t v a k1 k2
    ((by exact_mod_cast hg : (g:ℝ)≤tr b Y).trans htr) ((by exact_mod_cast hr : (r:ℝ)≤tr b Y).trans htr) hv vs num


/-- The retained layers cannot contain one of the designated tag primes,
including inside an opened orthogonal cofactor. -/
lemma before_tags {b δ₀ δ Y:ℝ} (hr:Radii b δ₀ Y) {p g r:ℕ} (hg:g≤tr b Y) (ht:r≤tr b Y)
    (hδ:δ₀≤δ) (hp:Y^δ≤p) : max (idx b Y) (max g r) < p := by
  have H : (log Y)^(2*b+8) < (p:ℝ) := (hr.before.trans_le (Real.rpow_le_rpow_of_exponent_le hr.Y1 hδ)).trans_le hp
  have hg' : (tr b Y:ℝ)<p := hr.tru.trans_lt H
  have hj' : (idx b Y:ℝ)<p := hr.j.trans_lt ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hr.l]) (by linarith : 2*b+3 ≤ 2*b+8)).trans_lt H)
  exact max_lt (by exact_mod_cast hj') (max_lt (hg.trans_lt (by exact_mod_cast hg')) (ht.trans_lt (by exact_mod_cast hg')))

end Erdos970.HostPay31
