import Submission.Proof.HostScale31

/-! # Uniform scale selection on occupied integer dyads

The tag exponent is allowed to vary from box to box within a fixed range;
the threshold for the parent length is independent of this choice.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Real Filter
noncomputable section
namespace Erdos970.HostScale31.Box

/-- The same `Y` threshold applies EVEN TO A VARYING exponent `δ≥δ₀`.
The off-monomial cutoff may grow as `Y^(δ/200)`, not `Y^(δ₀/200)`. -/
lemma eventually_bands (A δ₀:ℝ) (hδ₀:0<δ₀) :
    ∀ᶠ Y:ℝ in atTop, ∀ (δ L:ℝ) (C:Box), δ₀ ≤ δ → δ ≤ 1/5000 → L ≤ (Real.log Y)^A → C.Input Y L δ →
    (Y^(1/1250:ℝ) < C.q₀ → C.High Y L) ∧
    (C.q₀ ≤ Y^(1/1250:ℝ) → Y^(12/25:ℝ) ≤ C.n ∧ Y^(12/25:ℝ) ≤ C.t ∧ (C.Far Y L ∨ C.Mid Y L ∨ C.Direct Y L)) := by
  have H := (isLittleO_log_rpow_rpow_atTop A (show 0<δ₀/1000 by positivity)).bound (one_pos : (0:ℝ)<1)
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with Y hy hY
  intro δ L C hlo hhi hL I
  have h0 := zero_le_one.trans hY
  have hb : (Real.log Y)^A ≤ Y^(δ₀/1000) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hY) _), abs_of_nonneg (Real.rpow_nonneg h0 _),one_mul] using hy
  have H := I.pay hY hhi (hL.trans (hb.trans (Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hlo]))))
  have h4 : (Y^(1/5000:ℝ))^4 = Y^(1/1250:ℝ) := by rw [←Real.rpow_mul_natCast h0]; norm_num
  have hn : (Y^(1/5000:ℝ))^2400 = Y^(12/25:ℝ) := by rw [←Real.rpow_mul_natCast h0]; norm_num
  exact ⟨fun h => H.high (h4 ▸ h),fun h => by simpa only [hn] using H.low (h4 ▸ h)⟩

end Erdos970.HostScale31.Box

namespace Erdos970.HostScale31
open Finset

/-- An integer dyadic box. The split `z,s` of the `g*r²` part counts
multiplicities, even if the two open arms share prime divisors. -/
structure NatBox where
  g : ℕ
  r : ℕ
  e : ℕ
  e' : ℕ
  p : ℕ
  n : ℕ
  p' : ℕ
  t : ℕ
  z : ℕ
  s : ℕ
  v : ℕ
  A : ℤ

namespace NatBox
variable (B : NatBox)
def off := B.z*B.e*B.e'
def left := B.g*B.r*B.e*B.p*B.n
def right := B.g*B.r*B.e'*B.p'*B.t
def box : Box := ⟨B.g,B.r,B.e,B.e',B.p,B.n,B.p',B.t,B.off,B.v,(B.A:ℝ)/B.v⟩

structure Factors (Y L δ:ℝ) : Prop where
  G : 0<B.g
  R : 0<B.r
  E : 0<B.e
  E' : 0<B.e'
  P : 0<B.p
  N : 0<B.n
  P' : 0<B.p'
  T : 0<B.t
  V : 0<B.v
  split : B.z*B.s=B.g*B.r^2
  gs : (B.g:ℝ)≤L
  rs : (B.r:ℝ)≤L
  es : B.e≤⌊Y^(δ/200)⌋₊
  vs : (B.v:ℝ)≤Y^(δ/1000)
  num : |(B.A:ℝ)|≤Y^(1+δ/1000)*B.v

/-- For the high branch the first `p,n` are dyadic and the second arm can
be taken exactly.  For all three low branches, both tags are taken exactly
and the long `n,t` are dyadic.  Exact factors satisfy the same `Ico` clause. -/
structure Active (Y δ:ℝ) (X R:ℕ) : Prop where
  exists_hit : ∃ p∈Ico B.p (2*B.p), ∃ n∈Ico B.n (2*B.n),
    ∃ p'∈Ico B.p' (2*B.p'), ∃ t∈Ico B.t (2*B.t),
    Y^δ ≤ p ∧ (p:ℝ) ≤ Y^(1/5000:ℝ) ∧ (p':ℝ) ≤ Y^(1/5000:ℝ) ∧
    X < B.g*B.r*B.e*p*n ∧ X < B.g*B.r*B.e'*p'*t ∧ B.g*B.r*B.e'*p'*t ≤ R

lemma input {Y L δ:ℝ} {X R:ℕ} (f:B.Factors Y L δ) (a:B.Active Y δ X R) (hY:0 ≤ Y)
    (hL:64 ≤ L) (hX:√Y ≤ L*X) (hR:(R:ℝ) ≤ √Y*L) : B.box.Input Y L δ := by
  obtain ⟨p,hp,n,hn,p',hp',t,ht,mj,p1,p2,xl,xr,xu⟩ := a.exists_hit
  have zpos : 0 < B.z := Nat.pos_of_mul_pos_right (by rw [f.split]; positivity [f.G,f.R])
  have spos : 0 < B.s := Nat.pos_of_mul_pos_left (by rw [f.split]; positivity [f.G,f.R])
  have hleft : X ≤ 4*B.left := calc
    X ≤ _ := xl.le
    _ ≤ B.g*B.r*B.e*(2*B.p)*(2*B.n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (mem_Ico.mp hp).2.le) (mem_Ico.mp hn).2.le
    _ = _ := by unfold left; ring
  have hright : X ≤ 4*B.right := calc
    X ≤ _ := xr.le
    _ ≤ B.g*B.r*B.e'*(2*B.p')*(2*B.t) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (mem_Ico.mp hp').2.le) (mem_Ico.mp ht).2.le
    _ = _ := by unfold right; ring
  have hright' : B.right ≤ R := (Nat.mul_le_mul (Nat.mul_le_mul_left _ (mem_Ico.mp hp').1) (mem_Ico.mp ht).1).trans xu
  have hL0 : 0≤L := by linarith
  have hlf : (B.left:ℝ)=B.box.x := by simp [left,box,Box.x]
  have hrt : (B.right:ℝ)=B.box.x' := by simp [right,box,Box.x']
  have posle {u:ℕ} (hu:0<u) : 1 ≤ (u:ℝ) := by exact_mod_cast (show 1 ≤ u from hu)
  refine ⟨hL,posle f.G,posle f.R,posle f.E,posle f.E',posle f.P,posle f.N,posle f.P',posle f.T,f.gs,f.rs,
    mj.trans (by exact_mod_cast (mem_Ico.mp hp).2.le : (p:ℝ) ≤ 2*B.p), (by exact_mod_cast (mem_Ico.mp hp).1 : (B.p:ℝ) ≤ p).trans p1,
    (by exact_mod_cast (mem_Ico.mp hp').1 : (B.p':ℝ) ≤ p').trans p2,
    (by exact_mod_cast f.es : (B.e:ℝ) ≤ ⌊Y^(δ/200)⌋₊).trans (Nat.floor_le (Real.rpow_nonneg hY _)),?_,?_,?_,
    posle f.V,f.vs,?_,?_,?_,?_⟩
  · change (B.e:ℝ) ≤ B.off
    exact_mod_cast (show B.e ≤ B.off by unfold off; nlinarith only [Nat.mul_le_mul_right B.e zpos,Nat.mul_le_mul_left (B.z*B.e) f.E'])
  · change (B.e':ℝ) ≤ B.off
    exact_mod_cast (show B.e' ≤ B.off by unfold off; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos zpos f.E))
  · change (B.off:ℝ) ≤ (B.g:ℝ)*B.r^2*B.e*B.e'
    exact_mod_cast (show B.off ≤ B.g*B.r^2*B.e*B.e' by unfold off; gcongr; rw [←f.split]; exact Nat.le_mul_of_pos_right _ spos)
  · change |(B.A:ℝ)/B.v| ≤ _
    have hv : (0:ℝ)<B.v := by exact_mod_cast f.V
    rw [abs_div,abs_of_pos hv,div_le_iff₀ hv]; exact f.num
  · apply hX.trans
    rw [←hlf]
    have hh : (X:ℝ) ≤ 4*B.left := by exact_mod_cast hleft
    linarith only [mul_le_mul_of_nonneg_left hh hL0]
  · apply hX.trans; rw [←hrt]
    have hh : (X:ℝ) ≤ 4*B.right := by exact_mod_cast hright
    linarith only [mul_le_mul_of_nonneg_left hh hL0]
  · rw [←hrt]; exact (by exact_mod_cast hright' : (B.right:ℝ) ≤ R).trans hR

/-- The field fact used by `cofactor`, independently of squarefreeness. -/
lemma vol_eq {Y L δ:ℝ} (f:B.Factors Y L δ) : B.box.vol = (B.off:ℝ)*(B.s*B.p*B.p')*B.n*B.t := by
  have he : (B.z:ℝ)*B.s=B.g*(B.r:ℝ)^2 := by exact_mod_cast f.split
  simp only [box,Box.vol,off,Nat.cast_mul]
  linear_combination -(B.e:ℝ)*B.e'*B.p*B.n*B.p'*B.t*he

/-- The radii are exactly `cut Y B`, `upper Y B` in the final host
square. `J` may be enlarged to pay for all modes and the fixed g,r data. -/
lemma eventual_radii (B J:ℝ) (hB:0≤B) (hJ:B+3 ≤ J) :
    ∀ᶠ Y:ℝ in atTop, let L := (Real.log Y)^J
        64 ≤ L ∧ √Y ≤ L * (⌊√Y/(Real.log Y)^(B+2)⌋₊:ℝ) ∧
          (⌊√Y*(Real.log Y)^B⌋₊:ℝ) ≤ √Y*L := by
  have hh := (isLittleO_log_rpow_rpow_atTop (B+2) (by norm_num : 0<(1/2:ℝ))).bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [hh,Real.tendsto_log_atTop.eventually_ge_atTop 4,eventually_ge_atTop (1:ℝ)] with Y hh hy hy1
  let l := Real.log Y
  change (64:ℝ) ≤ l^J ∧ √Y ≤ l^J * (⌊√Y/l^(B+2)⌋₊:ℝ) ∧ (⌊√Y*l^B⌋₊:ℝ) ≤ √Y*l^J
  have hl : (4:ℝ) ≤ l := hy
  have hl0 : 0<l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hY : 0<Y := zero_lt_one.trans_le hy1
  have hp := Real.rpow_pos_of_pos hl0 (B+2)
  have hb : l^(B+2) ≤ (1/2:ℝ)*√Y := by
    simpa only [l,Real.norm_eq_abs,abs_of_nonneg hp.le,abs_of_nonneg (Real.rpow_nonneg hY.le _),Real.sqrt_eq_rpow] using hh
  have hx : 2 ≤ √Y/l^(B+2) := (le_div_iff₀ hp).mpr (by linarith only [hb])
  have hfloor := Nat.lt_floor_add_one (√Y/l^(B+2))
  have he : 2*l^(B+2) ≤ l^J := calc
    _ ≤ l*l^(B+2) := by gcongr; linarith only [hl]
    _ = l^(B+3) := by rw [show B+3=1+(B+2) by ring,Real.rpow_add hl0 1 (B+2),Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl1 hJ
  refine ⟨?_,?_,?_⟩
  · calc
      (64:ℝ) = 4^(3:ℕ) := by norm_num
      _ ≤ l^(3:ℕ) := by gcongr
      _ = l^(3:ℝ) := by norm_cast
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith only [hB,hJ])
  · have ht : √Y/l^(B+2) ≤ 2*(⌊√Y/l^(B+2)⌋₊:ℝ) := by linarith only [hx,hfloor]
    calc
      _ ≤ (2*↑⌊√Y/l^(B+2)⌋₊)*l^(B+2) := (div_le_iff₀ hp).mp ht
      _ = (2*l^(B+2))*(⌊√Y/l^(B+2)⌋₊:ℝ) := by ring
      _ ≤ _ := by gcongr
  · exact (Nat.floor_le (mul_nonneg (Real.sqrt_nonneg Y) (Real.rpow_nonneg hl0.le _))).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hl1 (by linarith only [hJ])) (Real.sqrt_nonneg _))

/-- Uniform in all integer boxes actually occupied in the floor radii, all
realizations of the shrinkable matched shelf, and all eligible host numerators. -/
lemma on_radii (B J δ₀:ℝ) (hB:0≤B) (hJ:B+3 ≤ J) (hδ₀:0<δ₀) :
    ∀ᶠ Y:ℝ in atTop, let L := (Real.log Y)^J
      ∀ (D:NatBox) (δ:ℝ), δ₀ ≤ δ → δ ≤ 1/5000 → D.Factors Y L δ →
      D.Active Y δ ⌊√Y/(Real.log Y)^(B+2)⌋₊ ⌊√Y*(Real.log Y)^B⌋₊ →
      (Y^(1/1250:ℝ) < D.box.q₀ → D.box.High Y L) ∧
      (D.box.q₀ ≤ Y^(1/1250:ℝ) → Y^(12/25:ℝ) ≤ D.box.n ∧ Y^(12/25:ℝ) ≤ D.box.t ∧ (D.box.Far Y L ∨ D.box.Mid Y L ∨ D.box.Direct Y L)) := by
  filter_upwards [eventual_radii B J hB hJ, Box.eventually_bands J δ₀ hδ₀,eventually_ge_atTop (0:ℝ)] with Y hR h Y0
  dsimp only at hR ⊢
  intro D δ hδ hδ' f a
  exact h _ _ _ hδ hδ' le_rfl (D.input f a Y0 hR.1 hR.2.1 hR.2.2)

end NatBox
end Erdos970.HostScale31
