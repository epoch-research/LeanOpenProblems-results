import Submission.Proof.FloorArgs31
import Submission.Proof.HostFreeze29

/-! # Scale selection on the actual frozen prime/cofactor keys

A membership witness in the two arithmetic keys supplies all the required
arm sizes; there are no arithmetic or congruence conditions across the two
keys.  The four integer coordinates may be freely taken exactly or by dyads.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Real Finset Filter
noncomputable section
namespace Erdos970.KeyScale31
open HostFreeze29 HostScale31

/-- The numeric box built on genuine primary parts of the doubled modulus. -/
def frame (C:Palette) (g r e e' p n p' t v:ℕ) (a:ℤ) : NatBox :=
  ⟨g,r,e,e',p,n,p',t,part C.Fᶜ (g*r^2),baseMod C g r,v,a⟩

@[simp] lemma off_frame (C:Palette) (g r e e' p n p' t v:ℕ) (a:ℤ) :
    (frame C g r e e' p n p' t v a).off = offMod C g r e e' := rfl
@[simp] lemma period_frame (C:Palette) (g r e e' p n p' t v:ℕ) (a:ℤ) :
    (frame C g r e e' p n p' t v a).period = v*offMod C g r e e' := rfl

/-- Group an off-bank and product-bank membership into the original key.
No positivity, coprimality or clean hypotheses are needed here. -/
lemma key_iff {C:Palette} {A:Arm} {j K X e p n:ℕ} :
    (e,p,n)∈keys C A j K X ↔ e∈offBank C A j K X ∧ (p,n)∈pairBank C A j K X e := by
  classical simp [keys,pairBank,and_assoc]

private structure Slot (C:Palette) (A:Arm) (j K e p n:ℕ) : Prop where
  shape : Shape C A e p n
  cap : Cap C A (j*K) e
  sz : Size A j (K*(e*p*n))

private lemma slot_of_key {C:Palette} {A:Arm} {j K X e p n:ℕ}
    (h:(e,p,n)∈keys C A j K X) : Slot C A j K e p n := by
  classical
  obtain ⟨he,hpn⟩ := key_iff.mp h
  simp only [offBank,mem_filter] at he
  simp only [pairBank,mem_filter,mem_product,tagBank,restBank] at hpn
  exact ⟨⟨he.2.2.1,hpn.1.1.1,hpn.1.2.2.1⟩,he.2.2.2.2,by simpa only [mul_assoc] using hpn.2.2⟩

variable {C:Palette} {A B:Arm} {j k g r e e' p n p' t P N P' T v R X X₁ X₂:ℕ} {a:ℤ} {Y L δ:ℝ}

/-- On an occupied box all delicate local numerical hypotheses are
consequences of the single common prime shelf, the single original host
height, and membership in the pre-existing finite keys. -/
lemma read_keys (h₁:(e,p,n)∈keys C A j (g*r) X₁) (h₂:(e',p',t)∈keys C B k (g*r) X₂)
    (tag:A.tagged=true) (cap:A.U≤⌊Y^(δ/200)⌋₊) (xl:X≤A.mLo) (xr:X≤B.mLo) (u:B.mHi≤R)
    (hY:1≤Y) (shelf:∀ q∈C.T,Y^δ≤(q:ℝ) ∧ (q:ℝ)≤Y^(1/5000:ℝ))
    (gs:(g:ℝ)≤L) (rs:(r:ℝ)≤L) (vp:0<v) (vs:(v:ℝ)≤Y^(δ/1000)) (num:|(a:ℝ)|≤Y^(1+δ/1000)*v)
    (hp:p∈Ico P (2*P)) (hn:n∈Ico N (2*N)) (hp':p'∈Ico P' (2*P')) (ht:t∈Ico T (2*T)) :
    let Z := frame C g r e e' P N P' T v a
    Z.Factors Y L δ ∧ Z.Active Y δ X R := by
  have s := slot_of_key h₁
  have s' := slot_of_key h₂
  have hgkr : 0 < g*r*(e*p*n) := Nat.zero_lt_of_lt s.sz.1
  have hgK := Nat.pos_of_mul_pos_right hgkr
  have hg := Nat.pos_of_mul_pos_right hgK
  have hr := Nat.pos_of_mul_pos_left hgK
  have dh {m M:ℕ} (h:m∈Ico M (2*M)) : 0<M := by have hh := (mem_Ico.mp h).2; omega
  have he : e ≤ ⌊Y^(δ/200)⌋₊ := (Nat.le_mul_of_pos_left e (on_part C.Fᶜ _).1).trans ((s.cap tag).trans cap)
  have htag : p∈C.T := by simpa [bank,tag] using s.shape.tag
  have htag' : (p':ℝ) ≤ Y^(1/5000:ℝ) := by
    cases b:B.tagged with
    | true => exact (shelf _ (by simpa [bank,b] using s'.shape.tag)).2
    | false => have h1 : p'=1 := by simpa [bank,b] using s'.shape.tag
               rw [h1,Nat.cast_one]; exact Real.one_le_rpow hY (by norm_num)
  refine ⟨⟨hg,hr,s.shape.off.1,s'.shape.off.1,dh hp,dh hn,dh hp',dh ht,vp,
    part_split C.F (Nat.mul_pos hg (pow_pos hr _)),gs,rs,he,vs,num⟩,?_⟩
  exact ⟨p,hp,n,hn,p',hp',t,ht,(shelf _ htag).1,(shelf _ htag).2,htag',
    by simpa only [frame,mul_assoc] using xl.trans_lt s.sz.1,
    by simpa only [frame,mul_assoc] using xr.trans_lt s'.sz.1,
    by simpa only [frame,mul_assoc] using s'.sz.2.1.trans u⟩

def dyad (n:ℕ) : ℕ := 2 ^ Nat.log 2 n
lemma mem_dyad {n:ℕ} (hn:0<n) : n ∈ Ico (dyad n) (2*dyad n) :=
  mem_Ico.mpr ⟨Nat.pow_log_le_self _ hn.ne',by simpa only [dyad,pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1<2) n⟩
lemma mem_exact {n:ℕ} (hn:0<n) : n ∈ Ico n (2*n) := mem_Ico.mpr ⟨le_rfl,by omega⟩

/-- Exact address used by the two retained reindexings: `large` freezes
right tag AND right rest, otherwise both tags are frozen exactly. -/
def addr (large:Bool) (C:Palette) (g r e e' p n p' t v:ℕ) (a:ℤ) : NatBox :=
  frame C g r e e' (if large then dyad p else p) (dyad n) p' (if large then t else dyad t) v a

@[simp] lemma period_addr (large:Bool) (C:Palette) (g r e e' p n p' t v:ℕ) (a:ℤ) :
    (addr large C g r e e' p n p' t v a).period = v*offMod C g r e e' := rfl

lemma keys_at (large:Bool) (h₁:(e,p,n)∈keys C A j (g*r) X₁) (h₂:(e',p',t)∈keys C B k (g*r) X₂)
    (tag:A.tagged=true) (cap:A.U≤⌊Y^(δ/200)⌋₊) (xl:X≤A.mLo) (xr:X≤B.mLo) (u:B.mHi≤R)
    (hY:1≤Y) (shelf:∀ q∈C.T,Y^δ≤(q:ℝ) ∧ (q:ℝ)≤Y^(1/5000:ℝ))
    (gs:(g:ℝ)≤L) (rs:(r:ℝ)≤L) (vp:0<v) (vs:(v:ℝ)≤Y^(δ/1000)) (num:|(a:ℝ)|≤Y^(1+δ/1000)*v) :
    let Z := addr large C g r e e' p n p' t v a
    Z.Factors Y L δ ∧ Z.Active Y δ X R := by
  have s := (slot_of_key h₁).shape
  have s' := (slot_of_key h₂).shape
  cases large
  · exact read_keys h₁ h₂ tag cap xl xr u hY shelf gs rs vp vs num (mem_exact s.tagOn.1) (mem_dyad s.rest.1) (mem_exact s'.tagOn.1) (mem_dyad s'.rest.1)
  · exact read_keys h₁ h₂ tag cap xl xr u hY shelf gs rs vp vs num (mem_dyad s.tagOn.1) (mem_dyad s.rest.1) (mem_exact s'.tagOn.1) (mem_exact s'.rest.1)


/-- The actual two endpoints in the far-height case. -/
def AllAmplitudes (Z:NatBox) (Y τ D:ℕ) : Prop :=
  ∀ z∈({0,(Y:ℤ)}:Finset ℤ), ∀ α:ℝ, 1≤α → α≤2*π*(τ:ℝ)^4 →
    let F := α*(|(z:ℝ)-Z.A/Z.v|/((Z.off:ℝ)*Z.loBase*Z.n*Z.t))
    ((D:ℝ)/2)^4 ≤ F ∧ F ≤ Z.n ∧ (Z.v:ℝ)*Z.off*F^2 ≤ Z.t

/-- Flags refer to the *same original period*, before the orientation of
these two different box addresses is chosen. -/
def Flags (H Z:NatBox) (Q Y τ D:ℕ) (L:ℝ) : Prop :=
  ((Y:ℝ)^(1/1250:ℝ)<Q → H.BigInput Y τ D) ∧
  ((Q:ℝ)≤(Y:ℝ)^(1/1250:ℝ) → (Y:ℝ)^(12/25:ℝ)≤Z.n ∧ (Y:ℝ)^(12/25:ℝ)≤Z.t ∧
    (12/25)*Real.log Y ≤ Real.log Z.n ∧
    ((Z.FarInput Y τ D ∧ AllAmplitudes Z Y τ D) ∨ Z.ModInput Y τ D ∨ Z.LowInput Y L))

/-- Uniform schedule directly over the old arithmetic key banks: the cut,
upper radius, unaligned-part cap and common rational height are the only
inputs from the host construction. The power and both error prices are
fixed before the palette or any retained key. -/
lemma keys_schedule (b j₀ A₀ δ₀:ℝ) (hb:0≤b) (hA:0≤A₀) (hδ:0<δ₀) :
    ∃ J:ℕ, j₀≤J ∧ b+3≤J ∧ ∀ᶠ Y:ℕ in atTop, let L := (Real.log Y)^J
      ∃ τ D:ℕ, Pay ((Real.log Y)^A₀) L τ D ∧
        (1≤(D:ℝ)/2 ∧ 6/(τ:ℝ)+44*(τ:ℝ)^4/(D/2) ≤ 2*((Real.log Y)^A₀)⁻¹) ∧
        ∀ (δ:ℝ) (C:Palette) (A B:Arm), δ₀≤δ → δ≤1/5000 →
        (∀q∈C.T,(Y:ℝ)^δ≤q ∧ (q:ℝ)≤(Y:ℝ)^(1/5000:ℝ)) →
        A.tagged=true → A.U≤⌊(Y:ℝ)^(δ/200)⌋₊ →
        ⌊√(Y:ℝ)/(Real.log Y)^(b+2)⌋₊≤A.mLo → ⌊√(Y:ℝ)/(Real.log Y)^(b+2)⌋₊≤B.mLo →
        B.mHi≤⌊√(Y:ℝ)*(Real.log Y)^b⌋₊ → ∀(j k g r X₁ X₂ e e' p n p' t v:ℕ) (a:ℤ),
        (e,p,n)∈keys C A j (g*r) X₁ → (e',p',t)∈keys C B k (g*r) X₂ →
        (g:ℝ)≤L → (r:ℝ)≤L → 0<v → (v:ℝ)≤(Y:ℝ)^(δ/1000) → |(a:ℝ)|≤(Y:ℝ)^(1+δ/1000)*v →
        Flags (addr true C g r e e' p n p' t v a) (addr false C g r e e' p n p' t v a)
          (v*offMod C g r e e') Y τ D L := by
  obtain ⟨J,hJ,hJ',f⟩ := NatBox.schedule b j₀ A₀ δ₀ hb hA hδ
  refine ⟨J,hJ,hJ',?_⟩
  have hcast : Tendsto (fun n:ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually f, hcast.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1] with Y hy hY hlog
  obtain ⟨τ,D,pay,all⟩ := hy
  refine ⟨τ,D,pay,NatBox.far_price pay (Real.one_le_rpow hlog hA),?_⟩
  intro δ C A B hlo hhi shelf tag cap xl xr u j k g r X₁ X₂ e e' p n p' t v a h₁ h₂ gs rs vp vs num
  have H m := keys_at m h₁ h₂ tag cap xl xr u hY shelf gs rs vp vs num
  have hhigh := (all _ _ hlo hhi (H true).1 (H true).2).1
  have hlow := (all _ _ hlo hhi (H false).1 (H false).2).2
  refine ⟨hhigh,fun hq ↦ ?_⟩
  obtain ⟨hn,ht,hh⟩ := hlow hq
  have yp := zero_lt_one.trans_le hY
  have hl := Real.log_le_log (Real.rpow_pos_of_pos yp _) hn
  rw [Real.log_rpow yp] at hl
  refine ⟨hn,ht,hl,?_⟩
  rcases hh with hh|hm
  · exact Or.inl ⟨hh,NatBox.far_args (H false).1 hh⟩
  · exact Or.inr hm

end Erdos970.KeyScale31
