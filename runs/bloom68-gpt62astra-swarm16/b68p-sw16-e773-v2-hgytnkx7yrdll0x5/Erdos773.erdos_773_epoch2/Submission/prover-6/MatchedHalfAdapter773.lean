import Submission.MiddleInput773
import Submission.MatchedHosts773
import Submission.HalfPeak773

/-! # From matched ordinary peaks on original triples to two signed full-lag hosts

The selector acts BEFORE the horizontal push. Only coordinates of host points are
relabeled; no derivative of a word at a doubled lag is asserted. -/
namespace Erdos773.MatchedHalf
noncomputable section
open Finset MiddleInput
open scoped Pointwise

abbrev Points := Finset (ℤ × UnitAddCircle)
abbrev height (K : ℕ) : ℝ := 1/(K:ℝ)/2
abbrev width (N : ℕ) : ℝ := 1/(N:ℝ)

/-- Structural polynomial identities, with the (large but fixed) coefficients unevaluated. -/
theorem loss_eq (K : ℕ) : MatchedHosts.loss K = MatchedHosts.loss 1 * K^128 := by
  simp only [MatchedHosts.loss, ObservedBSG.nextK, MatchedHosts.base, one_pow, mul_one,
    mul_pow, ← pow_mul, mul_assoc]
  rfl

theorem dbl_eq (K : ℕ) : MatchedHosts.dbl K = MatchedHosts.dbl 1 * K^3264 := by
  simp only [MatchedHosts.dbl, ObservedBSG.doubling, ObservedBSG.nextK, MatchedHosts.base,
    one_pow, mul_one, mul_pow, ← pow_mul, mul_assoc]
  rfl

theorem dbl_pos {K : ℕ} (hK : 0 < K) : 0 < MatchedHosts.dbl K := by
  unfold MatchedHosts.dbl ObservedBSG.doubling ObservedBSG.nextK MatchedHosts.base
  positivity

/-- `Y` is the ORIGINAL host. Its push is nonempty, inside `[-4N,4N]`, has the
same doubling budget, and is still a graph (fiber cap 1, not just `D`). -/
structure Slot (s : Bool) (N D : ℕ) (f : ℤ → ℂ) (τ : ℝ) (Y : Points) : Prop where
  original : MatchedHosts.Host N f τ D Y
  peak : HalfPeak.PeakHost false Y N f τ
  doubling : (HalfPeak.push s Y + HalfPeak.push s Y).card ≤ D * (HalfPeak.push s Y).card
  fiberOne : ∀ k, (HalfPeak.fiber (HalfPeak.push s Y) k).card ≤ 1
  box : ∀ p ∈ HalfPeak.push s Y, |p.1| ≤ 4*(N:ℤ)

theorem slot_of_host {N D : ℕ} {f : ℤ → ℂ} {τ : ℝ} {Y : Points}
    (h : MatchedHosts.Host N f τ D Y) (s : Bool) : Slot s N D f τ Y := by
  refine ⟨h, ?_, (HalfPeak.doubling_iff s Y D).2 h.small, (HalfPeak.fiber_cap_iff s Y 1).2 ?_, ?_⟩
  · rintro ⟨k,z⟩ hz
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨u,rfl,h.freq k u hz⟩
  · intro k
    exact card_le_one.mpr fun x hx y hy => congrArg Prod.snd
      (h.graph (HalfPeak.mem_fiber.mp hx) (HalfPeak.mem_fiber.mp hy) rfl)
  · have hb (p) (hp : p ∈ Y) : |p.1| ≤ 2*(N:ℤ) := by
      exact_mod_cast abs_le.mpr (Bias.mem_box.mp (h.bounded p hp))
    intro p hp
    simpa only [← mul_assoc, show (2:ℤ)*2=4 by decide] using HalfPeak.box_push hb p hp

theorem Slot.nonempty {s N D f τ Y} (h : Slot s N D f τ Y) : (HalfPeak.push s Y).Nonempty :=
  HalfPeak.nonempty_push.mpr h.original.nonempty

/-- Pull a tube on processed coordinates back to genuine ordinary derivative peaks
at distinct original lags. The decoding sign is false for BOTH original words. -/
theorem Slot.pullback {s N D f τ Y} (h : Slot s N D f τ Y) (v b w : ℝ) :
    ∃ (A : Finset ℤ) (ω : ℤ → ℝ),
      A.card = (HalfPeak.tubeLags (HalfPeak.push s Y) (v:UnitAddCircle) b w).card ∧
      (∀ k ∈ A, ‖((ω k - (HalfPeak.sign s (2*v)*k + HalfPeak.sign s b) : ℝ) : UnitAddCircle)‖ ≤ w) ∧
      ∀ k ∈ A, τ ≤ Bias.derivPeak N f k (2*Real.pi*ω k) :=
  HalfPeak.pullback_peaks h.peak s v b w

/-- No quotienting of original triples, no common-host assumption, and no change of sign
of the plus lag. The designated negative sign is on the plus FREQUENCY only. -/
structure Selected (R S : Finset Triple) (N K : ℕ) (g h : ℤ → ℂ) (τ : ℝ)
    (t : Triple → ℝ) (Ym Yp : Points) : Prop where
  sub : S ⊆ R
  density : N ≤ MatchedHosts.loss K * S.card
  relative : R.card ≤ (5*K*MatchedHosts.loss K) * S.card
  matched : Matched S N g h τ t
  parity : ∀ x ∈ S, m x % 2 = n x % 2
  minus : Slot false N (MatchedHosts.dbl K) g (height K) Ym
  plus : Slot true N (MatchedHosts.dbl K) h (height K) Yp
  oldHits : ∀ x ∈ S,
    HalfPeak.Hit Ym (lagMinus x) (HalfPeak.turn (eMinus (m x) (n x)) (t x)) (width N) ∧
    HalfPeak.Hit Yp (lagPlus x) (-(HalfPeak.turn (ePlus (m x) (n x)) (t x))) (width N)

/-- Direct f313 → f303 call. One real turn parameter is shared by both slots AT each
original triple, with no condition relating those parameters across different triples. -/
theorem select {R : Finset Triple} {N K : ℕ} {g h : ℤ → ℂ} {τ : ℝ} {t : Triple → ℝ}
    (hN : 0 < N) (hK : 0 < K) (hd : N ≤ K*R.card) (hτ : 1/(K:ℝ) ≤ τ)
    (hg : ∀ x ∉ Bias.box N, g x = 0) (hh : ∀ x ∉ Bias.box N, h x = 0)
    (bg : ∀ x, ‖g x‖ ≤ 1) (bh : ∀ x, ‖h x‖ ≤ 1)
    (hp : ∀ x ∈ R, m x % 2 = n x % 2)
    (cm : FiberCap R lagMinus K) (cp : FiberCap R lagPlus K) (hm : Matched R N g h τ t) :
    ∃ S Ym Yp, Selected R S N K g h τ t Ym Yp := by
  let θm (x : Triple) : ℝ := (eMinus (m x) (n x) : ℝ) * t x
  let θp (x : Triple) : ℝ := -((ePlus (m x) (n x) : ℝ) * t x)
  obtain ⟨S,hSR,Ym,Yp,hsize,hYm,hYp,hw⟩ := MatchedHosts.select R lagMinus lagPlus θm θp g h N K
    hN hK hd hg hh bg bh cm cp (fun x hx => hτ.trans (hm x hx).1) (fun x hx => hτ.trans (hm x hx).2)
  refine ⟨S,Ym,Yp,hSR,hsize,?_,hm.mono hSR,fun x hx => hp x (hSR hx),
    slot_of_host hYm false,slot_of_host hYp true,hw⟩
  have ht : 0 < 1/(K:ℝ) := by positivity
  have hbox : R.image lagMinus ⊆ Bias.box (2*N) := by
    intro k hk; obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact PeakGrid.lag_mem_of_peak hg ht (hτ.trans (hm x hx).1)
  calc
    R.card ≤ K * (R.image lagMinus).card := R.card_le_mul_card_image K (fun k _ => cm k)
    _ ≤ K * (5*N) := Nat.mul_le_mul_left K ((card_le_card hbox).trans (by rw [Bias.card_box]; omega))
    _ ≤ K * (5*(MatchedHosts.loss K * S.card)) := Nat.mul_le_mul_left K (Nat.mul_le_mul_left 5 hsize)
    _ = _ := by ring

/-- Exactly the full signed horizontal lags, with the unchanged old `a` and unchanged
width. Division by two takes place in ℝ BEFORE projection to the circle. -/
theorem Selected.hits {R S N K g h τ t Ym Yp} (hs : Selected R S N K g h τ t Ym Yp) :
    ∀ x ∈ S,
      HalfPeak.Hit (HalfPeak.push false Ym) ((m x^2-n x^2)*a x)
        ((m x^2-n x^2) • ((t x/2:ℝ):UnitAddCircle)) (width N) ∧
      HalfPeak.Hit (HalfPeak.push true Yp) ((m x^2+n x^2)*a x)
        ((m x^2+n x^2) • ((t x/2:ℝ):UnitAddCircle)) (width N) := by
  simpa only [HalfPeak.turn_zsmul] using
    HalfPeak.matched_rows S m n a false true Ym Yp (width N) hs.parity t hs.oldHits

/-- Choose a single parameter *after* each original triple. No section of a
frequency graph, or common phase shared between different triples, is an input. -/
theorem select_exists {R : Finset Triple} {N K : ℕ} {g h : ℤ → ℂ} {τ : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hd : N ≤ K*R.card) (hτ : 1/(K:ℝ) ≤ τ)
    (hg : ∀ x ∉ Bias.box N, g x = 0) (hh : ∀ x ∉ Bias.box N, h x = 0)
    (bg : ∀ x, ‖g x‖ ≤ 1) (bh : ∀ x, ‖h x‖ ≤ 1)
    (hp : ∀ x ∈ R, m x % 2 = n x % 2) (cm : FiberCap R lagMinus K) (cp : FiberCap R lagPlus K)
    (hm : ∀ x ∈ R, ∃ α : ℝ,
      τ ≤ Bias.derivPeak N g (lagMinus x) (2*Real.pi*((eMinus (m x) (n x):ℝ)*α)) ∧
      τ ≤ Bias.derivPeak N h (lagPlus x) (2*Real.pi*(-((ePlus (m x) (n x):ℝ)*α)))) :
    ∃ t S Ym Yp, Matched R N g h τ t ∧ Selected R S N K g h τ t Ym Yp := by
  classical
  choose! t hm hp' using hm
  have hw : Matched R N g h τ t := fun x hx => ⟨hm x hx,hp' x hx⟩
  obtain ⟨S,Ym,Yp,hs⟩ := select hN hK hd hτ hg hh bg bh hp cm cp hw
  exact ⟨t,S,Ym,Yp,hw,hs⟩

/-- The literal upstream dyadic domain, including row-dependent sets of SIGNED shifts.
Any additional original predicate/cut survives via `Selected.sub`. No fiber-cap or
half-lag size hypotheses on individual rows: these follow from the actual `Matched.caps`. -/
theorem select_dyadic {M N K : ℕ} {P : Finset ℕ} {A : ℕ × ℕ → Finset ℤ} {R : Finset Triple}
    {g h : ℤ → ℂ} {τ : ℝ} {t : Triple → ℝ} (hR : R ⊆ dyadicRows M P A)
    (hP : ∀ i ∈ P, i.Prime ∧ i ≠ 2)
    (hN : 0 < N) (hK : 0 < K) (hd : N ≤ K*R.card) (hτ : 1/(K:ℝ) ≤ τ)
    (hC : 4*(FrameLag.maxTau (2*N))^2 ≤ K)
    (hg : ∀ x ∉ Bias.box N, g x = 0) (hh : ∀ x ∉ Bias.box N, h x = 0)
    (bg : ∀ x, ‖g x‖ ≤ 1) (bh : ∀ x, ‖h x‖ ≤ 1) (hm : Matched R N g h τ t) :
    ∃ S Ym Yp, S ⊆ dyadicRows M P A ∧ Selected R S N K g h τ t Ym Yp := by
  have hr := fun x (hx : x ∈ R) => (dyadicRows_spec hP (hR hx)).1
  obtain ⟨cm,cp⟩ := hm.caps (lt_of_lt_of_le (by positivity : 0 < 1/(K:ℝ)) hτ) hg hh hr
  obtain ⟨S,Ym,Yp,hs⟩ := select hN hK hd hτ hg hh bg bh (fun x hx => (hr x hx).1.parity)
    (fun k => (cm k).trans hC) (fun k => (cp k).trans hC) hm
  exact ⟨S,Ym,Yp,hs.sub.trans hR,hs⟩

/-- Translate a density relative to `N` to the box volume required by row selection.
`B` may be `U*H*V` with unequal original dyadic scales `U,V`. -/
theorem Selected.box_density {R S N K g h τ t Ym Yp} (hs : Selected R S N K g h τ t Ym Yp)
    {B C : ℕ} (hb : B ≤ C*N) : B ≤ (C*MatchedHosts.loss K)*S.card :=
  hb.trans <| (Nat.mul_le_mul_left C hs.density).trans_eq (mul_assoc ..).symm

/-- Return to any exact original natural prime-label set, with no loss or sign cast on `a`. -/
theorem Selected.nat_labels {F : Finset (ℕ × ℕ × ℤ)} {R S N K g h τ t Ym Yp}
    (hs : Selected R S N K g h τ t Ym Yp) (hF : R ⊆ F.map natLabel) :
    ∃ T ⊆ F, T.map natLabel = S ∧ N ≤ MatchedHosts.loss K*T.card := by
  obtain ⟨T,hT,he⟩ := subset_map_iff.mp (hs.sub.trans hF)
  exact ⟨T,hT,he.symm,by simpa only [he,card_map] using hs.density⟩

/-- A coefficient-free budget for a growing natural height parameter. -/
theorem power_bounds {K : ℕ} (h : 2 ≤ K) :
    MatchedHosts.loss K ≤ K^612 ∧ MatchedHosts.dbl K ≤ K^15592 := by
  have h68 : 68 ≤ K^7 := (by decide : 68 ≤ 2^7).trans (Nat.pow_le_pow_left h 7)
  have h16 : 16 ≤ K^4 := (by decide : 16 ≤ 2^4).trans (Nat.pow_le_pow_left h 4)
  have hb : MatchedHosts.base K ≤ K^9 := calc
    68*K^2 ≤ K^7*K^2 := Nat.mul_le_mul_right _ h68
    _ = _ := (pow_add K 7 2).symm
  have hnext : ObservedBSG.nextK (MatchedHosts.base K) ≤ K^76 := calc
    _ ≤ K^4*(K^9)^8 := Nat.mul_le_mul h16 (Nat.pow_le_pow_left hb 8)
    _ = _ := by rw [← pow_mul, ← pow_add]
  constructor
  · calc
      _ ≤ K^4*(K^76)^8 := Nat.mul_le_mul h16 (Nat.pow_le_pow_left hnext 8)
      _ = _ := by rw [← pow_mul, ← pow_add]
  · calc
      _ ≤ K^88*(K^76)^204 := Nat.mul_le_mul (Nat.pow_le_pow_left h 88) (Nat.pow_le_pow_left hnext 204)
      _ = _ := by rw [← pow_mul, ← pow_add]

/-- A larger physical window and an original atom cap can be used directly. This pays
for mass-to-cardinality before selection and nowhere assumes a mass bound on the selected
subpiece. The sign convention at this interface is literally `t x = -freq x`. -/
theorem select_raw {R : Finset Triple} {W N K : ℕ} {g h : ℤ → ℂ} {τ μ C : ℝ}
    {freq : Triple → ℝ} (p : Triple → ℝ) (hN : 0 < N) (hW : N ≤ W) (hK : 0 < K)
    (hτ : 1/(K:ℝ) ≤ τ) (hC : 0 < C) (hfit : (N:ℝ) ≤ K*(μ/C))
    (hcap : 4*(FrameLag.maxTau (2*N))^2 ≤ K) (hr : ∀ x ∈ R, Good x ∧ a x ≠ 0)
    (hg : ∀ x ∉ Bias.box N, g x = 0) (hh : ∀ x ∉ Bias.box N, h x = 0)
    (bg : ∀ x, ‖g x‖ ≤ 1) (bh : ∀ x, ‖h x‖ ≤ 1)
    (hm : μ ≤ ∑ x ∈ R, p x) (hc : ∀ x ∈ R, p x ≤ C) (hw : Raw R W N g h τ freq) :
    ∃ S Ym Yp, Selected R S N K g h τ (fun x => -freq x) Ym Yp := by
  have ht := lt_of_lt_of_le (by positivity : 0 < 1/(K:ℝ)) hτ
  obtain ⟨hd,cm,cp,hits⟩ := prepare p hN ht hC hr hg hh hm hc (hw.restrict hW hg hh)
  have hden : (N:ℝ) ≤ (K:ℝ)*R.card := hfit.trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg K))
  exact select hN hK (by exact_mod_cast hden) hτ hg hh bg bh (fun x hx => (hr x hx).1.parity)
    (fun k => (cm k).trans hcap) (fun k => (cp k).trans hcap) hits

/-- A literal box for the original ray-row selector (not the box of the half chart).
The last coordinate is recovered in the original row-dependent signed shift set. -/
theorem Selected.signed_box {M H : ℕ} {P : Finset ℕ} {A : ℕ × ℕ → Finset ℤ}
    {R S N K g h τ t Ym Yp} (hs : Selected R S N K g h τ t Ym Yp)
    (hR : R ⊆ dyadicRows M P A) (hP : ∀ i ∈ P, i.Prime ∧ i ≠ 2)
    (hA : ∀ b ∈ dyadicPairs M P, A b ⊆ Bias.box H) {x : Triple} (hx : x ∈ S) :
    m x ∈ Icc (M:ℤ) (2*M) ∧ n x ∈ Icc (M:ℤ) (2*M) ∧ |a x| ≤ (H:ℤ) ∧
      ∃ b ∈ dyadicPairs M P, a x ∈ (A b).erase 0 ∧ natLabel (b.1,b.2,a x) = x := by
  have hd := hR (hs.sub hx)
  obtain ⟨_,hm,hn⟩ := dyadicRows_spec hP hd
  obtain ⟨b,hb,z,hz,rfl⟩ := mem_ofPairs.mp hd
  exact ⟨hm,hn,abs_le.mpr (Bias.mem_box.mp (hA b hb (mem_erase.mp hz).2)),b,hb,hz,rfl⟩

end
end Erdos773.MatchedHalf
