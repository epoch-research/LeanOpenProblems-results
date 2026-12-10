import Submission.Proof.Paired20
import Submission.Proof.Height20

/-! The normalized per-child receipt for the high/high signed square.  The
analytic input has no height, tag or sieve-radius parameters chosen after the
implicit constant. The density and expansion exponent in the inverse have
already been fixed when that input is used. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Host20
open Finset Filter Real HostArm20

/-- Upper bound required from the actual signed square on slots `1,...,H`.
`drop` and the compatible simultaneous lift `s` may both depend on the row.
Taking the canonical anchor and its coherent squareful lift is sufficient. -/
def SignedInput (cross : Cross) : Prop := ∀ al ah b : ℝ, 0<al → al<ah → ah≤1/10000 → 0<b →
  ∃ K : ℝ, ∀ᶠ H : ℕ in atTop, ∀ (h : ℚ) (r : ℕ→ℤ) (A : Finset ℕ),
    (h.den:ℝ) ≤ (H:ℝ)^(al/1000) → |(h.num:ℝ)| ≤ (h.den:ℝ)*(H:ℝ)^(1+al/1000) →
    A ⊆ band H al ah h r → (∑p∈A,(p:ℝ)⁻¹) ≤ 2 →
    ∃ drop s : ℤ, (∀p∈(safe H).primesLE,Int.ModEq p s (r p)) ∧
      cross 1 H drop s (extension H b (al/200) A (off H h r)) (safe H) (cut H b) (upper H b) ≤ K*H

/-- The unshifted or shifted host may use different unreduced presentations on
each edge.  Any one gives the following bound on the reduced period. -/
lemma den_le_of_population {δ : ℝ} {w N Q U : ℕ} {C r : ℕ→ℤ} {h : ℚ}
    {D E : Finset ℕ} {Z : Finset (ℕ×ℕ)} (F : Feed δ w N Q U C r h D E Z) (hδ : 0<δ) :
    h.den ≤ U := by
  have hp : 0 < (Z.card:ℝ) := (mul_pos (mul_pos hδ (by exact_mod_cast F.dlive.card_pos))
    (by exact_mod_cast F.elive.card_pos)).trans_le F.dense
  obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hp : 0<Z.card)
  obtain ⟨a,u,q,hu,hU,hf,_⟩ := F.hosted x hx
  exact (Nat.le_of_dvd hu (by rw [hf]; exact Int.natCast_dvd_natCast.mp (Rat.den_dvd a u))).trans hU

/-- A genuine inverse witness in coordinates on the interval `1,...,H`.
Only the numerator size is supplied: the small period follows from any hosted
edge.  In practice `Feed` is supplied by a deleted-pivot catalogue extraction. -/
def Population (δ κ t : ℝ) (H : ℕ) (r : ℕ→ℤ) : Prop :=
  ∃ (w N Q U : ℕ) (C : ℕ→ℤ) (h : ℚ) (D E : Finset ℕ) (Z : Finset (ℕ×ℕ)),
    (w:ℝ) ≤ (H:ℝ)^t ∧ ((max Q U : ℕ):ℝ) ≤ (H:ℝ)^t ∧ (H:ℝ)^κ ≤ N ∧
    |(h.num:ℝ)| ≤ (h.den:ℝ)*(H:ℝ)^(1+t) ∧ Feed δ w N Q U C r h D E Z

/-- The witness delivered by a bounded line list has the required normalized
height. The ambient graph height `M` and arm length `N` are different natural
scales, as in the actual inverse. -/
theorem population_of_catalogue (δ κ t : ℝ) (ht : 0<t) : ∀ᶠ H : ℕ in atTop,
    ∀ (w N Q U M G : ℕ) (C r : ℕ→ℤ) (h : ℚ) (D E : Finset ℕ) (Z : Finset (ℕ×ℕ)) (L : Finset (ℕ×ℤ)),
    (w:ℝ)≤(H:ℝ)^t → (Q:ℝ)≤(H:ℝ)^t → U≤4*G^8 → (M:ℝ)≤(H:ℝ)^(1+t/4) → (G:ℝ)≤(H:ℝ)^(t/32) →
    (H:ℝ)^κ≤N → h∈L.image (fun f ↦ (f.2:ℚ)/(f.1:ℚ)) →
    (∀ f∈L, 0<f.1 ∧ f.1≤U ∧ f.2.natAbs≤8*M*G^8) → Feed δ w N Q U C r h D E Z →
    Population δ κ t H r := by
  have toR : Tendsto ((↑):ℕ→ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [toR.eventually (height_eventually t ht), toR.eventually_gt_atTop 1,
    ((tendsto_rpow_atTop (by positivity : 0<3*t/4)).comp toR).eventually_ge_atTop 4] with H he h1 h4
  intro w N Q U M G C r h D E Z L hw hq hU hM hG hN hf hL F
  have hH : 0<(H:ℝ) := zero_lt_one.trans h1
  have hh : ((H:ℝ)^(t/32))^8=(H:ℝ)^(t/4) := by rw [←rpow_mul_natCast hH.le]; congr 1; ring
  have hU' : (U:ℝ)≤(H:ℝ)^t := calc
    _ ≤ 4*(G:ℝ)^8 := by exact_mod_cast hU
    _ ≤ (H:ℝ)^(3*t/4)*((H:ℝ)^(t/32))^8 := mul_le_mul h4 (pow_le_pow_left₀ (by positivity) hG 8) (by positivity) (by positivity)
    _ = _ := by rw [hh, ←rpow_add hH]; congr 1; ring
  obtain ⟨f,hl,hf⟩ := mem_image.mp hf
  obtain ⟨hfu,hU₁,hA₁⟩ := hL f hl
  have hA : |f.2| ≤ 8*(M:ℤ)*G^8 := by rw [Int.abs_eq_natAbs]; exact_mod_cast hA₁
  have hrat : h=Rat.divInt f.2 (f.1:ℤ) := by simpa only [Rat.divInt_eq_div, Int.cast_natCast] using hf.symm
  exact ⟨w,N,Q,U,C,h,D,E,Z,hw,by simpa only [Nat.cast_max, max_le_iff] using And.intro hq hU',hN,
    (he M G f.1 f.2 h hM hG hfu (hU₁.trans hU) hA hrat).2.2,F⟩

/-- The constants for the empirical inverse are fixed POSITIVELY before the
height exponent `t`.  This is the only population-vs-generic quantifier order
required by the local-to-root application. -/
theorem local_cap {S : Count} {cross : Cross} (paired : PairedExit S cross) (err : SignedInput cross)
    (δ κ : ℝ) (hδ : 0<δ) (hκ : 0<κ) : ∃ t>0, ∀ β : ℝ, 0≤β → ∀ᶠ H : ℕ in atTop, ∀ r : ℕ→ℤ,
      Population δ κ t H r → (S 1 H (safe H).primesLE r:ℝ) ≤ 2*H/(log H+β*log (log H)) := by
  obtain ⟨al,ah,η,u,hal,hah,hs,hη,hlen,_,hh⟩ := paired δ κ hδ hκ
  refine ⟨η,hη,?_⟩
  intro β hβ
  obtain ⟨b,hb,hpaid⟩ := hh (β/2) (by positivity)
  obtain ⟨K,hcross⟩ := err al ah b hal hah hs hb
  have t : Tendsto ((↑):ℕ→ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hpaid,hcross, t.eventually_ge_atTop 1,
    ((tendsto_log_atTop.comp tendsto_log_atTop).comp t).eventually_ge_atTop K] with H hp he h1 hK
  rintro r ⟨w,N,Q,U,C,h,D,E,Z,hw,hG,hN,hnum,F⟩
  obtain ⟨A,ha,_,hA,hsurv⟩ := hp w N Q U C r h D E Z hw hG hN F
  have ha' : η≤al/1000 := by linarith
  have hd : (h.den:ℝ) ≤ (H:ℝ)^(al/1000) := calc
    _ ≤ ((max Q U:ℕ):ℝ) := by exact_mod_cast (den_le_of_population F hδ).trans (le_max_right Q U)
    _ ≤ _ := hG.trans (rpow_le_rpow_of_exponent_le h1 ha')
  have hn : |(h.num:ℝ)| ≤ (h.den:ℝ)*(H:ℝ)^(1+al/1000) := hnum.trans <| mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le h1 (add_le_add_right ha' 1)) (by positivity)
  obtain ⟨drop,s,hr,hc⟩ := he h r A hd hn ha hA
  change K ≤ log (log (H:ℝ)) at hK
  have h := hsurv 1 (safe H).primesLE (subset_refl _) ⟨drop,s,hr,hc.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α:=ℝ) H))⟩
  calc
    _ ≤ _ := h
    _ = _ := by rw [show price H (β/2)=(log H+β*log (log H))/2 by dsimp only [price]; ring, div_div_eq_mul_div]; ring

/-- In particular, the genuine normalized primorial upper bound follows from a
single fixed positive-density inverse exception class, if all the local signed
squares are priced. No extraction for individual generic rows is needed. -/
theorem upper_of_inverse {S : Count} {cross : Cross} (paired : PairedExit S cross) (err : SignedInput cross)
    {β δ κ : ℝ} (hδ : 0<δ) (hκ : 0<κ) (hβ : 0≤β)
    (hi : ∀t>0, ∀ᶠ H:ℕ in atTop, ∀r:ℕ→ℤ,
      (S 1 H (safe H).primesLE r:ℝ) ≤ 2*H/(log H+β*log (log H)) ∨ Population δ κ t H r) :
    ∀ᶠ H:ℕ in atTop,∀r:ℕ→ℤ,(S 1 H (safe H).primesLE r:ℝ) ≤ 2*H/(log H+β*log (log H)) := by
  obtain ⟨t,ht,hcap⟩ := local_cap paired err δ κ hδ hκ
  filter_upwards [hi t ht,hcap β hβ] with H hi he
  intro r
  exact (hi r).elim id (he r)

/-- Family-restricted version, e.g. using only `fun a p ↦ 1-a`, as in the
actual primorial row readout after the origin shift. -/
theorem upper_for_family {ι : Type*} {S : Count} {cross : Cross} (paired : PairedExit S cross) (err : SignedInput cross)
    {β δ κ : ℝ} (hδ : 0<δ) (hκ : 0<κ) (hβ : 0≤β) (r : ℕ→ι→ℕ→ℤ)
    (hi : ∀t>0, ∀ᶠ H:ℕ in atTop, ∀j:ι,
      (S 1 H (safe H).primesLE (r H j):ℝ) ≤ 2*H/(log H+β*log (log H)) ∨ Population δ κ t H (r H j)) :
    ∀ᶠ H:ℕ in atTop,∀j:ι,(S 1 H (safe H).primesLE (r H j):ℝ) ≤ 2*H/(log H+β*log (log H)) := by
  obtain ⟨t,ht,hcap⟩ := local_cap paired err δ κ hδ hκ
  filter_upwards [hi t ht,hcap β hβ] with H hi he
  intro j
  exact (hi j).elim id (he (r H j))

end Erdos970.Host20
