import Submission.ExceptionalPower
import Submission.RegularPower
import Submission.GridOptimize
import Submission.TwoSupports

/-! # A power saving for every fixed generalized support

A rich unit circle double-hitting one line or one circle is counted with exponent
`2 - 1/522`, uniformly in the reference parameters and the other sites. In particular,
a catalog of `o(n^(1/522))` such supports still accounts for `o(n²)` double hits.
-/
set_option exponentiation.threshold 261
noncomputable section
open Finset EuclideanGeometry
open scoped EuclideanGeometry
namespace Erdos104
namespace SupportPower

def exponent : ℝ := 2 - (1 : ℝ)/522

private lemma exp_le {n : ℕ} (hn : 1 ≤ n) : (n:ℝ) ≤ (n:ℝ)^exponent := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (show 1≤exponent by norm_num [exponent])

open RadiusGeometry in
private lemma all_triples (A B:Finset ℂ) {r:ℝ} {n:ℕ} (hr:0<r) (hn:1≤n) (ha:A.card≤n) (hb:B.card≤n)
    (hOn:∀x∈A, ‖x‖=r) (hOff:∀p∈B, p≠0 ∧ ‖p‖≠r) :
    ((triples ((r:ℂ)^2) A B).card:ℝ) ≤ 604000000 * (n:ℝ)^exponent := by
  classical
  let J (p:ℂ) := p*star p+(r:ℂ)^2=2
  let U := B.filter J
  let V := B.filter (fun p => ¬J p)
  have hu := GridOptimize.energy_power hn (RadiusExceptional.energy_bound A U hr hn ha ((card_filter_le ..).trans hb) hOn
    (fun p hp => ⟨(hOff p (mem_filter.mp hp).1).1,(hOff p (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩))
  have hv := GridOptimize.energy_power hn (RadiusRegular.energy_bound A V hr hn ha ((card_filter_le ..).trans hb) hOn
    (fun p hp => ⟨(hOff p (mem_filter.mp hp).1).1,(hOff p (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩))
  have hs : (triples ((r:ℂ)^2) A B).card ≤ (triples ((r:ℂ)^2) A U).card + (triples ((r:ℂ)^2) A V).card := by
    apply le_trans ?_ (card_union_le ..); apply card_le_card
    rintro ⟨x,p,y⟩ h; obtain ⟨hx,hp,hy,h⟩ := mem_triples.mp h
    by_cases H:J p
    · exact mem_union_left _ (mem_triples.mpr ⟨hx,mem_filter.mpr ⟨hp,H⟩,hy,h⟩)
    · exact mem_union_right _ (mem_triples.mpr ⟨hx,mem_filter.mpr ⟨hp,H⟩,hy,h⟩)
  calc
    ((triples ((r:ℂ)^2) A B).card:ℝ) ≤ ((triples ((r:ℂ)^2) A U).card:ℝ) + ((triples ((r:ℂ)^2) A V).card:ℝ) := by exact_mod_cast hs
    _ ≤ _ := (add_le_add hu hv).trans (by rw [←add_mul]; dsimp [RadiusExceptional.energyK,RadiusRegular.energyK,exponent]; gcongr; norm_num)

open RadiusGeometry in
theorem circle_count (P:Finset ℝ²) (u:Sphere ℝ²) {n:ℕ} (hn:1≤n) (hp:P.card≤n) :
    ((DoubleHit.doubleHitCircles P u).ncard:ℝ) ≤ 604000003 * (n:ℝ)^exponent := by
  by_cases hr:0<u.radius
  · let A:= sourceSites P u; let B:=offSites P u
    have ha : A.card ≤ n := (sourceSites_card_le P u).trans hp
    have h := all_triples A B hr hn ha ((offSites_card_le P u).trans hp) (fun _ hx => (mem_sourcePart.mp hx).2) (fun _ hx => (mem_offPart.mp hx).2)
    have hT : ((DoubleHit.doubleHitCircles P u).ncard:ℝ) ≤ (triples ((u.radius:ℂ)^2) A B).card+2*(A.card:ℝ)+1 := by exact_mod_cast doubleHit_bound P u
    have hR : (A.card:ℝ) ≤ (n:ℝ) := by exact_mod_cast ha
    have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hT,h,hR,exp_le hn,hN]
  · rw [doubleHit_empty_of_nonpos P (le_of_not_gt hr),Set.ncard_empty,Nat.cast_zero]; positivity

open LineQuartic in
private lemma chord_power (A : Finset ℝ) (P : Finset Pt) {n:ℕ} (hn:1≤n) (ha:A.card≤n) (hp:P.card≤n) (hPos:∀p∈P,0<p.2) :
    (chords A P:ℝ) ≤ ((2*8324+2 : ℕ):ℝ) * (n:ℝ)^exponent := by
  apply GridOptimize.energy_power hn
  intro b hb
  have h0 := chords_integer A P hPos hn hb ha hp
  have h1 : b * ((b ^ 2)^129 * b^2) = b^261 := by rw [← pow_mul, ← pow_add, ← pow_succ']
  have h2 : b ≤ b^261 := Nat.le_self_pow (by decide) b
  apply h0.trans
  rw [Nat.mul_add, mul_left_comm b 128, h1, mul_comm b 8196]
  have h3 : 8196*b+128*b^261 ≤ 8324*b^261 := calc
    _ ≤ 8196*b^261+128*b^261 := by gcongr
    _ = _ := by ring
  gcongr; norm_num

open LineQuartic in
theorem line_count (P:Finset ℝ²) (u:Pose) {n:ℕ} (hn:1≤n) (hp:P.card≤n) :
    ((doubleLineCircles u P).ncard:ℝ) ≤ 33300 * (n:ℝ)^exponent := by
  have ha : (abscissae u P).card ≤ n := card_image_le.trans ((card_filter_le ..).trans hp)
  have hb : (folded u P).card ≤ n := card_image_le.trans ((card_filter_le ..).trans hp)
  have hd : ∀p∈folded u P, 0<p.2 := by
    intro p hx; obtain ⟨z,hz,rfl⟩ := mem_image.mp hx; exact abs_pos.mpr (mem_filter.mp hz).2
  have h := chord_power (abscissae u P) (folded u P) hn ha hb hd
  have H : ((doubleLineCircles u P).ncard:ℝ) ≤ 2*chords (abscissae u P) (folded u P) := by exact_mod_cast (line_bound_finite u P).2
  norm_num at h
  linarith

end SupportPower
namespace Support
open SupportPower Filter Asymptotics
/-- Uniform power saving for a circle or line, with unrestricted third sites. -/
theorem doubleHits_power (P:Finset ℝ²) (u:Support) {n:ℕ} (hn:1≤n) (hp:P.card≤n) :
    ((doubleHits P u).ncard:ℝ) ≤ 604000003 * (n:ℝ)^(2-(1:ℝ)/522) := by
  cases u with
  | circle u => exact circle_count P u hn hp
  | line g => rw [doubleHits_line]; exact (line_count P g hn hp).trans (by unfold exponent; gcongr; norm_num)

/-- Union bound for a finite catalog of double-hit supports. -/
theorem catalog_power (P : Finset ℝ²) (U : Finset Support) {n:ℕ} (hn:1≤n) (hp:P.card≤n) :
    (((⋃ u ∈ U, doubleHits P u).ncard):ℝ) ≤ U.card * (604000003 * (n:ℝ)^(2-(1:ℝ)/522)) := by
  classical
  calc
    _ ≤ ∑u∈U, ((doubleHits P u).ncard:ℝ) := by exact_mod_cast U.set_ncard_biUnion_le (doubleHits P)
    _ ≤ ∑_u∈U, 604000003*(n:ℝ)^(2-(1:ℝ)/522) := sum_le_sum fun _ _ => doubleHits_power P _ hn hp
    _ = _ := by simp

/-- Growing catalogs still have subquadratically many double hits if their size is
`o(n^(1/522))`. This does not count rich circles meeting three *different* supports. -/
theorem catalog_isLittleO (P : ℕ → Finset ℝ²) (hp : ∀n, (P n).card ≤ n) (U : ℕ → Finset Support)
    (hU : (fun n => ((U n).card:ℝ)) =o[atTop] (fun n:ℕ => (n:ℝ)^((1:ℝ)/522))) :
    (fun n => (((⋃ u ∈ U n, doubleHits (P n) u).ncard):ℝ)) =o[atTop] (fun n:ℕ => (n:ℝ)^2) := by
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, isLittleO_iff.mp hU (show 0 < ε / 604000003 by positivity)] with n hn h
  simp only [norm_pow, Real.norm_natCast]
  change ‖((U n).card:ℝ)‖ ≤ ε/604000003 * ‖(n:ℝ)^((1:ℝ)/522)‖ at h
  simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at h
  calc
    _ ≤ _ := catalog_power (P n) (U n) hn (hp n)
    _ ≤ (ε/604000003 * (n:ℝ)^((1:ℝ)/522)) * (604000003 * (n:ℝ)^(2-(1:ℝ)/522)) := by gcongr
    _ = ε * ((n:ℝ)^((1:ℝ)/522) * (n:ℝ)^(2-(1:ℝ)/522)) := by ring
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast (show 0 < n by omega) : (0:ℝ)<n)]; norm_num

end Support
end Erdos104
