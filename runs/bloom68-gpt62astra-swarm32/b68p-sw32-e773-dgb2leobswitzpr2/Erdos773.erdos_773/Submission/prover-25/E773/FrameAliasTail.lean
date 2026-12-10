import Submission.E773.IntegratedAliasTail
import Submission.E773.FrameDivCount

/-! # High-order alias estimate for actual integer spin frames

The denominator incident to a frame is `(D a) * (U a) * (V a)`. Integer norm
injectivity and the divisor bound replace any distribution theory of Gaussian angles.
-/
namespace E773
noncomputable section

open scoped BigOperators
open MeasureTheory

/-- Denominator of the product grid belonging to a positive integer spin frame. -/
def frameDen (a : Ang) : ℕ := (D a).toNat * (U a).toNat * (V a).toNat

namespace FrameAlias

private def toN (a : Ang) : ℕ × ℕ := (a.1.toNat, a.2.toNat)

private theorem toN_inj {S : Finset Ang} {M : ℕ}
    (hb : ∀ a ∈ S, 0 < a.2 ∧ a.2 < a.1 ∧ a.1 ≤ (M:ℤ)) : Set.InjOn toN (S : Set Ang) := by
  intro a ha b hb' heq
  obtain ⟨_,_,_⟩ := hb a ha
  obtain ⟨_,_,_⟩ := hb b hb'
  rcases Prod.mk.inj heq with ⟨hx,hy⟩
  exact Prod.ext (by omega) (by omega)

private theorem toN_maps {a : Ang} (hp : 0 < a.2) (hlt : a.2 < a.1) :
    FrameDivCount.D (toN a) = (D a).toNat ∧ FrameDivCount.U (toN a) = (U a).toNat ∧
      FrameDivCount.V (toN a) = (V a).toNat := by
  have hx : 0 ≤ a.1 := by omega
  have hy : 0 ≤ a.2 := by omega
  have hzp : (a.1^2).toNat = a.1.toNat^2 := by simp [sq,Int.toNat_mul,hx]
  have hzp' : (a.2^2).toNat = a.2.toNat^2 := by simp [sq,Int.toNat_mul,hy]
  constructor
  · simp only [toN,FrameDivCount.D,D,Int.toNat_add (sq_nonneg _) (sq_nonneg _),hzp,hzp']
  constructor
  · dsimp only [toN,FrameDivCount.U,U]
    rw [← hzp,← hzp',← Int.toNat_sub, Int.toNat_of_nonneg (sq_nonneg _),Int.toNat_of_nonneg (sq_nonneg _)]
  · simp [toN,FrameDivCount.V,V,Int.toNat_mul,hx,hy]

private theorem toN_den {a : Ang} (hp : 0 < a.2) (hlt : a.2 < a.1) :
    FrameDivCount.D (toN a) * FrameDivCount.U (toN a) * FrameDivCount.V (toN a) = frameDen a := by
  obtain ⟨h₁,h₂,h₃⟩ := toN_maps hp hlt
  simp [frameDen,h₁,h₂,h₃]

/-- Positive-denominator and crude height bound for applying the grid sieve. -/
theorem den_bounds {a : Ang} {M : ℕ} (h : 0 < a.2 ∧ a.2 < a.1 ∧ a.1 ≤ (M:ℤ)) :
    0 < frameDen a ∧ frameDen a ≤ 4*M^6 := by
  rcases h with ⟨hp,hlt,hle⟩
  rw [← toN_den hp hlt]
  let x := a.1.toNat
  let y := a.2.toNat
  have hxy : 0 < y ∧ y < x ∧ x ≤ M := by dsimp [x,y]; omega
  have hx : x^2 ≤ M^2 := Nat.pow_le_pow_left hxy.2.2 _
  have hy : y^2 ≤ M^2 := Nat.pow_le_pow_left (by omega) _
  have hyx : y^2 < x^2 := Nat.pow_lt_pow_left hxy.2.1 (by decide)
  change 0 < (x^2+y^2)*(x^2-y^2)*(2*x*y) ∧ (x^2+y^2)*(x^2-y^2)*(2*x*y) ≤ 4*M^6
  constructor
  · have hu : 0 < x^2-y^2 := Nat.sub_pos_of_lt hyx
    have hxpos : 0 < x := by omega
    have hypos := hxy.1
    positivity
  · have hd : x^2+y^2 ≤ 2*M^2 := by omega
    have hu : x^2-y^2 ≤ M^2 := (Nat.sub_le ..).trans hx
    have hv : 2*x*y ≤ 2*M^2 := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hxy.2.2)
      (hxy.2.1.le.trans hxy.2.2)).trans_eq (by ring)
    exact (Nat.mul_le_mul (Nat.mul_le_mul hd hu) hv).trans_eq (by ring)

/-- Divisor-incidence count (integer angle version). -/
theorem div_incidence (S : Finset Ang) (M Y q : ℕ)
    (hb : ∀ a ∈ S, 0 < a.2 ∧ a.2 < a.1 ∧ a.1 ≤ (M:ℤ))
    (hinj : Set.InjOn D (S : Set Ang)) (hq : 2*Y^5 < q) :
    Y*(S.filter (fun a => q ∣ frameDen a)).card ≤ 7*M^2*q.divisors.card := by
  classical
  let S' := S.image toN
  have hb' : ∀ a ∈ S', 0<a.2 ∧ a.2<a.1 ∧ a.1≤M := by
    intro b h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_,_,_⟩ := hb a ha
    dsimp [toN]; omega
  have hinj' : Set.InjOn FrameDivCount.D (S' : Set (ℕ×ℕ)) := by
    intro a ha b hb' heq
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb'
    apply congrArg toN (hinj hc hd ?_)
    have hcp := hb c hc
    have hdp := hb d hd
    rw [(toN_maps hcp.1 hcp.2.1).1,(toN_maps hdp.1 hdp.2.1).1] at heq
    have : 0 ≤ D c := by unfold D; positivity
    have : 0 ≤ D d := by unfold D; positivity
    omega
  apply le_trans _ (FrameDivCount.card_filter_dvd_le S' M Y q hb' hinj' hq)
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn toN
  · intro a ha
    obtain ⟨ha,hq⟩ := Finset.mem_filter.mp ha
    obtain ⟨hp,ht,_⟩ := hb a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ha,?_⟩
    rwa [toN_den hp ht]
  · exact (toN_inj hb).mono (Finset.filter_subset _ _)

/-- Actual frame family with bounded height, norm injectivity, and divisor budget:
post-transposition bound as averaged Haar correlations. -/
theorem integrated_frame_tail (S : Finset Ang) (M Y K N : ℕ)
    (hN : 0<N) (hR : (4*M^6)^4 ≤ N) (hY : 0<Y)
    (hb : ∀ a ∈ S, 0 < a.2 ∧ a.2 < a.1 ∧ a.1 ≤ (M:ℤ))
    (hinj : Set.InjOn D (S : Set Ang)) (hsize : M^2 ≤ K*S.card)
    (hdiv : ∀ q : ℕ, q ≤ 4*M^6 → q.divisors.card ≤ K)
    (z : RF) (hs : supp (pos N) z) (hz : ∀ n, |z n| ≤ 1) (G : Finset ℤ) :
    avg S (fun a => ∑ g ∈ G, ∫ x : T, ‖W N z g x‖^2 *
      ∑ v ∈ (torsionGrid (frameDen a)).filter (2*Y^5 < addOrderOf ·), ‖W N z g (x+v)‖^2) ≤
      28 * (K:ℝ)^2 / Y := by
  let ρ : ℝ := 7*(K:ℝ)^2/Y
  have hcount (q : ℕ) (hq : 2*Y^5 < q) (hq' : q ≤ 4*M^6) :
      ((S.filter (fun a => q ∣ frameDen a)).card:ℝ) ≤ ρ*S.card := by
    have hc := (div_incidence S M Y q hb hinj hq).trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left 7 hsize) (hdiv q hq'))
    have hy : (0:ℝ)<Y := by exact_mod_cast hY
    dsimp only [ρ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hy]
    exact_mod_cast (by simpa only [sq, mul_assoc, mul_left_comm, mul_comm] using hc)
  apply (avg_integratedAliasTail_mul_sum_le S frameDen N (4*M^6) (2*Y^5) hN hR
    (fun a ha => den_bounds (hb a ha)) ρ (by dsimp [ρ]; positivity) hcount z hs hz G).trans_eq
  dsimp [ρ]; ring

end FrameAlias
end
end E773
