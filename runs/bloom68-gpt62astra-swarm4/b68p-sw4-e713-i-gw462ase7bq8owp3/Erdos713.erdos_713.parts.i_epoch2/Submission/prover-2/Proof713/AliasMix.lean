import Submission.Proof713.AliasMixPlacement
import Submission.Proof713.AliasMixMoment

/-! # Loose sockets at the small-`B₂` peak

`placement_eventually` starts from just the original scalar density, excess,
a degree cap and positive loose-pair mass. The conclusion is a finite object
with all ordinary and avoidance properties needed for socket completion.
`H.Free` is intentionally not needed. -/
open Finset SimpleGraph Filter
open scoped Classical
noncomputable section
namespace Erdos713.AliasLow
open Erdos713.Seq

private def C₁ (q : ℕ) := 6*q^10*(1+12*q^2)
private def C₂ (q : ℕ) := 8000 * 2^20 * q^18 * (15+91*q)
private def cost (q : ℕ) := C₁ q + C₂ q + 1

private lemma budgets {n : ℕ} (G : SimpleGraph (Fin n)) (q t : ℕ) (ht : 0 < t)
    (hd : capD n ≤ q*t) (hn : n ≤ (q*t)^2) (hsmall : cost q * noise G ≤ t^4) :
    6*n^5*((1+12*q^2)*defect G) ≤ t^14 ∧
    8000*(2^20*(capD n)^18*defect G + 2^20*(capD n)^16*evilBudget n (capD n) 9 q (defect G)) < t^22 := by
  have b : defect G ≤ noise G := by dsimp [noise]; omega
  have d : n*capD n ≤ noise G := by dsimp [noise]; omega
  have nz : 0 < noise G := by dsimp [noise]; omega
  have h₁ : C₁ q*noise G ≤ t^4 := (Nat.mul_le_mul_right _ (by unfold cost; omega : C₁ q ≤ cost q)).trans hsmall
  have h₂ : C₂ q*noise G < t^4 := (Nat.mul_lt_mul_of_pos_right (by unfold cost; omega : C₂ q < cost q) nz).trans_le hsmall
  have he : evilBudget n (capD n) 9 q (defect G) ≤ (14+91*q)*(q*t)^2*noise G := calc
    _ ≤ ((11+q*(1+10*9))*noise G + noise G)*(q*t)^2 + 2*(q*t)^2*noise G := by unfold evilBudget; gcongr
    _ = _ := by ring
  constructor
  · calc _ ≤ 6*((q*t)^2)^5*((1+12*q^2)*noise G) := by gcongr
         _ = t^10*(C₁ q * noise G) := by unfold C₁; ring
         _ ≤ t^10*t^4 := Nat.mul_le_mul_left _ h₁
         _ = _ := by ring
  · calc _ ≤ 8000*(2^20*(q*t)^18*noise G + 2^20*(q*t)^16*((14+91*q)*(q*t)^2*noise G)) := by gcongr
         _ = t^18*(C₂ q * noise G) := by unfold C₂; ring
         _ < t^18*t^4 := Nat.mul_lt_mul_of_pos_left h₂ (pow_pos ht _)
         _ = _ := by ring

private lemma stats_eventually {n : ℕ → ℕ} (G : ∀ k, SimpleGraph (Fin (n k)))
    (hn : Tendsto n atTop atTop) (hr : Rare (n := n) (fun k => noise (G k)) 2) (C : ℕ) :
    ∀ᶠ k in atTop, C * noise (G k) ≤ (n k)^2 := by
  have h := hr.const_mul (C : ℝ)
  rw [mul_zero] at h
  filter_upwards [hn.eventually_gt_atTop 0,h.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with k hp he
  have hp' : 0 < (n k : ℝ) := by exact_mod_cast hp
  change C*((noise (G k) : ℝ)/(n k : ℝ)^2) < 1 at he
  rw [←mul_div_assoc,div_lt_iff₀ (sq_pos_of_pos hp'),one_mul] at he; exact_mod_cast he.le

/-- Under the stated hypotheses the margin for each subsequent `y` extension
can be prescribed arbitrarily. A degree bound `≤(√2+o(1))√n` more than suffices:
we only use the eventual bound `≤2√n`. Both density and loose mass are ordered
normalizations, exactly as in `Seq713`. -/
theorem placement_when_large {n : ℕ → ℕ} (G : ∀ k, SimpleGraph (Fin (n k)))
    (hn : Tendsto n atTop atTop)
    (hden : Tendsto (fun k => density (G k)) atTop (nhds (Real.sqrt 2)))
    (hex : Rare (n := n) (fun k => exc (G k) 2) 2)
    (hd : ∀ᶠ k in atTop, ∀ v, ((nbr (G k) v).card : ℝ) ≤ 2*Real.sqrt (n k))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (room : ℕ) :
    ∀ᶠ k in atTop, η*(n k : ℝ)^2 ≤ (loose (G k) δ : ℝ) → Nonempty (Placement (G k) δ room) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max 2 (max (2/δ) (8/η)))
  have h₁ : 2 < (K : ℝ) := (le_max_left ..).trans_lt hK
  have hKd := (div_lt_iff₀ hδ).mp (((le_max_left ..).trans (le_max_right ..)).trans_lt hK)
  have hKe := (div_lt_iff₀ hη).mp (((le_max_right ..).trans (le_max_right ..)).trans_lt hK)
  have hK' : 2 < K := by exact_mod_cast h₁
  let q := 6*K
  have hq : 0 < q := by dsimp [q]; positivity
  filter_upwards [cap_eventually G hn hd, hn.eventually_ge_atTop ((K*(room+2))^2),
    stats_eventually G hn (noise_rare G hn hden hex hd) (q^4*cost q)] with k hcap hlarge hsmall hlo
  let N := n k; let s := N.sqrt; let t := s/K
  have hs : K*(room+2) ≤ s := Nat.le_sqrt.mpr (by simpa [sq] using hlarge)
  have hroom : room+2 ≤ t := (Nat.le_div_iff_mul_le (by omega : 0<K)).mpr (by simpa [Nat.mul_comm] using hs)
  have ht : 0 < t := by omega
  have hkt : K*t ≤ s := Nat.mul_div_le ..
  have hts : t ≤ s := Nat.div_le_self ..
  have hspos : 0 < s := ht.trans_le hts
  have hsq : s^2 ≤ N := Nat.sqrt_le' _
  have hnD : N ≤ (capD N)^2 := by
    have h := Nat.lt_succ_sqrt' N; change N < (s+1)^2 at h
    change N ≤ (3*s)^2; exact h.le.trans (Nat.pow_le_pow_left (by omega) 2)
  have hD : capD N ≤ q*t := by
    have h := Nat.lt_mul_div_succ s (by omega : 0 < K)
    change s < K*(t+1) at h
    have h' := Nat.mul_le_mul_left K (by omega : t+1 ≤ 2*t)
    change 3*s ≤ 6*K*t; nlinarith only [h.le.trans h']
  have hn' := hnD.trans (Nat.pow_le_pow_left hD 2)
  have hsmall' : cost q * noise (G k) ≤ t^4 := by
    apply Nat.le_of_mul_le_mul_left (c := q^4) _ (pow_pos hq 4)
    calc _ = (q^4*cost q)*noise (G k) := by ac_rfl
         _ ≤ N^2 := hsmall
         _ ≤ ((q*t)^2)^2 := Nat.pow_le_pow_left hn' 2
         _ = _ := by ring
  have ⟨err,badLim⟩ := budgets (G k) q t ht hD hn' hsmall'
  have hgap : ((2*t : ℕ) : ℝ) ≤ δ*Real.sqrt N := by
    have hkr : (K : ℝ)*t ≤ (s : ℝ) := by exact_mod_cast hkt
    push_cast; nlinarith only [mul_le_mul_of_nonneg_right hKd.le (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left (hkr.trans Real.nat_sqrt_le_real_sqrt) hδ.le]
  have hmass : (2*t^2+2*capD N*t)*N ≤ loose (G k) δ := by
    have hL : 8*N^2 ≤ K*(loose (G k) δ) := by
      have a := mul_le_mul_of_nonneg_right hKe.le (sq_nonneg (N : ℝ))
      have b := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg K)
      change (K : ℝ)*(η*(N : ℝ)^2) ≤ _ at b
      exact_mod_cast (show (8 : ℝ)*(N : ℝ)^2 ≤ K*(loose (G k) δ : ℝ) by nlinarith only [a,b])
    have a : K*t*t ≤ N := (Nat.mul_le_mul hkt hts).trans (by simpa [sq] using hsq)
    have b : K*t*s ≤ N := (Nat.mul_le_mul_right s hkt).trans (by simpa [sq] using hsq)
    apply Nat.le_of_mul_le_mul_left (c := K) _ (by omega)
    apply le_trans _ hL; change K*((2*t^2+2*(3*s)*t)*N) ≤ 8*N^2
    nlinarith only [Nat.mul_le_mul_right N a,Nat.mul_le_mul_right N b]
  obtain ⟨P⟩ := placement_finite (G k) δ ht (by simpa [nv] using (Nat.pow_le_pow_left hts 2).trans hsq)
    (by simpa [nv] using hnD) hD (L := 9) (by simp [nv,capD,mul_pow]; nlinarith only [hsq]) hcap
    (by simpa [nv] using hgap) (by simpa [nv] using hmass) (by simpa [nv] using err) (by simpa [nv] using badLim)
  exact ⟨{ P with roomY := fun i => (by omega : room ≤ t).trans_lt (P.roomY i) }⟩

/-- Eventual simultaneous placement from a positive lower bound for loose-pair mass. -/
theorem placement_eventually {n : ℕ → ℕ} (G : ∀ k, SimpleGraph (Fin (n k)))
    (hn : Tendsto n atTop atTop)
    (hden : Tendsto (fun k => density (G k)) atTop (nhds (Real.sqrt 2)))
    (hex : Rare (n := n) (fun k => exc (G k) 2) 2)
    (hd : ∀ᶠ k in atTop, ∀ v, ((nbr (G k) v).card : ℝ) ≤ 2*Real.sqrt (n k))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hloose : ∀ᶠ k in atTop, η*(n k : ℝ)^2 ≤ (loose (G k) δ : ℝ)) (room : ℕ) :
    ∀ᶠ k in atTop, Nonempty (Placement (G k) δ room) :=
  hloose.mp (placement_when_large G hn hden hex hd hδ hη room)

end Erdos713.AliasLow
