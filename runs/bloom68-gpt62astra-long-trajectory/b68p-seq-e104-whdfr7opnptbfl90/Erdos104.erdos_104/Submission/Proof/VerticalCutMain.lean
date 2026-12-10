import Submission.Proof.VerticalCutProfile
import Submission.Proof.VerticalCutThin

/-! Site-injective bounded-degree complex graph/graph/vertical charts.
Conditional ONLY on the contained-trace sweep; the physical finite-catalog
input is imported as a theorem from the numerical seven-packet bound. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MesoPack
open scoped Classical

private theorem padding {a n : ℕ} (ap : 0<a) (h : a≤n) : ∃ s : ℕ, 0<s ∧ n≤a*s^2 ∧ a*s^2≤4*n := by
  let u := (n/a).sqrt
  have up : 0<u := Nat.sqrt_pos.mpr (Nat.div_pos h ap)
  have le : u^2 ≤ n/a := by simpa [sq,u] using Nat.sqrt_le (n/a)
  have lt : n/a<(u+1)^2 := Nat.lt_succ_sqrt' _
  refine ⟨u+1,Nat.succ_pos _,(Nat.lt_mul_div_succ n ap).le.trans (Nat.mul_le_mul_left a lt),?_⟩
  have h := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (show u+1≤2*u by omega) 2)
  nlinarith only [h,Nat.mul_le_mul_left a le,Nat.mul_div_le n a]

/-- Uniform on regular rosters. The fine cap is fixed first, the physical
catalog scale SECOND, and only then the lower bound on the parent size. -/
theorem regular_little {D : ℕ} (supply : SweepBudget D) {ε : ℝ} (he : 0<ε) : ∃ N : ℕ, ∀ n≥N,
    ∀ {T : Table} (C : Chart T D), C.regular → T.pins.card≤n → (T.sites.card:ℝ) ≤ ε*(n:ℝ)^2 := by
  let η := ε/100; have ep : 0<η := div_pos he (by norm_num)
  obtain ⟨A,K,τ,draw⟩ := supply η ep
  let P := price D K
  obtain ⟨l,big⟩ := exists_nat_gt ((P:ℝ)/η+1)
  have lp : (0:ℝ)<l := (by positivity : 0<(P:ℝ)/η+1).trans big
  have div {k : ℕ} (h : l≤k) : (P:ℝ)/k≤η := by
    have kp := lp.trans_le (Nat.cast_le.mpr h); apply (div_le_iff₀ kp).mpr
    have b := (div_le_iff₀ ep).mp (show (P:ℝ)/η ≤ k by linarith only [big,(Nat.cast_le (α := ℝ)).mpr h]); linarith
  let B := max (l^4) A
  let t := max (max l τ) (Audit104.FiberPacket.cutoff (Audit104.FiberPacket.childDensity (1/(l:ℝ)^2/8) (B*l+1)))
  have tl : l≤t := (le_max_left ..).trans (le_max_left ..); have tp : 0<t := (Nat.cast_pos.mp lp).trans_le tl
  have large : ready B l t := le_max_right ..
  let c := fee B l t * P
  have pos : 0≤c := by dsimp [c,fee]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (c/η)
  refine ⟨max N (t*l^2),?_⟩; intro n hn T C reg sz
  obtain ⟨s,sp,low,hi⟩ := padding (Nat.mul_pos tp (Nat.pow_pos (Nat.cast_pos.mp lp))) ((le_max_right ..).trans hn)
  let M := t*(l*s)^2
  have lower : n≤M := low.trans_eq (by dsimp [M]; ring)
  have upper : M≤4*n := (show M=t*l^2*s^2 by dsimp [M]; ring) ▸ hi
  have use := padded C reg tp (Nat.cast_pos.mp lp) sp (Nat.cast_pos.mp lp) (sz.trans lower) (le_max_left ..) (le_max_right ..) large
    (draw t ((le_max_right ..).trans (le_max_left ..)) tp (l*s) (Nat.mul_pos (Nat.cast_pos.mp lp) sp) C reg (sz.trans lower))
  have use' : (T.sites.card:ℝ)≤(η+(P:ℝ)/l+P/t+P/l)*(M:ℝ)^2+c*M := by simpa only [M,P,c,Nat.cast_mul,Nat.cast_pow] using use
  have co : η+(P:ℝ)/l+P/t+P/l≤4*η := by linarith only [div le_rfl,div tl]
  have cn := (div_le_iff₀ ep).mp (hN.le.trans (Nat.cast_le.mpr ((le_max_left ..).trans hn)))
  have bound : (M:ℝ)≤4*n := by exact_mod_cast upper
  have lim := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg M) bound 2) co (by positivity) (by positivity)
  dsimp only [η] at *; nlinarith only [use',lim,mul_le_mul_of_nonneg_left bound pos,mul_le_mul_of_nonneg_right cn (Nat.cast_nonneg n)]

/-- Main theorem. Assignments may repeat in any slot, have poles away
from marks, and need have no relation to the physical pin coordinates. -/
theorem chart_little {D : ℕ} (sweep : SweepBudget D) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N,
    ∀ {T : Table} (_ : Chart T D), T.pins.card≤n → (T.sites.card:ℝ)≤ε*(n:ℝ)^2 := by
  obtain ⟨δ,hd,N,extract⟩ := regularize ε he
  obtain ⟨M,cap⟩ := regular_little sweep hd
  refine ⟨max N M,?_⟩; intro n hn T C sz; by_contra! heavy
  obtain ⟨S,hS,mass,regular⟩ := extract n ((le_max_left ..).trans hn) C sz heavy
  exact mass.not_ge (cap n ((le_max_right ..).trans hn) (C.restrict hS) regular ((card_le_card (T.used_subset hS)).trans sz))

/-- A retained sublist is first restricted with its nominations intact. -/
theorem retained_little {D : ℕ} (sweep : SweepBudget D) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N,
    ∀ T : Table, T.pins.card≤n → ∀ (S : Finset ℂ) (hs : S⊆T.sites), Chart (T.restrict S hs) D → (S.card:ℝ)≤ε*(n:ℝ)^2 := by
  obtain ⟨N,use⟩ := chart_little sweep ε he; exact ⟨N,fun n hn T sz S hs C ↦ use n hn C ((card_le_card (T.used_subset hs)).trans sz)⟩

end
end Research104.VerticalCut
