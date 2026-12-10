import Submission.RadiusRegular
import Submission.RadiusChart

/-! # Finite energy bound for regular off-circle sites

Multiplying the energy by the block size `b` lets us use
`b * (A.card / b + 1) ≤ n + b` on the leading trace term. The remaining
trace term costs only `O(b^261 * n^3)` after the energy estimate.
-/

namespace Erdos104.RadiusRegular

open Finset RadiusPair
open private exists_sites card_triples_eq col_le_two from Submission.RadiusRegular

/-- A common coefficient for the two terms of the regular-site energy bound. -/
def energyK : ℕ := 301990948

set_option exponentiation.threshold 261 in
private lemma energy_of_trace_bound {n a s b M I : ℕ}
    (hn : 1 ≤ n) (ha : a ≤ n) (hs : s ≤ n)
    (he : M^2 ≤ a * (s*a*2^2 + 2*I))
    (ht : I ≤ 4*s*(a*4) + 128*(s^2*((a/b+1)*9216)*128 +
      (a/b+1)^2*((b^2)^129*b^2))) :
    b * M^2 ≤ energyK * n^4 + energyK * b^261 * n^3 := by
  let q := a / b + 1
  let H := (b^2)^129*b^2
  let C : ℕ := 2*128*9216*128
  have hq : q ≤ 2*n := by
    dsimp only [q]
    have := Nat.div_le_self a b
    omega
  have hbq : b*q ≤ n+b := by
    apply le_trans _ (Nat.add_le_add_right ha b)
    simpa [q, Nat.mul_add] using Nat.add_le_add_right (Nat.mul_div_le a b) b
  have hbH : b*H = b^261 := by
    dsimp only [H]
    rw [← pow_mul, ← pow_add, ← pow_succ']
  have hbpow : b ≤ b^261 := Nat.le_self_pow (by decide) b
  have ht' : I ≤ 4*n*(n*4) + 128*(n^2*(q*9216)*128 + q^2*H) :=
    ht.trans (by change 4*s*(a*4) + 128*(s^2*(q*9216)*128 + q^2*H) ≤ _; gcongr)
  calc
    b * M^2 ≤ b * (a * (s*a*2^2 + 2*I)) := Nat.mul_le_mul_left _ he
    _ ≤ b * (n * (n*n*2^2 +
        2*(4*n*(n*4) + 128*(n^2*(q*9216)*128 + q^2*H)))) := by gcongr
    _ = 36*b*n^3 + C*n^3*(b*q) + 256*n*q^2*(b*H) := by dsimp only [C]; ring
    _ ≤ 36*b*n^3 + C*n^3*(n+b) + 256*n*(2*n)^2*(b*H) := by gcongr
    _ = C*n^4 + (C+36)*b*n^3 + 1024*b^261*n^3 := by rw [hbH]; ring
    _ ≤ C*n^4 + (C+36)*b^261*n^3 + 1024*b^261*n^3 := by gcongr
    _ = C*n^4 + energyK*b^261*n^3 := by dsimp only [C, energyK]; ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _

set_option exponentiation.threshold 261 in
/-- Single-configuration energy bound for nonzero regular third sites off the
source circle. The bound holds for every positive block size `b`. -/
theorem energy_bound (A B : Finset ℂ) {r : ℝ} {n : ℕ}
    (hr : 0 < r) (hn : 1 ≤ n) (hA : A.card ≤ n) (hB : B.card ≤ n)
    (hnorm : ∀ x ∈ A, ‖x‖ = r)
    (hP : ∀ p ∈ B, p ≠ 0 ∧ ‖p‖ ≠ r ∧ p * star p + (r : ℂ)^2 ≠ 2)
    (b : ℕ) (hb : 0 < b) :
    b * (RadiusGeometry.triples ((r : ℂ)^2) A B).card ^ 2 ≤
      energyK * n^4 + energyK * b^261 * n^3 := by
  classical
  obtain ⟨S, him, hinj, hdata⟩ := exists_sites hr B
    (fun p hp ↦ ⟨(hP p hp).1, (hP p hp).2.1⟩)
  have hS : S.card ≤ n := by
    rw [← card_image_of_injOn hinj, him]
    exact hB
  have hnz x (hx : x ∈ A) : x ≠ 0 := norm_pos_iff.mp (hr.trans_eq (hnorm x hx).symm)
  have hD s (hs : s ∈ S) t (ht : t ∈ S) : s.R = t.R :=
    (hdata s hs).1.trans (hdata t ht).1.symm
  have hreg s (hs : s ∈ S) : s.p * s.P + s.R ≠ 2 := by
    have hp : s.p ∈ B := him ▸ mem_image_of_mem Site.p hs
    rw [(hdata s hs).2, (hdata s hs).1]
    exact (hP _ hp).2.2
  rw [card_triples_eq A B S him hinj hdata]
  have he := RelEnergy.sq_triples_le A S (Site.row A) (Site.trace A) 2 2
    (fun s _ x hx ↦ s.row_le_two A (hnz x hx)) (fun s _ ↦ col_le_two A s hnz)
    (fun _ _ x hx _ hw ↦ mem_biUnion.mpr ⟨x, hx, hw⟩)
  apply energy_of_trace_bound hn hA hS he
  simpa only [RelEnergy.traceTotal, ← pow_mul, ← pow_add] using
    Site.trace_total (chart_of_norm r hr A hnorm) hnz S b hb hD hreg hinj

end Erdos104.RadiusRegular
