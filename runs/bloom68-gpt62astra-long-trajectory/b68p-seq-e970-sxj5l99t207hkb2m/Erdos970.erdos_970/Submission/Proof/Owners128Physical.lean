import Submission.Proof.Owners128Core
import Submission.Proof.Group127Rich

/-! # The actual offset sites for the eight-box test

Translate the signed physical site `j` to the offset `j-a`. This is a single
injective translation, not a CRT choice at each prime. All column primes are
installed once their numerical cap is at most the prefix `x`. -/
namespace Erdos970.Research.Owners128
open Finset Real Brun.Edge.Buffer.Joint.PrivateIndices27 Surplus127
noncomputable section

/-- The original secondary count supplies the complete `Rich.sites` field. -/
theorem official_sites {x n p : ℕ} {a : ℤ} {K : ℝ} (full : Full x n a) (row : SharpRow x n a K p)
    (F : Family) (installed : F.cap ≤ x) (below : F.cap < p) :
    let N := x^2; let t := (N:ℝ)/p
    ∃ E : Finset ℤ, (∀ u ∈ E, 0 ≤ u ∧ u < N) ∧ (∀ u ∈ E, (u:ZMod p) = -(a:ZMod p)) ∧
      (∀ u ∈ E, ∀ j ∈ F.J, ∀ q ∈ j.primeFactors, (u:ZMod q) ≠ -(a:ZMod q)) ∧
      2*t/log t - K*log (log N)*t/(log t)^2 ≤ E.card := by
  let S := sites x n a p
  refine ⟨S.image (fun j => j-a),?_,?_,?_,?_⟩
  · intro i hi; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨lo,up⟩ := mem_Ico.mp (mem_filter.mp (mem_sites.mp hj).2.1).1
    constructor <;> omega
  · intro i hi; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    apply (official_iff ..).mpr; rw [add_sub_cancel]; exact (mem_sites.mp hj).2.2.1
  · intro i hi j hj q hq h; obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    have le := (Nat.le_of_mem_primeFactors hq).trans (F.le_cap hj)
    have inst := full.installed (Nat.mem_primesLE.mpr ⟨le.trans installed,Nat.prime_of_mem_primeFactors hq⟩)
    have dvd := (official_iff ..).mp h; rw [add_sub_cancel] at dvd
    exact site_not_dvd hs inst (le.trans_lt below).ne (Int.natCast_dvd.mpr dvd)
  · rw [card_image_of_injective _ (sub_left_injective (b:=a))]; exact row.2

end
end Erdos970.Research.Owners128
