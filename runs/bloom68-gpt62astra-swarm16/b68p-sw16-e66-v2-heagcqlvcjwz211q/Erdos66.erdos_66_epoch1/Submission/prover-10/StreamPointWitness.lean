import Submission.StreamEdges
import Submission.Certificate

/-! # Turning the concrete stage estimates into a certificate witness

Only profiles realized by a target in the finite target slice are present. In
particular there is no lower-mean hypothesis to check for a hypothetical code
which never arises. All probability and geometry estimates can be made on the
actual graphs rather than on their code-indexed versions.
-/

namespace Erdos66.Stream.PointWitness
open Finset Real AdditiveCombinatorics ProductBernoulli StageRisk
noncomputable section
universe v

variable {ι : Type v} [DecidableEq ι]
variable (C : Configuration) (j : ℕ → ℕ) (hj : C.ValidIndex j)
variable (R : ℕ × ℕ → Prop) (hR : ∀ a b, R (a,b) → R (b,a))
variable (U : Finset Key) (p : Key → ℝ) (N : Finset ℕ)
variable (τ B m ρ W : ℝ)
variable (code : ℕ → ι) (E : ι → Finset (Finset Key)) (ex : ι → Finset Key → ℝ)
variable (hE : ∀ n ∈ N, E (code n) = C.graphKeys j R n)
variable (he : ∀ n ∈ N, ex (code n) = C.extra j R n)
variable (hcard : ((N.image code).card : ℝ) ≤ B)
variable (hground : ∀ n ∈ N, ∀ e ∈ C.graphKeys j R n, e ⊆ U)
variable (hdeg : ∀ n ∈ N, ∀ k ∈ U, neighborMass (C.graphKeys j R n) p k ≤ 1/2)
variable (hW : ∀ n ∈ N, ∀ e ∈ C.graphKeys j R n, (C.keyMult j R n e : ℝ) ≤ W)
variable (hrar : ∀ n ∈ N, exp W * (∑ e ∈ C.graphKeys j R n, C.extra j R n e * coeff p e) ≤
  τ * mass (C.graphKeys j R n) p / 2)
variable (hm : ∀ n ∈ N, m ≤ mass (C.graphKeys j R n) p)
variable (hl : ∀ n ∈ N, 0 < log n)
variable (hc : ∀ n ∈ N, (1-τ)*log n ≤ 2*mass (C.graphKeys j R n) p ∧
  2*mass (C.graphKeys j R n) p ≤ (1+τ)*log n)
variable (res : Set (Finset Key)) (hrisk : prob U p res ≤ ρ)
variable (hi : ∀ x ⊆ U, x ∉ res → ∀ n ∈ N, ∃ F ⊆ C.graphKeys j R n,
  (∀ e ∈ F, e ⊆ x) ∧ (F : Set (Finset Key)).PairwiseDisjoint id ∧
  (sumRep (C.toSet x) n : ℝ) ≤ 2*(∑ e ∈ F, (1 + C.extra j R n e)) + τ * log n)

include C j hj R hR U p N τ B m ρ W code E ex hE he hcard hground hdeg hW hrar hm hl hc res hrisk hi in
/-- All event and moment bounds may use actual ordered-row graphs. `W` here is
only the near two-key multiplicity cap used in the rare-event bound, not the
potentially much larger far-row cap in the trimming ledger. -/
theorem of_profiles : Nonempty (Certificate.Witness.{0,v} U p C.toSet N τ B m ρ) := by
  refine ⟨{ Index := ι, net := N.image code, code := code, mem_net := fun n hn ↦ mem_image_of_mem _ hn,
            card_le := hcard, edges := E, excess := ex, log_pos := hl, bounded := ?_, mean_ge := ?_,
            mean_close := ?_, residual := res, risk_le := hrisk, selected_lo := ?_, selected_hi := ?_ }⟩
  · intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    rw [hE n hn,he n hn]
    exact ⟨hground n hn,fun e he ↦ C.edge_size j R n he,hdeg n hn,W,
      fun e he ↦ ⟨(C.extra_bounds j R n).1,(C.extra_bounds j R n).2.trans (hW n hn e he)⟩, hrar n hn⟩
  · intro k hk; obtain ⟨n,hn,rfl⟩ := mem_image.mp hk; rw [hE n hn]; exact hm n hn
  · intro n hn; rw [hE n hn]; exact hc n hn
  · intro x hx _ n hn; rw [hE n hn]; exact C.two_hits_le j R n hj hR x
  · intro x hx hres n hn; rw [hE n hn,he n hn]; exact hi x hx hres n hn

/-- The calibration, rare mass and residual matching may have different
vanishing tolerances. To use a single witness tolerance, dominate them by `τ`.
No sign hypothesis on the budgets themselves is required. -/
theorem of_profiles_le {δ t : ℝ} (hδ : δ ≤ τ) (ht : t ≤ τ) (hp : Legal p)
    (hrar' : ∀ n ∈ N, exp W * (∑ e ∈ C.graphKeys j R n, C.extra j R n e * coeff p e) ≤
        δ * mass (C.graphKeys j R n) p / 2)
    (hc' : ∀ n ∈ N, (1-δ)*log n ≤ 2*mass (C.graphKeys j R n) p ∧ 2*mass (C.graphKeys j R n) p ≤ (1+δ)*log n)
    (hi' : ∀ x ⊆ U, x ∉ res → ∀ n ∈ N, ∃ F ⊆ C.graphKeys j R n,
      (∀ e ∈ F, e ⊆ x) ∧ (F : Set (Finset Key)).PairwiseDisjoint id ∧
      (sumRep (C.toSet x) n : ℝ) ≤ 2*(∑ e ∈ F, (1 + C.extra j R n e)) + t * log n)
    (hR' : ∀ a b, R (a,b) → R (b,a)) (hj' : C.ValidIndex j)
    (hcard' : ((N.image code).card:ℝ) ≤ B) (hE' : ∀ n ∈ N,E (code n) = C.graphKeys j R n)
    (he' : ∀ n ∈ N,ex (code n)=C.extra j R n) (hground' : ∀ n ∈ N,∀e∈C.graphKeys j R n,e⊆U)
    (hdeg' : ∀ n ∈ N,∀ k ∈ U, neighborMass (C.graphKeys j R n) p k ≤ 1/2)
    (hW' : ∀ n ∈ N,∀ e ∈ C.graphKeys j R n,(C.keyMult j R n e:ℝ) ≤ W)
    (hm' : ∀ n ∈ N, m ≤ mass (C.graphKeys j R n) p) (hl' : ∀ n ∈ N,0 < log n)
    (hrisk' : prob U p res ≤ ρ) :
    Nonempty (Certificate.Witness.{0,v} U p C.toSet N τ B m ρ) := by
  refine of_profiles C j hj' R hR' U p N τ B m ρ W code E ex hE' he' hcard' hground' hdeg' hW' ?_ hm' hl' ?_ res hrisk' ?_
  · intro n hn
    apply (hrar' n hn).trans
    have hmass : 0 ≤ mass (C.graphKeys j R n) p := sum_nonneg (fun e _ ↦ coeff_nonneg (fun k ↦ (hp k).1) _)
    gcongr
  · intro n hn
    obtain ⟨h1,h2⟩ := hc' n hn
    have h3 := mul_le_mul_of_nonneg_right hδ (hl' n hn).le
    constructor <;> nlinarith
  · intro x hx hnot n hn
    obtain ⟨F,hF,ha,hd,hc⟩ := hi' x hx hnot n hn
    exact ⟨F,hF,ha,hd,hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (hl' n hn).le))⟩

end
end Erdos66.Stream.PointWitness
