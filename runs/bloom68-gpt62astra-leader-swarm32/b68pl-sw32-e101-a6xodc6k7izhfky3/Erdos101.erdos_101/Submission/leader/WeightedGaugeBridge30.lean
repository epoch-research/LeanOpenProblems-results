import Submission.FrequencyPrime23
import Submission.LocalGauge26

/-! WeightedGaugeBridge30 -/
namespace Erdos101.WeightedGaugeBridge30

open Filter Matrix Finset LocalGauge26 FrequencyPrime23

variable {K Γ I V : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) [Fintype I] [Nonempty I] [DecidableEq I]

abbrev Normal := {u : I → IsLocalRing.ResidueField v.integer // u ≠ 0}

def mask (P : V → I → K) (U : Set V) (u : Normal (I := I) v) : Set V :=
  {p | p ∈ U ∧ (u.val ⬝ᵥ reduced v (P p)) = 0}

theorem homothetic_of_gaps (P : V → I → K) (U : Set V) (hP : ∀ p ∈ U, P p ≠ 0)
    (A B : Matrix I I K) (hBA : B * A = 1)
    (area : ℕ → ℝ) (ha : ∀ᶠ n : ℕ in atTop, 0 < area n) (mass : ℕ → Set V → ℝ)
    (hcover : ∀ H J : Set V, U ⊆ H ∪ J → ∀ᶠ n : ℕ in atTop, mass n U ≤ mass n H + mass n J)
    (hM : Gap area (fun n => mass n U) (fun n u => mass n (mask v P U u)))
    (hN : Gap area (fun n => mass n U) (fun n u => mass n (mask v (fun p => A *ᵥ P p) U u))) :
    ∃ s : K, s ≠ 0 ∧ ∀ x : I → K, ht v (A *ᵥ x) = v s * ht v x := by
  rcases two_frame v A B hBA with good | ⟨u,w,hu,hw,h⟩
  · exact good
  · let û : Normal (I := I) v := ⟨reduced v u, reduced_ne v hu⟩
    let ŵ : Normal (I := I) v := ⟨reduced v w, reduced_ne v hw⟩
    have hsub : U ⊆ mask v P U û ∪ mask v (fun p => A *ᵥ P p) U ŵ := by
      intro p hp
      have hn := hP p hp
      rcases h _ hn with hx | hx
      · exact Or.inl ⟨hp,(redHyper_iff v hu hn).1 hx⟩
      · have hAx : A *ᵥ P p ≠ 0 := by
          intro h0
          apply hn
          simpa [mulVec_mulVec,hBA] using congrArg B.mulVec h0
        exact Or.inr ⟨hp,(redHyper_iff v hw hAx).1 hx⟩
    obtain ⟨c,hc,hI⟩ := hM
    obtain ⟨d,hd,hJ⟩ := hN
    obtain ⟨n,han,hMn,hNn,hcn⟩ := (ha.and (hI.and (hJ.and (hcover _ _ hsub)))).exists
    exact False.elim (by linarith only [hMn û,hNn ŵ,hcn,mul_pos hc han,mul_pos hd han])

theorem incs_le_of_cover {E V : Type*} (A : E → Finset V) (Q : Finset E) (U H J : Set V)
    (h : U ⊆ H ∪ J) : incs A Q U ≤ incs A Q H + incs A Q J := by
  classical
  simp only [incs, ← sum_add_distrib, card_filter]
  apply sum_le_sum
  intro e _
  apply sum_le_sum
  intro l _
  by_cases hl : l ∈ U
  · rcases h hl with hl' | hl' <;> simp [hl,hl']
  · simp [hl]

theorem charts_homothetic {E : Type*} (A : E → Finset V) (Q : ℕ → Finset E)
    (P : V → I → K) (U : Set V) (hP : ∀ p ∈ U, P p ≠ 0) (F G : (Matrix I I K)ˣ)
    (area : ℕ → ℝ) (ha : ∀ᶠ n : ℕ in atTop, 0 < area n)
    (hF : Gap area (fun n => incs A (Q n) U)
      (fun n u => incs A (Q n) (mask v (fun p => F.val *ᵥ P p) U u)))
    (hG : Gap area (fun n => incs A (Q n) U)
      (fun n u => incs A (Q n) (mask v (fun p => G.val *ᵥ P p) U u))) :
    ∃ s : K, s ≠ 0 ∧ ∀ x : I → K, ht v (G.val *ᵥ x) = v s * ht v (F.val *ᵥ x) := by
  let T : (Matrix I I K)ˣ := G * F⁻¹
  have hT (x : I → K) : (T : Matrix I I K) *ᵥ (F.val *ᵥ x) = G.val *ᵥ x := by
    simp [T, mulVec_mulVec,mul_assoc]
  have hn (p : V) (hp : p ∈ U) : F.val *ᵥ P p ≠ 0 := by
    intro h0
    apply hP p hp
    simpa [mulVec_mulVec] using congrArg (↑(F⁻¹) : Matrix I I K).mulVec h0
  have hH (H J : Set V) (h : U ⊆ H ∪ J) : ∀ᶠ n : ℕ in atTop,
      (incs A (Q n) U : ℝ) ≤ incs A (Q n) H + incs A (Q n) J := Eventually.of_forall fun n => by
    exact_mod_cast incs_le_of_cover A (Q n) U H J h
  obtain ⟨s,hs,hsx⟩ := homothetic_of_gaps v (fun p => F.val *ᵥ P p) U hn T.val (T⁻¹).val
    (Units.inv_mul T) area ha (fun n H => incs A (Q n) H) hH hF (by simpa only [hT] using hG)
  exact ⟨s,hs,fun x => by simpa only [hT] using hsx (F.val *ᵥ x)⟩

end Erdos101.WeightedGaugeBridge30
