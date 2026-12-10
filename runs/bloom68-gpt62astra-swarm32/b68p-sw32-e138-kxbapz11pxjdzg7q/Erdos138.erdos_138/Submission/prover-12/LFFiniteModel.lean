import Submission.LFMerge
import Submission.LFPrimaryColor
import Submission.LFProbeCatalog

/-! # Finite-model coloring theorem

Given one key-word catalog and two readout profile catalogs, their explicit
uniform budgets and the per-pattern exceptional-fiber certificates imply an
actual splitting coloring of the underlying site space (not of the catalog).
-/

namespace Erdos138.LF
open Finset

/-- The parameter-free finite inference used at each radix stage.  `Y` is the
modular readout, `V` the integer readout.  Only the former may have exceptional
addresses, confined to `D j` on the pattern `j`. -/
theorem finite_model_split {ι X Z : Type*} [Fintype Z] [DecidableEq Z] {k : ℕ}
    (T : Finset ι) (pt : ι → Fin k → X) (ℓ : X → Z) (Y V : X → ℕ) (D : ι → Finset Z)
    (W : Finset (Fin k → Z)) (P₁ P₂ : Z → (I : Finset (Fin k)) → Finset (I → ℕ))
    (B₁ B₂ s J : ℕ) (σ δF δG : ℝ) (hk : 0 < k) (hs : 0 < s) (hJ : 0 < J)
    (hσ : 0 < σ) (hσ' : σ ≤ 1/80) (hF : 0 < δF) (hF' : δF ≤ 1/2) (hG : 0 < δG) (hG' : δG ≤ 1/2)
    (hw : ∀ j ∈ T, (fun t => ℓ (pt j t)) ∈ W)
    (hcard : ∀ j ∈ T, (D j).card ≤ J)
    (hstat : ∀ j ∈ T, ∀ z ∈ D j, ∃ y : ℕ, ∀ t : Fin k, ℓ (pt j t) = z → Y (pt j t) = y)
    (hreg₁ : ∀ j ∈ T, FiberCap (univ.filter (fun t => ℓ (pt j t) ∉ D j))
      (fun t => (ℓ (pt j t), Y (pt j t))) 2)
    (hreg₂ : ∀ j ∈ T, FiberCap univ (fun t => (ℓ (pt j t), V (pt j t))) 2)
    (hmem₁ : ∀ j ∈ T, ∀ z : Z, let I := probeFiber (fun t => ℓ (pt j t)) z
      (fun t : I => Y (pt j t.val)) ∈ P₁ z I)
    (hmem₂ : ∀ j ∈ T, ∀ z : Z, let I := probeFiber (fun t => ℓ (pt j t)) z
      (fun t : I => V (pt j t.val)) ∈ P₂ z I)
    (hn₁ : ∀ z I, (P₁ z I).card ≤ B₁) (hn₂ : ∀ z I, (P₂ z I).card ≤ B₂)
    (hb₀ : 2 * ((W.card * k : ℕ) : ℝ) * Real.exp (-(s:ℝ)/8) < 1)
    (hb₁ : (T.card:ℝ) * Real.exp ((k:ℝ) - (σ*k/16) * Real.log (1/δF)) +
      2 * ((W.card * Fintype.card Z * B₁ : ℕ) : ℝ) * Real.exp (-(δF * ((k:ℝ)/(20*s)) / 4)) < 1)
    (hb₂ : (T.card:ℝ) * Real.exp ((k:ℝ) - ((δF/8)*σ*k/16) * Real.log (1/δG)) +
      2 * ((W.card * Fintype.card Z * B₂ : ℕ) : ℝ) * Real.exp (-(δG * (σ*k/(16*J)) / 4)) < 1) :
    ∃ c : X → Bool, ∀ j ∈ T, ∀ b : Bool, ∃ t : Fin k, c (pt j t) = b := by
  classical
  let w (j : ι) (t : Fin k) := ℓ (pt j t)
  let u₁ (j : ι) (t : Fin k) := Y (pt j t)
  let u₂ (j : ι) (t : Fin k) := V (pt j t)
  let S (j : ι) := univ.filter (fun t => w j t ∉ D j)
  obtain ⟨p,hp⟩ := primaryColor_exists W s hb₀
  obtain ⟨F,hFcap,hFlo⟩ := exists_probe_mask T W P₁ w u₁ S
    (B:=B₁) hw hmem₁ hn₁ hreg₁ hF hF' hb₁
  obtain ⟨G,hGcap,hGlo⟩ := exists_probe_mask T W P₂ w u₂ (fun _ => univ)
    (B:=B₂) hw hmem₂ hn₂ hreg₂ hG hG' hb₂
  refine finite_merge_masks T pt ℓ Y V D s J σ δF δG hk hs hJ hσ (by linarith) hF hF' hG
    hcard hstat p F G ?_ hFcap ?_ hGcap ?_
  · intro j hj
    rcases hp _ (hw j hj) with h | h
    · exact Or.inl (fun b => (mul_le_mul_of_nonneg_right hσ' (Nat.cast_nonneg k)).trans (h b))
    · exact Or.inr h
  · intro j hj z hz
    have he : probeFiber (w j) z ⊆ S j := by
      intro t ht
      exact mem_filter.mpr ⟨mem_univ _, fun hd => hz (by rwa [(mem_filter.mp ht).2] at hd)⟩
    exact hFlo j hj z ((hreg₁ j hj).mono he)
  · intro j hj z _
    exact hGlo j hj z ((hreg₂ j hj).mono <| subset_univ _)

end Erdos138.LF
