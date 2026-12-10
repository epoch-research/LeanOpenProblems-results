import Submission.Erdos713.BookNumbers
import Submission.Erdos713.FineGoal

/-! # Order of choices for the final path witness -/
namespace Erdos713.BoolNet
open E713 NativeSpec Filter SimpleGraph
open scoped Classical

/-- `θ` (the threshold for dangerous codegrees divided by the degree scale) is selected
only after the multiplicity and the raw matching size have been fixed. -/
def PathSamples (F : Pattern) (k : ℕ) : Prop := ∀ a β : ℝ, 0 < a → 0 < β →
  ∀ᶠ t : ℕ in atTop, ∀ s : ℕ, let q := certLen F k t; let K := 4*s+1
    ∃ η : ℝ, 0 < η ∧ ∀ θ : ℝ, 0 < θ → θ ≤ η → ∃ N : ℕ, ∀ {V W : Type} [Fintype V]
      [Nonempty V] [Fintype W] (ι : V ↪ W) (D : SimpleGraph V) (G : SimpleGraph W),
      (∀ ⦃x y⦄, D.Adj x y → G.Adj (ι x) (ι y)) → N ≤ Fintype.card V → ∀ Δ C : ℝ,
      0 < Δ → 0 < C → β * Real.sqrt ((t:ℝ)*Fintype.card V) ≤ Δ → LinkFree G s →
      2*s+2≤limH θ Δ → (∀ w, 1+s*G.degree w/(limH θ Δ) ≤ limJ s θ) →
      (∀ x, (D.degree x:ℝ) ≤ Δ) → (∀ x, a*Δ ≤ D.degree x) →
      (∀ L ≥ 4, ∀ x y, (Wedge.adjM D Δ ^ L) x y ≤ C/Fintype.card V) →
      (∀ x y, D.Adj x y → HasLink G q (ι x) (ι y)) →
      Nonempty (PathEstimates F k t ι G D q (limH θ Δ) (limJ s θ) (a^(2*k+1)/4) C (coreError k K C Δ)
        (markError k K (limH θ Δ) (limJ s θ) C Δ))

lemma force_of_samples (F : Pattern) (k : ℕ) (samples : PathSamples F k)
    (compile : ∀ {V W : Type} [Fintype V] [Nonempty V] [Fintype W] (ι : V ↪ W) (G : SimpleGraph W) (t : ℕ),
      NativeData F k t ι G → F.graph k t ⊑ G) : ForceRich F k := by
  intro a β M B ν ha hβ _ hB hν
  filter_upwards [samples a β ha hβ,eventually_gt_atTop (0:ℕ)] with t sample ht
  let s₀ := ⌈B*(t:ℝ)⌉₊
  let K := 4*s₀+1
  let p := a^(2*k+1)/4
  let C := (4*B+2)/β^2
  have hp : 0 < p := by dsimp [p]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨η,hη,use⟩ := sample s₀
  obtain ⟨γ,hγ,δ,hδ,θ₀,hθ₀,H⟩ := make_frozen F k t s₀ K a p C ha hp hC
  let θ := min η θ₀
  have hθ : 0 < θ := lt_min hη hθ₀
  obtain ⟨A,hA,hF⟩ := H θ hθ (min_le_right ..)
  obtain ⟨N₀,hN₀⟩ := use θ hθ (min_le_left ..)
  obtain ⟨A₀,hA₀⟩ := exists_nat_ge A
  filter_upwards [ambient_thresholds hβ hν t ht (max N₀ A₀) A] with n th
  intro G s hf hs T D Δ sub hT hL _ deg dG links
  let ι : T ↪ Fin n := Function.Embedding.subtype _
  have inc : ∀ ⦃x y⦄, D.Adj x y → G.Adj (ι x) (ι y) := sub
  have hf' := linkFree_widen hf (show s ≤ s₀ from (by exact_mod_cast hs.trans (Nat.le_ceil _)))
  have large := th.2 (Fintype.card T) Δ (by simpa only [Fintype.card_coe] using hT) hL
  have hnT : A ≤ (Fintype.card T : ℝ) := hA₀.trans (by exact_mod_cast le_trans (le_max_right _ _) large.1)
  letI : Nonempty T := Fintype.card_pos_iff.mp (by exact_mod_cast (show 0 < (Fintype.card T:ℝ) by linarith))
  have hΔ : 0 < Δ := by linarith [large.2]
  have hfr := hF (Fintype.card T) Δ hnT large.2
  have horder : Fintype.card T ≤ n := by simpa using T.card_le_univ
  have hcap := scaled_support_heat ι inc hf hΔ (fun x => (deg x).1)
    (ambient_heat_scale horder th.1 ht hβ hs hL)
  obtain ⟨S⟩ := hN₀ ι D G inc (le_trans (le_max_left _ _) large.1) Δ C hΔ hC (support_scale T hβ.le hL) hf' hfr.width
    (fun w => hfr.near _ (dG w)) (fun x => (deg x).1) (fun x => (deg x).2)
    (fun L hL x y => (le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card T)).mpr
      (by simpa only [C, mul_comm] using hcap L hL x y)) links
  obtain ⟨data⟩ := combine_frozen F k t s₀ K ι G D inc hf' hΔ hp hC hγ hδ (fun x => (deg x).2) (fun x => (deg x).1) hfr S
  exact compile ι G t data
end Erdos713.BoolNet
