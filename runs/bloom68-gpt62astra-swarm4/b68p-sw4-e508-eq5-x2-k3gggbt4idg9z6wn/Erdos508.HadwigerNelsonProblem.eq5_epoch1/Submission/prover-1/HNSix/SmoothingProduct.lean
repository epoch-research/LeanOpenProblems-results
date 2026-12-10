import Submission.HNSix.SmoothingVolume

noncomputable section
namespace HNSix
open Set MeasureTheory

/-- Bounded functions supported in a bounded square. -/
def BoxFn₂ (F : ℝ → ℝ → ℝ) : Prop := ∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧
  (∀ x y, |F x y| ≤ C) ∧ ∀ x y, R < |x| ∨ R < |y| → F x y = 0

namespace BoxFn₂
variable {F : ℝ → ℝ → ℝ}

theorem section_x (hF : BoxFn₂ F) (y : ℝ) : BoxFn (fun x => F x y) := by
  obtain ⟨R,C,hR,hC,H,S⟩ := hF
  exact ⟨R,C,hR,hC,fun x => H x y,fun x hx => S _ _ (.inl hx)⟩

theorem outer (hF : BoxFn₂ F) (Λ : LocalVolume) : BoxFn (fun y => Λ.L (fun x => F x y)) := by
  obtain ⟨R,C,hR,hC,H,S⟩ := hF
  exact ⟨R,2*R*C,hR,by positivity,fun y => Λ.abs_le R C hR hC (fun x => H x y)
    (fun x hx => S _ _ (.inl hx)),fun y hy => by simp [fun x => S x y (.inr hy), Λ.zero]⟩

theorem tensor {f g : ℝ → ℝ} (hf : BoxFn f) (hg : BoxFn g) : BoxFn₂ (fun x y => f x * g y) := by
  obtain ⟨R,C,hR,hC,H,S⟩ := hf
  obtain ⟨R',C',hR',hC',H',S'⟩ := hg
  refine ⟨max R R',C*C',hR.trans (le_max_left ..),mul_nonneg hC hC',fun x y => ?_, fun x y h => ?_⟩
  · simpa [abs_mul] using mul_le_mul (H x) (H' y) (abs_nonneg _) hC
  · rcases h with h|h
    · simp [S x ((le_max_left ..).trans_lt h)]
    · simp [S' y ((le_max_right ..).trans_lt h)]

theorem of_compact (hf : Continuous F.uncurry) (hK : HasCompactSupport F.uncurry) : BoxFn₂ F := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hK.isBounded
  refine ⟨max R 0,max C 0,le_max_right ..,le_max_right ..,fun x y => ?_,fun x y h => ?_⟩
  · by_cases h : F x y = 0
    · simp [h]
    · exact (hC (x,y) (subset_tsupport F.uncurry h)).trans (le_max_left ..)
  · by_contra hn
    have H := hR (subset_tsupport F.uncurry (a := (x,y)) hn)
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff] at H
    exact h.elim (fun hx => hx.not_ge (H.1.trans (le_max_left ..)))
      (fun hy => hy.not_ge (H.2.trans (le_max_left ..)))
end BoxFn₂

namespace LocalVolume
variable (Λ : LocalVolume) {F G : ℝ → ℝ → ℝ}

theorem add₂ (hF : BoxFn₂ F) (hG : BoxFn₂ G) :
    Λ.L₂ (fun x y => F x y + G x y) = Λ.L₂ F + Λ.L₂ G := by
  simp only [L₂, fun y => Λ.add (hF.section_x y) (hG.section_x y), Λ.add (hF.outer Λ) (hG.outer Λ)]

theorem smul₂ (a : ℝ) (hF : BoxFn₂ F) : Λ.L₂ (fun x y => a * F x y) = a * Λ.L₂ F := by
  simp only [L₂, fun y => Λ.smul a (hF.section_x y), Λ.smul a (hF.outer Λ)]

theorem pos₂ (hF : BoxFn₂ F) (H : ∀ x y, 0 ≤ F x y) : 0 ≤ Λ.L₂ F :=
  Λ.pos (hF.outer Λ) (fun y => Λ.pos (hF.section_x y) (fun x => H x y))

theorem shift₂ (a b : ℝ) (hF : BoxFn₂ F) : Λ.L₂ (fun x y => F (x+a) (y+b)) = Λ.L₂ F := by
  simp only [L₂, fun y => Λ.shift a (hF.section_x y), Λ.shift b (hF.outer Λ)]

theorem tensor {f g : ℝ → ℝ} (hf : BoxFn f) (hg : BoxFn g) :
    Λ.L₂ (fun x y => f x * g y) = Λ.L f * Λ.L g := by
  have H y : Λ.L (fun x => f x * g y) = Λ.L f * g y := by
    simpa only [mul_comm (g y)] using Λ.smul (g y) hf
  simp only [L₂, H, Λ.smul _ hg]

theorem box₂ (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    Λ.L₂ (fun x y => boxInd a b x * boxInd c d y) = (b-a)*(d-c) := by
  rw [Λ.tensor (BoxFn.box ..) (BoxFn.box ..), Λ.box _ _ hab, Λ.box _ _ hcd]

/-- The iterated Banach volume agrees with the iterated ordinary integral on continuous
compactly supported tests. This is not an interchange theorem for nonmeasurable functions. -/
theorem integral₂ (hf : Continuous F.uncurry) (hK : HasCompactSupport F.uncurry) :
    Λ.L₂ F = ∫ y, ∫ x, F x y := by
  obtain ⟨R,_,hR,_,_,hS⟩ := BoxFn₂.of_compact hf hK
  have hkx x (hx : x ∉ Icc (-R) R) : R < |x| := lt_of_not_ge fun h => hx (_root_.abs_le.mp h)
  have H y : Λ.L (fun x => F x y) = ∫ x, F x y := by
    apply Λ.integral (hf.comp (continuous_id.prodMk continuous_const))
    exact HasCompactSupport.intro' (K := Icc (-R) R) isCompact_Icc isClosed_Icc (fun x hx => hS x y (.inl (hkx x hx)))
  simp only [L₂, H]
  apply Λ.integral
  · apply continuousOn_univ.mp
    exact continuousOn_integral_of_compact_support isCompact_Icc (hf.comp continuous_swap).continuousOn
      (fun y x _ hx => hS x y (.inl (hkx x hx)))
  · exact HasCompactSupport.intro' (K := Icc (-R) R) isCompact_Icc isClosed_Icc fun y hy => by
      simp only [fun x => hS x y (.inr (hkx y hy)), integral_zero]

end LocalVolume
end HNSix
