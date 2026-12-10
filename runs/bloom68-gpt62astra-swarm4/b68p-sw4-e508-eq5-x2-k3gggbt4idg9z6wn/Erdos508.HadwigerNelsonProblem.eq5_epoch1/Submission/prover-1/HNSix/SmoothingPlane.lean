import Submission.HNSix.SmoothingLinear

/-! The full planar version of linear smoothing, for a single (not necessarily
separable) continuous weight of compact support. -/
noncomputable section
namespace HNSix
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "⟪" x "," y "⟫" => inner ℝ x y

namespace LocalVolume
variable (Λ : LocalVolume)

/-- The iterated local volume in ordinary complex coordinates. -/
def Lℂ (f : ℂ → ℝ) := Λ.L₂ (fun x y => f ⟨x,y⟩)

/-- Uniform local bound on a square for the iterated functional. -/
theorem abs_le₂ {F : ℝ → ℝ → ℝ} (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (H : ∀ x y, |F x y| ≤ C) (S : ∀ x y, R < |x| ∨ R < |y| → F x y = 0) :
    |Λ.L₂ F| ≤ (2*R)^2*C := by
  rw [show (2*R)^2*C = (2*R)*((2*R)*C) by ring]
  apply Λ.abs_le R _ hR (by positivity)
  · exact fun y => Λ.abs_le R C hR hC (fun x => H x y) (fun x hx => S x y (.inl hx))
  · intro y hy; simp only [fun x => S x y (.inr hy),Λ.zero]

private def RadBound (f : ℂ → ℝ) (R C : ℝ) :=
  (∀ z, |f z| ≤ C) ∧ ∀ z, R < ‖z‖ → f z = 0
private def RadBox (f : ℂ → ℝ) := ∃ R C, 0 ≤ R ∧ 0 ≤ C ∧ RadBound f R C

private theorem square_support {f : ℂ → ℝ} {R C : ℝ} (H : RadBound f R C) (x y : ℝ)
    (h : R < |x| ∨ R < |y|) : f ⟨x,y⟩ = 0 := by
  exact H.2 _ (h.elim (fun h => h.trans_le (Complex.abs_re_le_norm ⟨x,y⟩))
    (fun h => h.trans_le (Complex.abs_im_le_norm ⟨x,y⟩)))

private theorem toSquare {f : ℂ → ℝ} (H : RadBox f) : BoxFn₂ (fun x y => f ⟨x,y⟩) := by
  obtain ⟨R,C,hR,hC,H⟩ := H
  exact ⟨R,C,hR,hC,fun x y => H.1 _,square_support H⟩

private theorem compactBound {f : ℂ → ℝ} (hf : Continuous f) (hK : HasCompactSupport f) : RadBox f := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  refine ⟨max R 0,max C 0,le_max_right ..,le_max_right ..,fun z => ?_, fun z hz => ?_⟩
  · by_cases h : f z = 0
    · simp [h]
    · exact (hC z (subset_tsupport f h)).trans (le_max_left ..)
  · by_contra hn
    have H := hR (subset_tsupport f hn)
    simp only [Metric.mem_closedBall,dist_zero_right] at H
    exact hz.not_ge (H.trans (le_max_left ..))

private theorem shiftC {f : ℂ → ℝ} (hf : RadBox f) (h : ℂ) : Λ.Lℂ (fun z => f (z+h)) = Λ.Lℂ f :=
  Λ.shift₂ h.re h.im (toSquare hf)

private theorem bound_weight {w : ℂ → ℝ} {R C : ℝ} (H : RadBound w R C) (π : TrRep ℂ E) (b v : E) :
    RadBound (fun z => w z * ⟪b,π.U z v⟫) R (C*(‖b‖*‖v‖)) := by
  refine ⟨fun z => ?_,fun z hz => by simp only [H.2 z hz,zero_mul]⟩
  rw [abs_mul]
  exact mul_le_mul (H.1 z) (by simpa only [LinearIsometryEquiv.norm_map] using abs_real_inner_le_norm b (π.U z v))
    (abs_nonneg _) ((abs_nonneg _).trans (H.1 0))

private theorem boundC {w : ℂ → ℝ} {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (H : RadBound w R C)
    (π : TrRep ℂ E) (b v : E) : |Λ.Lℂ (fun z => w z * ⟪b,π.U z v⟫)| ≤ (2*R)^2*C*‖b‖*‖v‖ := by
  let H' := bound_weight H π b v
  rw [show (2*R)^2*C*‖b‖*‖v‖ = (2*R)^2*(C*(‖b‖*‖v‖)) by ring]
  exact Λ.abs_le₂ R _ hR (by positivity) (fun x y => H'.1 _) (square_support H')

/-- Linear smoothing for **all** real-valued continuous compactly supported planar weights. -/
theorem smooth_plane_compact [CompleteSpace E] (π : TrRep ℂ E) {v : E} (hv : π.Sing v) (b : E)
    (w : ℂ → ℝ) (hw : Continuous w) (hK : HasCompactSupport w) :
    Λ.Lℂ (fun z => w z * ⟪b,π.U z v⟫) = 0 := by
  obtain ⟨R,C,hR,hC,H⟩ := compactBound hw hK
  have B (u : E) : RadBox (fun z => w z * ⟪b,π.U z u⟫) :=
    ⟨R,_,hR,by positivity,bound_weight H π b u⟩
  let T : E →ₗ[ℝ] ℝ := {
    toFun := fun u => Λ.Lℂ (fun z => w z * ⟪b,π.U z u⟫)
    map_add' := fun u u' => by
      simpa only [Lℂ,map_add,inner_add_right,mul_add] using Λ.add₂ (toSquare (B u)) (toSquare (B u'))
    map_smul' := fun a u => by
      simpa only [Lℂ,map_smul,real_inner_smul_right,mul_left_comm (w _) a,smul_eq_mul,RingHom.id_apply] using
        Λ.smul₂ a (toSquare (B u)) }
  let T' := T.mkContinuous ((2*R)^2*C*‖b‖) (fun u => Λ.boundC hR hC H π b u)
  let A := (InnerProductSpace.toDual ℝ E).symm T'
  have hA (u : E) : ⟪A,u⟫ = Λ.Lℂ (fun z => w z * ⟪b,π.U z u⟫) := InnerProductSpace.toDual_symm_apply
  rw [← hA]; apply hv
  have hs (h : ℂ) (u : E) : ⟪π.U h A,u⟫ = Λ.Lℂ (fun z => w (z+h) * ⟪b,π.U z u⟫) := by
    rw [π.move_inner,hA,← Λ.shiftC (B (π.U (-h) u)) h]
    simp only [← π.add,add_neg_cancel_right]
  apply Metric.continuous_iff.mpr
  intro q ε hε
  let K := (2*(R+1))^2*(‖b‖+1)
  have hKp : 0 < K := by dsimp [K]; positivity
  let η := ε/K
  have hη : 0 < η := div_pos hε hKp
  obtain ⟨δ,hδ,Hδ⟩ := Metric.uniformContinuous_iff.mp (hK.uniformContinuous_of_continuous hw) η hη
  refine ⟨min δ 1,lt_min hδ zero_lt_one,fun p hp => ?_⟩
  let h := p-q
  have hh : ‖h‖ < min δ 1 := by simpa only [h,dist_eq_norm] using hp
  have hsmall : ‖h‖ < 1 := hh.trans_le (min_le_right ..)
  have Hd : RadBound (fun z => w (z+h)-w z) (R+1) η := by
    refine ⟨fun z => le_of_lt (Hδ (a := z+h) (b := z) ?_),fun z hz => ?_⟩
    · simpa only [dist_eq_norm, add_sub_cancel_left] using hh.trans_le (min_le_left ..)
    · have h₀ := norm_add_le (z+h) (-h)
      simp only [add_neg_cancel_right,norm_neg] at h₀
      simp only [H.2 (z+h) (by linarith), H.2 z (by linarith), sub_self]
  let D := π.U h A - A
  have Ht (u : E) : ⟪D,u⟫ ≤ (2*(R+1))^2*η*‖b‖*‖u‖ := by
    change ⟪π.U h A - A,u⟫ ≤ _
    rw [inner_sub_left,hs,hA]
    have hdiff := Λ.add₂ (toSquare (B u)) (toSquare (f := fun z => (w (z+h)-w z) * ⟪b,π.U z u⟫)
      ⟨R+1,_,by linarith,by positivity,bound_weight Hd π b u⟩)
    have eq (z : ℂ) : w z * ⟪b,π.U z u⟫ + (w (z+h)-w z) * ⟪b,π.U z u⟫ = w (z+h) * ⟪b,π.U z u⟫ := by ring
    simp only [eq] at hdiff
    have hd : Λ.Lℂ (fun z => w (z+h)*⟪b,π.U z u⟫) = Λ.Lℂ (fun z => w z*⟪b,π.U z u⟫) +
        Λ.Lℂ (fun z => (w (z+h)-w z)*⟪b,π.U z u⟫) := hdiff
    rw [hd,add_sub_cancel_left]
    exact (le_abs_self _).trans (Λ.boundC (by linarith : 0 ≤ R+1) hη.le Hd π b u)
  have hnorm : ‖D‖ ≤ (2*(R+1))^2*η*‖b‖ := by
    by_cases hD : D = 0
    · simp only [hD,norm_zero]; positivity
    · apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hD)
      simpa only [real_inner_self_eq_norm_sq,pow_two] using Ht D
  have heq : π.U p A = π.U q (π.U h A) := by rw [← π.add,show q+h=p by dsimp [h]; abel]
  rw [heq, LinearIsometryEquiv.dist_map, dist_eq_norm]
  apply hnorm.trans_lt
  calc (2*(R+1))^2*η*‖b‖ < K*η := by dsimp [K]; nlinarith [mul_pos (show 0 < (2*(R+1))^2 by positivity) hη]
    _ = ε := by dsimp [η]; field_simp

end LocalVolume
end HNSix
