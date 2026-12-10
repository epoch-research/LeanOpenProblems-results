import Submission.Proof.Work.MixedRank22
import Submission.Proof.Work.NonmixedClaim22
import Submission.Proof.Work3.ZoneGates

/-! .                                                                     

                                                                           
                                                                           
                                                                         
                                                                            
                                                         
-/

noncomputable section
namespace Erdos1083.ZoneNative22
open NonmixedClaim22 WittChart20 ZoneChart MvPolynomial MixedRank22 QuadraticMap
variable {V : Type} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}
variable {A B h : ℕ} {G : QuadricCore.Good (associated Q)} (c : Chart G h)
  (D : Frame Q A B) (hs : LinearMap.BilinForm.IsSymm (associated Q))

/-- .                                                                        
                                                                                -/
def gradeReadL : V →ₗ[ℝ] Pt (h+1) where
  toFun := c.gradeRead hs
  map_add' x y := by ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [Chart.gradeRead]
  map_smul' t x := by ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [Chart.gradeRead]

abbrev ℓ (j : LabelVar A (B-A)) : Module.Dual ℝ V :=
  (LinearMap.proj j).comp ((labelCoords A (B-A)).toLinearMap.comp D.coords.toLinearMap)

/-- .                                                                         -/
def redReadout : ZoneGates.Readout (Fin (h+1)) A (B-A) where
  slots j := gradePull c (ℓ D j)
  read := (gradeReadL c hs).comp D.coords.symm.toLinearMap
  offset := 0
  grade := ((associated Q) G.e).comp D.coords.symm.toLinearMap

/-- .                                                                         
                                           -/
def blueReadout : ZoneGates.Readout (Fin h) A (B-A) where
  slots j := c.pull (ℓ D j)
  read := (c.read hs).comp D.coords.symm.toLinearMap
  offset := 0
  grade := ((associated Q) G.e).comp D.coords.symm.toLinearMap

theorem red_degree (j) : ((redReadout c D hs).slots j).totalDegree ≤ 1 := gradePull_degree ..
theorem blue_degree (j) : ((blueReadout c D hs).slots j).totalDegree ≤ 2 := c.degree_pull _

@[simp] theorem red_lift (r : Pt (h+1)) : (redReadout c D hs).lift r = D.coords (c.gradeLift r) := by
  apply (labelCoords A (B-A)).injective
  change (labelCoords _ _) ((labelCoords _ _).symm (_ ∘ _)) = _
  rw [LinearEquiv.apply_symm_apply]
  ext j
  exact gradePull_eval c (ℓ D j) _

@[simp] theorem blue_lift (b : Pt h) : (blueReadout c D hs).lift b = D.coords (c.mark b) := by
  apply (labelCoords A (B-A)).injective
  change (labelCoords _ _) ((labelCoords _ _).symm (_ ∘ _)) = _
  rw [LinearEquiv.apply_symm_apply]
  ext j
  exact c.eval_pull (ℓ D j) _

theorem red_normal (N : Set (Pt (h+1))) : (redReadout c D hs).NormalOn N := by
  intro r _
  rw [red_lift]
  change (associated Q) G.e (D.coords.symm (D.coords (c.gradeLift r))) = 1 ∧
    0 + c.gradeRead hs (D.coords.symm (D.coords (c.gradeLift r))) = r
  simp

theorem blue_normal (N : Set (Pt h)) : (blueReadout c D hs).NormalOn N := by
  intro b _
  rw [blue_lift]
  change (associated Q) G.e (D.coords.symm (D.coords (c.mark b))) = 1 ∧
    0 + c.read hs (D.coords.symm (D.coords (c.mark b))) = b
  simp

/-- .                                                                              -/
theorem eval_original {q b : V} (hq : (associated Q) G.e q = 1)
    (hg : (associated Q) G.e b = 1) (hn : Q b = 0) :
    eval (c.gradeRead hs q) (gradePull c (associated Q b)) = associated Q q b ∧
    eval (c.read hs b) (c.pull (associated Q q)) = associated Q q b := by
  have hnb : associated Q b b = 0 := (associated_eq_self_apply ..).trans hn
  simp only [gradePull_eval, Chart.eval_pull,c.mark_read hs hg hnb,c.gradeLift_gradeRead hs hq]
  exact ⟨hs.eq ..,trivial⟩

/-- .                                                                         
                                                                               -/
theorem both {N τ : Type*} {T : Finset τ} {q b : τ → V} {hA : 2 ≤ A} {hAB : A ≤ B}
    (P : Routing N Q hA hAB T q b) (c' : Chart G (A+B-1))
    {key : N × ChartKey A} {t : τ} (ht : t ∈ P.piece key)
    (hr : associated Q G.e (q t) = 1) (hb : associated Q G.e (b t) = 1) (hn : Q (b t) = 0)
    {NR : Set (Pt ((A+B-1)+1))} {NB W : Set (Pt (A+B-1))}
    (hR : c'.gradeRead hs (q t) ∈ NR) (hB : c'.read hs (b t) ∈ NB) (hw : P.w t ∈ W) :
    P.w t ∈ RQE.fiberSet (ZoneGates.red hA hAB key.2 (redReadout c' (P.D key.1) hs) NR W)
      (c'.gradeRead hs (q t)) ∧
    P.w t ∈ RQE.fiberSet (ZoneGates.blue hA hAB key.2 (blueReadout c' (P.D key.1) hs) NB W)
      (c'.read hs (b t)) := by
  obtain ⟨hwb,hwr⟩ := P.valid ht
  have hnb : associated Q (b t) (b t) = 0 := (associated_eq_self_apply ..).trans hn
  constructor
  · apply (ZoneGates.mem_guarded ..).2
    refine ⟨hR,hw,?_⟩
    rw [eval_redWallSubst]
    change eval (P.w t) (redWall hA hAB key.2 ((redReadout c' (P.D key.1) hs).lift _)) = 0
    rwa [red_lift,c'.gradeLift_gradeRead hs hr]
  · apply (ZoneGates.mem_guarded ..).2
    refine ⟨hB,hw,?_⟩
    rw [eval_blueWallSubst]
    change eval (P.w t) (blueWall hA hAB key.2 ((blueReadout c' (P.D key.1) hs).lift _)) = 0
    rwa [blue_lift,c'.mark_read hs hb hnb]
end Erdos1083.ZoneNative22
