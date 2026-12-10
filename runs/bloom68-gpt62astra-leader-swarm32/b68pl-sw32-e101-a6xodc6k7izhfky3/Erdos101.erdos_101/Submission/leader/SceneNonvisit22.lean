import Submission.NonvisitFrame22
import Submission.CurveData24

/-! # The nonvisiting arm on a family of true finite plane drawings

The spatial specializations of every moving row come from the same original copy,
and the space of expressions used for specialization does not depend on the kept web.
Only the two polynomial certificates at each retained event enter from the mask split.
-/

namespace Erdos101.SceneData14
open Filter MvPolynomial ForkSpec22 CurveData24
open scoped Matrix
noncomputable section

variable (D : Family) (G : Register U D.s 4)

private abbrev expr (x : Rows D.scene) := Register.poly U 4 D.p x

private theorem row_image (x : Rows D.scene) : G.fn ∘ expr D x = G.mover D.p x :=
  funext (G.image_pre D.p x)

private def seeded (keep : ∀ i, Finset (D.scene i).E) (u v : Fin 3) (hne : u ≠ v) :
    Seeded (MvPolynomial D.σ C₁) G.L G.M U
      (fun i => (D.scene i).primary (keep i) G.copy u v hne) := by
  have copy := D.copy_profile G.copy G.actual (expr D)
    (fun x j => G.copy_poly D.p x j (D.deg x j))
  exact {
    S := ⟨G.fn,G.actual,G.specialize⟩
    coeff := C
    κ := G.κ
    generic := G.const_fn
    actual := G.const_actual
    p := expr D
    q := expr D
    pcoh := Register.poly_congr U 4 D.p
    qcoh := Register.poly_congr U 4 D.p
    plin := fun x => (row_image D G x).symm ▸ G.independent_mover D.p x 4 (D.deg x) (D.test x)
    pcopy := copy
    qcopy := copy }

private abbrev center (e : Events D.scene) : Fin 3 → G.L :=
  ![G.κ (sx D.scene (hub D.scene e)),G.κ (sy D.scene (hub D.scene e)),1]

private theorem center_is (e : Events D.scene) :
    G.κ ∘ realRays U (fun i => (D.scene i).static ((D.scene i).pin (e i))) = center D G e := by
  funext j; fin_cases j
  · rfl
  · rfl
  · change G.κ (realRays U _ 2) = 1
    rw [realRays_last,map_one]

private theorem det_eq_det₃ {F : Type*} [CommRing F] (p q r : Fin 3 → F) :
    det3 p q r = det₃ p q r := by
  simp [det3,det₃,Matrix.det_fin_three]; ring

private theorem incident (e : Events D.scene) (a b : Fin 3) :
    det3 (algebraMap G.L G.M ∘ center D G e) (G.mover D.p (slot D.scene a e))
      (G.mover D.p (slot D.scene b e)) = 0 := by
  let T := MaskModel24.seedField U D.s
  obtain ⟨det,_⟩ := D.curve_profile T.val.toRingHom (algebraMap C₁ T) (Register.raw_scalar U D.s)
    (Register.pre U D.s 4 D.p) (fun x j => Register.raw_pre U D.s 4 D.p x j (D.deg x j)) G.ψ.toRingHom
  have h := det e a b
  have ce : algebraMap G.L G.M ∘ center D G e =
      ![G.ψ (algebraMap C₁ T (sx D.scene (hub D.scene e))),
        G.ψ (algebraMap C₁ T (sy D.scene (hub D.scene e))),1] := by
    funext i; fin_cases i
    · exact (G.scalar _).symm
    · exact (G.scalar _).symm
    · exact map_one _
  rw [det_eq_det₃,ce]
  simpa only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Function.comp_def,G.image_pre] using h

/-- A dense two-slot nonvisiting alternative cannot occur in a true family.
`sparse` is the ordinary finite spatial scene theorem (`Scene4.spatial`); `hm`
uses the unsheared static center and the very same movers as `Register.branches`.
-/
theorem Family.nonvisiting (keep : ∀ i, Finset (D.scene i).E) (u v : Fin 3) (huv : u ≠ v)
    (sparse : Spatial) {K : ℕ} (hK : 0 < K)
    (hd : ∀ᶠ i in U, (Fintype.card (D.scene i).Sites)^2 ≤ K * (keep i).card)
    (hm : ∀ e : Events D.scene, (∀ᶠ i in U, e i ∈ keep i) → ∀ j ∈ ({u,v} : Set (Fin 3)),
      ∃ d, ∃ f : MvPolynomial (Fin 3) G.L, f.IsHomogeneous d ∧
        f.eval₂ (algebraMap G.L G.M) (G.mover D.p (slot D.scene j e)) = 0 ∧
        eval ![G.κ (sx D.scene (hub D.scene e)),G.κ (sy D.scene (hub D.scene e)),1] f ≠ 0) : False := by
  classical
  let P i := (D.scene i).primary (keep i) G.copy u v huv
  let B := seeded D G keep u v huv
  have left (e : Seeded.Hot U P) : B.genericLeft e = G.mover D.p (slot D.scene u e.val) := row_image D G _
  have right (e : Seeded.Hot U P) : B.genericRight e = G.mover D.p (slot D.scene v e.val) := row_image D G _
  have pivot (e : Seeded.Hot U P) : B.genericPivot e = center D G e.val := center_is D G _
  apply D.primary_end keep G.copy u v huv sparse hK hd
  apply B.nonvisiting_flat G.isFunctionField G.exact_constants
  · intro e; rw [left,right,pivot]; exact incident D G _ _ _
  · intro e Q hQ; rw [pivot]
    rcases hQ with rfl | he
    · rw [left]; exact hm e.val e.prop u (by simp)
    · rcases Set.mem_singleton_iff.mp he with rfl
      rw [right]; exact hm e.val e.prop v (by simp)

end
end Erdos101.SceneData14

#print axioms Erdos101.SceneData14.Family.nonvisiting
