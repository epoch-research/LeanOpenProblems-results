import Submission.PanelBranches24
import Submission.RawFrameEscape24
import Submission.VisitEnd18

/-! The unsheared f523 row tests on the actual f456 hub and slots, in any
register of that family. No restriction to a retained set of events is needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Erdos101.GeoJoin24
open SceneData14 CurveData24 PanelBranches24
open scoped Matrix

variable (D : Family) (G : Reg D)

/-- Raw static coordinates, embedded into the register's constants. -/
abbrev A (e : Events D.scene) : G.L × G.L :=
  (G.κ (sx D.scene (hub D.scene e)), G.κ (sy D.scene (hub D.scene e)))

/-- Original slot order, as quotient row IDs rather than a choice of representatives. -/
abbrev rows (e : Events D.scene) (j : Fin 3) : RowID D := (slot D.scene j e : RowID D)

/-- The one finite-catalogue span used for every row. -/
abbrev V : Submodule G.L G.M := Submodule.span G.L (G.catalog : Set G.M)

private theorem tests (e : Events D.scene) :
    let q := fun i => qID D G (rows D e i)
    let z := A D G e
    (∀ i j, det₃ ![algebraMap G.L G.M z.1, algebraMap G.L G.M z.2, 1] (q i) (q j) = 0) ∧
    Pairwise fun i j => ∃ a b : Fin 3, q i a * q j b ≠ q i b * q j a := by
  obtain ⟨hd, hs⟩ := D.curve_profile (MaskModel24.seedField U D.s).val.toRingHom
    (algebraMap C₁ (MaskModel24.seedField U D.s)) (Register.raw_scalar U D.s)
    (Register.pre U D.s 4 D.p) (fun x j => Register.raw_pre U D.s 4 D.p x j (D.deg x j))
    G.ψ.toRingHom
  have base (c : C₁) : G.ψ.toRingHom (algebraMap C₁ (MaskModel24.seedField U D.s) c) =
      algebraMap G.L G.M (G.κ c) := G.scalar c
  have coord (x : Rows D.scene) (j : Fin 3) : G.ψ.toRingHom (Register.pre U D.s 4 D.p x j) =
      qID D G (x : RowID D) j := G.image_pre D.p x j
  have triple (x : Rows D.scene) : G.ψ.toRingHom ∘ Register.pre U D.s 4 D.p x =
      qID D G (x : RowID D) := funext (coord x)
  constructor
  · intro i j
    simpa only [base, triple] using hd e i j
  · intro i j hij
    simpa only [coord] using hs e i j hij

/-- f523's bracket test, including equal slots, with the constant hub as the first row. -/
theorem line (e : Events D.scene) (i j : Fin 3) :
    Matrix.det (Matrix.of ![![algebraMap G.L G.M (A D G e).1, algebraMap G.L G.M (A D G e).2, 1],
      qID D G (rows D e i), qID D G (rows D e j)]) = 0 :=
  (tests D G e).1 i j

/-- f523's projective separation test: each pair of distinct slots has a nonzero minor. -/
theorem sep (e : Events D.scene) :
    Pairwise fun i j => ∃ a b : Fin 3,
      qID D G (rows D e i) a * qID D G (rows D e j) b ≠
      qID D G (rows D e i) b * qID D G (rows D e j) a :=
  (tests D G e).2

theorem li (i : RowID D) : LinearIndependent G.L (qID D G i) := by
  induction i using Quotient.inductionOn with
  | _ x => exact G.independent_mover D.p x 4 (D.deg x) (D.test x)

theorem mem (i : RowID D) (j : Fin 3) : qID D G i j ∈ V D G := by
  induction i using Quotient.inductionOn with
  | _ x => exact G.mem_catalog D.p x j

theorem fg : (V D G).FG := Submodule.fg_span G.catalog.finite_toSet

end Erdos101.GeoJoin24

namespace Erdos101.PanelVisit24
open Filter SceneData14 PanelBranches24 CurveData24

/-- A retained common-curve branch of the actual family contradicts the
moving-pencil endpoint in the raw hub chart and original slot order. -/
theorem visited (D : Family) (G : Reg D) (T : NamedData D G)
    (keep : ∀ i, Finset (D.scene i).E) {K : ℕ}
    (hk : ∀ᶠ i in U, keep i ⊆ Finset.univ ∧ (Fintype.card (D.scene i).Sites)^2 ≤ K*(keep i).card)
    (u v : Fin 3) (huv : u ≠ v) (w : RowID D)
    (hit : ∀ e : Events D.scene, (∀ᶠ i in U, e i ∈ keep i) →
      Polynomial.evalEval (GeoJoin24.A D G e).1 (GeoJoin24.A D G e).2 (T.form (T.nm w)) = 0 ∧
      T.nm (GeoJoin24.rows D e u) = T.nm w ∧ T.nm (GeoJoin24.rows D e v) = T.nm w) : False := by
  apply VisitEnd18.visited G.isFunctionField G.exact_constants (GeoJoin24.V D G) (GeoJoin24.fg D G)
    (qID D G) (GeoJoin24.li D G) (GeoJoin24.mem D G) (T.form ∘ T.nm) T.bound T.per
    (fun e : Events D.scene => ∀ᶠ i in U, e i ∈ keep i) (GeoJoin24.A D G) (GeoJoin24.rows D)
    (VisitEscape18.esc_of_fixed_lists (FrameEscape24.raw D G keep hk)) u v huv w
  · intro e he
    obtain ⟨h0,h1,h2⟩ := hit e he
    exact ⟨h0,(T.assoc _ _).2 h1.symm, (T.assoc _ _).2 h2.symm⟩
  · exact fun e _ => GeoJoin24.sep D G e
  · exact fun e _ => GeoJoin24.line D G e
end Erdos101.PanelVisit24
#print axioms Erdos101.PanelVisit24.visited
