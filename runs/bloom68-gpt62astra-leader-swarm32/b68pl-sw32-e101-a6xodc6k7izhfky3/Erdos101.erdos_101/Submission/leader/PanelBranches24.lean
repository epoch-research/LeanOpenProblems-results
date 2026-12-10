import Submission.SceneData14
import Submission.RegisterBranches24

/-! The named-mask split on the standalone f456 family. The finite threshold
counts *all* sites. Names are attached to quotient row IDs and the branch keeps
the same register, name table, positive density and event quantifiers. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Erdos101.PanelBranches24
open Filter SceneData14 CurveData24 VisitMask24 Trajectory31 MotionCommon24

abbrev Reg (D : Family) := Register U D.s 4
abbrev register (D : Family) : Reg D := chooseRegister U D.s 4
abbrev RowID (D : Family) := (U : Filter ℕ).Product (fun i => (D.scene i).R)
abbrev site (D : Family) (i : ℕ) (a : (D.scene i).A) : ℂ × ℂ :=
  (((D.scene i).static a 0 : ℂ), ((D.scene i).static a 1 : ℂ))
abbrev pin (D : Family) (i : ℕ) := (D.scene i).pin
abbrev row (D : Family) (j : Fin 3) (i : ℕ) := (D.scene i).row j
abbrev n (D : Family) (i : ℕ) := Fintype.card (D.scene i).Sites
abbrev full (D : Family) (i : ℕ) : Finset (D.scene i).E := Finset.univ
abbrev qID (D : Family) (G : Reg D) := movingID U G.κ 4 G.z D.p

/-- The named-mask center is literally the f456 complexified static center
in the chosen register. In particular it also fits the f456 curve profile. -/
theorem center_eq (D : Family) (G : Reg D) (e : Events D.scene) :
    G.center24 (site D) (pin D) e =
      (G.κ (sx D.scene (hub D.scene e)), G.κ (sy D.scene (hub D.scene e))) := rfl

private theorem site_injective (D : Family) (i : ℕ) : Function.Injective (site D i) := by
  intro a b h
  apply (D.scene i).static.injective
  apply PiLp.ext
  intro j
  fin_cases j
  · exact Complex.ofReal_injective (congrArg Prod.fst h)
  · exact Complex.ofReal_injective (congrArg Prod.snd h)

/-- Turn f456's section-wise degree bound into the fiber-wise bound of f441's
register entry point. Changing a single row at `i` is legitimate here:
`Family.deg` is pointwise, not an almost-everywhere degree bound. -/
private theorem degree (D : Family) (i : ℕ) (r : (D.scene i).R) (j : Fin 3) :
    (D.p i r j).totalDegree ≤ 4 := by
  classical
  let b : Rows D.scene := Function.update (fun t => Classical.choice (D.scene t).rSome) i r
  simpa only [b, Function.update_self] using D.deg b j i

/-- Full f441 data and the f399 dichotomy for precisely that table of names.
No choice of representative is needed to ask for `per` or to use `branches`. -/
structure NamedData (D : Family) (G : Reg D) where
  bound : ℕ
  overlapBound : ℕ
  N : Type
  nm : RowID D → N
  form : N → Polynomial (Polynomial G.L)
  per : ∀ b, let q := qID D G b
    Implicit (q 0 / q 2) (q 1 / q 2) bound (form (nm b)) ∧
    NoLine G.L (q 0 / q 2) (q 1 / q 2)
  assoc : ∀ a b, Associated (form a) (form b) ↔ a = b
  overlap : Overlap (fun a => {z : G.L × G.L | Polynomial.evalEval z.1 z.2 (form a) = 0}) overlapBound
  branches : G.Branches24 D.p (site D) (pin D) (row D) nm form (n D) (full D) D.K

/-- Use an already pinned register (e.g. the one from the same-mover curve
profile); this call does not choose another register. -/
def namedDataFor (D : Family) (G : Reg D) : NamedData D G := by
  classical
  apply Classical.choice
  obtain ⟨B, Δ, N, nm, form, per, assoc, hΔ⟩ := G.namedCall24_of_cap D.p 4 (degree D) D.test
  refine ⟨⟨B, Δ, N, nm, form, per, assoc, hΔ, ?_⟩⟩
  apply G.branches D.p (site D) (Eventually.of_forall (site_injective D)) (pin D) (row D)
    nm form (fun b => G.independent_mover D.p b 4 (D.deg b) (D.test b))
    (fun b => (per b).1) hΔ (n D) (full D) D.pos (tendsto_atTop.2 D.large)
  · exact Eventually.of_forall fun i => by simpa only [full, Finset.card_univ] using D.hot i
  · exact Eventually.of_forall fun i => Fintype.card_le_of_injective
      (Sum.inl : (D.scene i).A → (D.scene i).Sites) Sum.inl_injective
  · exact Eventually.of_forall fun i j => (Finset.card_le_univ _).trans (Fintype.card_le_of_injective
      (Sum.inr : (D.scene i).R → (D.scene i).Sites) Sum.inr_injective)
  · exact Eventually.of_forall fun i j => ((D.scene i).tagpair j).injOn

end Erdos101.PanelBranches24

namespace Erdos101.SceneData14.Family
/-- Family-only entry point: choose one register and get the genuine named
curves and both dense alternatives on that very register. -/
def namedData (D : SceneData14.Family) : PanelBranches24.NamedData D (PanelBranches24.register D) :=
  PanelBranches24.namedDataFor D (PanelBranches24.register D)
end Erdos101.SceneData14.Family

#print axioms Erdos101.Trajectory31.named_plane_rows
#print axioms Erdos101.CurveData24.Register.namedCall24_of_cap
#print axioms Erdos101.CurveData24.Register.branches
#print axioms Erdos101.PanelBranches24.namedDataFor
#print axioms Erdos101.SceneData14.Family.namedData
