import Submission.CoronaFrontierElimination
import Submission.ReservoirLifting
import Submission.CommonNeighborPruning
import Submission.Regularization

/-!
# Upper assembly: literal rooted transport and prescribed orientation

All auxiliary occurrences below are in one specified Boolean orientation.
Unoriented freeness is used only for the fixed actual ambient forbidden graph.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaUpper
open SimpleGraph RootedGraph RootedPacking TreeCut StationaryTree
variable {R U R' U' V P : Type*}

/-- Relabel roots and interiors separately, without changing either role. -/
def rootedIso {F : SimpleGraph (R ⊕ U)} {H : SimpleGraph (R' ⊕ U')}
    (r : R ≃ R') (u : U ≃ U')
    (h : ∀ x y, H.Adj (Sum.map r u x) (Sum.map r u y) ↔ F.Adj x y) : F ≃g H where
  toEquiv := Equiv.sumCongr r u
  map_rel_iff' := h _ _

/-- Literal rooted relabelling commutes with every physical power. -/
def rootedPowerIso {F : SimpleGraph (R ⊕ U)} {H : SimpleGraph (R' ⊕ U')}
    (r : R ≃ R') (u : U ≃ U')
    (h : ∀ x y, H.Adj (Sum.map r u x) (Sum.map r u y) ↔ F.Adj x y)
    (P : Type*) : power F P ≃g power H P where
  toEquiv := Equiv.sumCongr r (Equiv.prodCongr (Equiv.refl P) u)
  map_rel_iff' := by
    rintro (a | ⟨i,a⟩) (b | ⟨j,b⟩)
    · rfl
    · exact h (.inl a) (.inr b)
    · exact h (.inr a) (.inl b)
    · exact and_congr Iff.rfl (h (.inr a) (.inr b))

/-- Ampleness is invariant under a literal root/nonroot relabelling. -/
theorem ample_rootedIso_iff {F : SimpleGraph (R ⊕ U)} {H : SimpleGraph (R' ⊕ U')}
    (r : R ≃ R') (u : U ≃ U')
    (h : ∀ x y, H.Adj (Sum.map r u x) (Sum.map r u y) ↔ F.Adj x y)
    (G : SimpleGraph V) (w : R' → V) (q : ℕ) :
    Ample F G (w ∘ r) q ↔ Ample H G w q := by
  let e := rootedIso r u h
  constructor
  · intro ha
    exact Reservoir.ample_project e.symm.toCopy r.symm u.symm (fun _ => rfl)
      (fun _ => rfl) (fun a => by simp) ha
  · intro ha
    exact Reservoir.ample_project e.toCopy r u (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) ha

/-- The inherited color on every ordinary P2 in a properly colored source. -/
theorem p2_color {W : Type*} {T : SimpleGraph W} (σ : W → Bool)
    (hσ : ProperColor T σ) (e : Copy CommonNeighbor.P2 T) :
    σ ∘ e = CommonNeighbor.P2Color (σ (e none)) := by
  funext v
  cases v with
  | none => rfl
  | some b =>
    have hn := hσ (e.toHom.map_rel (show CommonNeighbor.P2.Adj none (some b) by
      simp [CommonNeighbor.P2]))
    change σ (e (some b)) = !(σ (e none))
    cases h₁ : σ (e none) <;> cases h₂ : σ (e (some b)) <;> simp_all

/-- Connected pattern petals force the whole orientation from one shared root.
No inference from an unoriented base occurrence is used. -/
theorem power_colors_of_root [Fintype V] {F : SimpleGraph (R ⊕ U)} (hF : F.Connected)
    (hR : RootsIndependent F) (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool)
    (σ : R ⊕ U → Bool) (hside : ProperColor G side) (hσ : ProperColor F σ)
    {t : ℕ} (ht : 0 < t) (e : Copy (power F (Fin t)) G) (r : R)
    (hr : side (e (.inl r)) = σ (.inl r)) :
    ∀ w, side (e w) = σ (foldVertex w) := by
  have hp (i : Fin t) : ∀ w, side (e (petalVertex i w)) = σ w := by
    apply (all_colors_iff_at G hF side σ hside hσ
      (fun {_ _} hh => (e.comp (petalCopy F hR i)).toHom.map_rel hh) (.inl r)).mpr
    exact hr
  rintro (a | ⟨i,u⟩)
  · exact hp ⟨0,ht⟩ (.inl a)
  · exact hp i (.inr u)

end Erdos571.CoronaUpper

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph RootedGraph RootedPacking TreeCut StationaryTree
variable {A B V : Type*} (C : Core A B)

/-- A whole power in the nominal A-true orientation of a supplied host coloring. -/
def OrientedPower (G : SimpleGraph V) (side : V → Bool) (t : ℕ) : Prop :=
  ∃ e : Copy (power C.target (Fin t)) G, ∀ w, side (e w) = C.color (foldVertex w)

/-- Actual freeness implies absence in either prescribed coloring, not conversely. -/
theorem not_orientedPower_of_free (G : SimpleGraph V) (side : V → Bool) (t : ℕ)
    (hf : (power C.target (Fin t)).Free G) : ¬C.OrientedPower G side t := by
  rintro ⟨e,_⟩
  exact hf ⟨e⟩

end Erdos571.CoronaFrontier.Core
