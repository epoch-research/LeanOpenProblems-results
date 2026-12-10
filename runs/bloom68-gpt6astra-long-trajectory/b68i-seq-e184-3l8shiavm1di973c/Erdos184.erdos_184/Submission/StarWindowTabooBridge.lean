import Submission.StarWindowTaboo
import Submission.StarWindowBridgePhysical

/-!
# New physical bridge laws after each realized full taboo

The survivor graph, degrees, transition kernel, access distributions, terminal
reciprocal degree and normalizer are all rebuilt. Full previous physical
interiors are pulled back along the bulk embedding; no old bridge is
conditioned on avoiding them.
-/

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowTaboo
open StarWindow StarWindowPuncture StarWindowMixing StarWindowBridge
variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
variable (B : SimpleGraph V) [DecidableRel B.Adj]
variable {G : SimpleGraph A} [DecidableRel G.Adj]

lemma survivor_degree_upper (W : Finset V) (v : Survivor W) :
    ((survivorGraph B W).degree v : ℝ) ≤ degree B v := by
  rw [survivor_degree]
  exact sub_le_self _ (maskDegree_nonneg B W v)

lemma survivor_card_le (W : Finset V) : Fintype.card (Survivor W) ≤ Fintype.card V :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- Real margins discharge the same once-fixed architecture time on the actual survivor. -/
def windowData (W : Finset V) {N g d μ : ℝ} (hN : 0 < N) (hg : 0 < g) (hd : 0 < d)
    (hcard : (Fintype.card V : ℝ) ≤ N) (hmax : ∀ v, degree B v ≤ N)
    (hmin : ∀ v, d / 16 + (W.card : ℝ) ≤ degree B v)
    (hgap : HasGap B μ) (hmargin : g / 32768 ≤ μ - (W.card : ℝ)) :
    MixingData (survivorGraph B W) :=
  MixingData.ofWindow hN hg hd
    ((show (Fintype.card (Survivor W) : ℝ) ≤ (Fintype.card V : ℝ) by
      exact_mod_cast survivor_card_le (V := V) W).trans hcard)
    (fun v => by have hh := survivor_degree_lower B W v; linarith [hmin v])
    (fun v => (survivor_degree_upper B W v).trans (hmax v))
    (fun f => (mul_le_mul_of_nonneg_right hmargin (variance_nonneg _ f)).trans
      (survivor_gap B W hgap f))

/-- Actual induced-survivor embedding into the original ambient graph. -/
def survivorHom (φ : B →g G) (W : Finset V) : survivorGraph B W →g G where
  toFun v := φ v.val
  map_rel' := fun h => φ.map_rel h

lemma survivorHom_injective (φ : B →g G) (hφ : Function.Injective φ) (W : Finset V) :
    Function.Injective (survivorHom B φ W) := by
  intro u v h
  exact Subtype.ext (hφ h)

lemma survivorAccess_nonempty (W A : Finset V) (h : (W.card : ℝ) < A.card) :
    (survivorAccess W A).Nonempty := by
  have hh := survivorAccess_lower W A
  have hp : (0 : ℝ) < (survivorAccess W A).card := by linarith
  exact Finset.card_pos.mp (by exact_mod_cast hp)

/-- Delete precisely the realized taboo from BOTH actual access rows. -/
def afterTaboo {φ : B →g G} {x y : A} (R : Request B φ x y) (W : Finset V)
    (hleft : (W.card : ℝ) < R.leftAccess.card)
    (hright : (W.card : ℝ) < R.rightAccess.card) :
    Request (survivorGraph B W) (survivorHom B φ W) x y where
  leftAccess := survivorAccess W R.leftAccess
  rightAccess := survivorAccess W R.rightAccess
  left_nonempty := survivorAccess_nonempty W R.leftAccess hleft
  right_nonempty := survivorAccess_nonempty W R.rightAccess hright
  left_adj := fun v hv => R.left_adj v (Finset.mem_filter.mp hv).2
  right_adj := fun v hv => R.right_adj v (Finset.mem_filter.mp hv).2
  injective := survivorHom_injective B φ R.injective W
  left_external := fun v => R.left_external v
  right_external := fun v => R.right_external v
  distinct := R.distinct

/-- Pull back EVERY forbidden physical vertex, not just endpoint labels. -/
def physicalTaboo (φ : B →g G) (W : Finset A) : Finset V :=
  Finset.univ.filter (fun v => φ v ∈ W)

lemma mem_physicalTaboo (φ : B →g G) (W : Finset A) (v : V) :
    v ∈ physicalTaboo B φ W ↔ φ v ∈ W := by simp [physicalTaboo]

lemma physicalTaboo_card (φ : B →g G) (hφ : Function.Injective φ) (W : Finset A) :
    (physicalTaboo B φ W).card ≤ W.card := by
  calc
    (physicalTaboo B φ W).card = ((physicalTaboo B φ W).image φ).card :=
      (Finset.card_image_of_injective _ hφ).symm
    _ ≤ W.card := Finset.card_le_card (by
      intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      exact (mem_physicalTaboo B φ W v).mp hv)

lemma survivorHom_avoids (φ : B →g G) (W : Finset A)
    (v : Survivor (physicalTaboo B φ W)) :
    survivorHom B φ (physicalTaboo B φ W) v ∉ W := by
  exact fun h => v.property ((mem_physicalTaboo B φ W v).mpr h)

/-- The full previous-interior budget transfers to actual forbidden bulk labels. -/
lemma physical_history_card {k ell : ℕ} (φ : B →g G) (hφ : Function.Injective φ)
    (I : Fin k → Finset A) (hI : ∀ j, (I j).card ≤ ell + 1) :
    (physicalTaboo B φ (fullTaboo I)).card ≤ k * (ell + 1) :=
  (physicalTaboo_card B φ hφ _).trans (fullTaboo_card I hI)

/-- Every newly drawn physical path avoids EVERY previous physical interior.
The law in this statement is newly constructed on the actual survivor graph. -/
theorem new_law_avoids_history {φ : B →g G} {x y : A} (R : Request B φ x y)
    {k : ℕ} (I : Fin k → Finset A)
    (hleft : ((physicalTaboo B φ (fullTaboo I)).card : ℝ) < R.leftAccess.card)
    (hright : ((physicalTaboo B φ (fullTaboo I)).card : ℝ) < R.rightAccess.card)
    (D : MixingData (survivorGraph B (physicalTaboo B φ (fullTaboo I))))
    (p : G.Path x y)
    (hp : 0 < ((afterTaboo B R (physicalTaboo B φ (fullTaboo I)) hleft hright).pathLaw D).weight p)
    (j : Fin k) : Disjoint (pathInterior p) (I j) := by
  apply disjoint_each_of_full I ?_ j
  exact (afterTaboo B R (physicalTaboo B φ (fullTaboo I)) hleft hright).pathLaw_avoids
    D (fullTaboo I) (survivorHom_avoids B φ (fullTaboo I)) p hp

/-- The architecture bulk tariff is exactly `512*ell/d²` when both actual
access sets and the actual survivor minimum are at least `d/16`. -/
theorem window_bulk_tariff {φ : B →g G} {x y : A} (R : Request B φ x y)
    (W : Finset V) {N g d μ : ℝ} (hN : 0 < N) (hg : 0 < g) (hd : 0 < d)
    (hcard : (Fintype.card V : ℝ) ≤ N) (hmax : ∀ v, degree B v ≤ N)
    (hmin : ∀ v, d / 16 + (W.card : ℝ) ≤ degree B v)
    (hgap : HasGap B μ) (hmargin : g / 32768 ≤ μ - (W.card : ℝ))
    (hleft : d / 16 + (W.card : ℝ) ≤ R.leftAccess.card)
    (hright : d / 16 + (W.card : ℝ) ≤ R.rightAccess.card)
    (u v : Survivor W) (huv : (survivorGraph B W).Adj u v) :
    let hl : (W.card : ℝ) < R.leftAccess.card := by linarith
    let hr : (W.card : ℝ) < R.rightAccess.card := by linarith
    let D := windowData B W hN hg hd hcard hmax hmin hgap hmargin
    ((afterTaboo B R W hl hr).pathLaw D).prob
      (fun p => s(φ u, φ v) ∈ p.val.edges) ≤ 512 * (D.length : ℝ) / d ^ 2 := by
  dsimp only
  have hl : (W.card : ℝ) < R.leftAccess.card := by linarith
  have hr : (W.card : ℝ) < R.rightAccess.card := by linarith
  let D := windowData B W hN hg hd hcard hmax hmin hgap hmargin
  have hla : d / 16 ≤ ((afterTaboo B R W hl hr).leftAccess.card : ℝ) := by
    have hh := survivorAccess_lower W R.leftAccess
    change d / 16 ≤ (survivorAccess W R.leftAccess).card
    linarith
  have hra : d / 16 ≤ ((afterTaboo B R W hl hr).rightAccess.card : ℝ) := by
    have hh := survivorAccess_lower W R.rightAccess
    change d / 16 ≤ (survivorAccess W R.rightAccess).card
    linarith
  have hb := (afterTaboo B R W hl hr).bulk_edge_bound D (by positivity : 0 < d / 16) hla hra huv
  convert hb using 1
  · rfl
  · change 512 * (D.length : ℝ) / d ^ 2 = 2 * (D.length : ℝ) / (d / 16 * (d / 16))
    ring

end StarWindowTaboo
