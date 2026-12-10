import Submission.Proof.BoundaryCriterionDepFanoWeakPairIsolation
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionFinite

/-! Finite encoding tools. Multiple pairs are ordered, and their chosen common
neighbors are counted with the full codegree weight Z, not merely M. -/
noncomputable section
namespace BoundaryCriterionDepFanoWeakPair
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

abbrev MultiplePair := {p : Pair V // 2 ≤ codegree G p.val.1 p.val.2}
abbrev ExceptionalPair := {p : Pair V // codegree G p.val.1 p.val.2 ≠ 1}
abbrev MultipleWitness := Σ p : MultiplePair G, {z // G.Adj p.val.val.1 z ∧ G.Adj p.val.val.2 z}

lemma multipleWitness_card : Fintype.card (MultipleWitness G) = Z G := (Z_eq_card G).symm

lemma exceptionalPair_card_le : Fintype.card (ExceptionalPair G) ≤ U G + M G := by
  have hm := Fintype.card_subtype_mono (fun p : Pair V => codegree G p.val.1 p.val.2 ≠ 1)
    (fun p : Pair V => codegree G p.val.1 p.val.2 = 0 ∨ 2 ≤ codegree G p.val.1 p.val.2)
    (fun _ h => by omega)
  have ho := Fintype.card_subtype_or (fun p : Pair V => codegree G p.val.1 p.val.2 = 0)
    (fun p : Pair V => 2 ≤ codegree G p.val.1 p.val.2)
  rw [← U_eq_card,← M_eq_card] at ho
  exact hm.trans ho

def neighborLabels {D : ℕ} (hd : ∀ v, G.degree v ≤ D) (v : V) :
    {w // G.Adj v w} ↪ Fin D :=
  FanoExtraction.embedFin _ (by
    change Fintype.card (G.neighborSet v) ≤ D
    rw [SimpleGraph.card_neighborSet_eq_degree]
    exact hd v)

lemma neighborLabels_inj {D : ℕ} (hd : ∀ v, G.degree v ≤ D)
    {x y p q : V} (hxy : x = y) (hp : G.Adj x p) (hq : G.Adj y q)
    (he : neighborLabels G hd x ⟨p,hp⟩ = neighborLabels G hd y ⟨q,hq⟩) : p = q :=
  FanoExtraction.neighbor_encoding_inj G (neighborLabels G hd) hxy hp hq he

/-- General one-neighbor charge based on an ordered multiple pair and its actual
common neighbor. The injectivity premise is only a finite encoding rule. -/
lemma multiple_one_neighbor_bound {A : Type*} [Fintype A] {D : ℕ}
    (hd : ∀ v, G.degree v ≤ D) (x y z w : A → V)
    (hne : ∀ a, x a ≠ y a) (hm : ∀ a, 2 ≤ codegree G (x a) (y a))
    (hx : ∀ a, G.Adj (x a) (z a)) (hy : ∀ a, G.Adj (y a) (z a))
    (hw : ∀ a, G.Adj (z a) (w a))
    (hinj : ∀ a b, x a = x b → y a = y b → z a = z b → w a = w b → a = b) :
    Fintype.card A ≤ Z G * D := by
  let enc : A → MultipleWitness G × Fin D := fun a =>
    (⟨⟨⟨(x a,y a),hne a⟩,hm a⟩,z a,hx a,hy a⟩,
      neighborLabels G hd (z a) ⟨w a,hw a⟩)
  have hi : Function.Injective enc := by
    intro a b h
    have ex := congrArg (fun t : MultipleWitness G × Fin D => t.1.1.val.val.1) h
    have ey := congrArg (fun t : MultipleWitness G × Fin D => t.1.1.val.val.2) h
    have ez := congrArg (fun t : MultipleWitness G × Fin D => t.1.2.val) h
    have ew := neighborLabels_inj G hd ez (hw a) (hw b) (congrArg Prod.snd h)
    exact hinj a b ex ey ez ew
  simpa only [Fintype.card_prod,multipleWitness_card,Fintype.card_fin] using
    Fintype.card_le_of_injective enc hi

end BoundaryCriterionDepFanoWeakPair
