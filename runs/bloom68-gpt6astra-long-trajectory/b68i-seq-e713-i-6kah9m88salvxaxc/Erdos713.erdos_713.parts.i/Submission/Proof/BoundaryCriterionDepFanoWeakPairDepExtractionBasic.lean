import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepBinaryPolarityH2
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Ordinary graph primitives for filtered-frame extraction

`UniqueCommon` is at most one common neighbor. Every use as a codegree-one
condition below supplies an incident witness separately; no global C4-free
hypothesis is imposed. `H2` is the exact 15-vertex graph from the verified copy.
-/
noncomputable section
namespace FanoExtraction
attribute [local instance] Classical.propDecidable
open BinaryPolarity

variable {V : Type*} (G : SimpleGraph V)

/-- At most one common neighbor, without requiring a global codegree bound. -/
def UniqueCommon (x y : V) : Prop :=
  ∀ ⦃p q : V⦄, G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q

lemma UniqueCommon.symm {x y : V} (h : UniqueCommon G x y) :
    UniqueCommon G y x := by
  intro p q hp hq hp' hq'
  exact h hq hp hq' hp'

/-- Exact codegree-one, including its witness. -/
def CodegreeOne (x y : V) : Prop :=
  (∃ p, G.Adj x p ∧ G.Adj y p) ∧ UniqueCommon G x y

lemma codegreeOne_iff_card [Fintype V] (x y : V) :
    CodegreeOne G x y ↔ Fintype.card {p // G.Adj x p ∧ G.Adj y p} = 1 := by
  classical
  rw [Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨⟨p, hxp, hyp⟩, h⟩
    refine ⟨⟨p, hxp, hyp⟩, ?_⟩
    intro q
    apply Subtype.ext
    exact h q.property.1 q.property.2 hxp hyp
  · rintro ⟨p, hp⟩
    refine ⟨⟨p, p.property⟩, ?_⟩
    intro q r hq hq' hr hr'
    have h := (hp ⟨q, hq, hq'⟩).trans (hp ⟨r, hr, hr'⟩).symm
    exact congrArg Subtype.val h

/-- The unordered regular-pair list is stored once with the smaller index first. -/
def regularPairs : Finset (Fin 15 × Fin 15) :=
  {(0,1), (0,3), (1,3),
   (7,8), (7,9), (7,10), (7,11), (7,12), (7,13), (7,14),
   (0,2), (0,4), (0,5), (0,6),
   (1,2), (1,4), (1,5), (1,6),
   (2,3), (3,4), (3,5), (3,6),
   (8,9), (8,12), (9,12), (8,11), (8,13), (11,13),
   (9,10), (10,14), (9,14), (10,11), (10,12), (11,12)}

def RegularPair (i j : Fin 15) : Prop :=
  (i,j) ∈ regularPairs ∨ (j,i) ∈ regularPairs

instance : DecidableRel RegularPair := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

lemma regularPairs_card : regularPairs.card = 34 := by decide

lemma regularPair_distinct_same_shore :
    ∀ i j, RegularPair i j → i ≠ j ∧ (i.val < 7 ↔ j.val < 7) := by decide

/-- A shore-injective H2 lift into the double cover, represented by its ordinary
projection. All required edges and all 34 local uniqueness constraints are data
proved for the graph-extracted rectangles, not assumptions about a chart. -/
structure IsRegular (f : Fin 15 → V) : Prop where
  map_adj : ∀ i j, H2.Adj i j → G.Adj (f i) (f j)
  point_inj : ∀ i j, i.val < 7 → j.val < 7 → f i = f j → i = j
  line_inj : ∀ i j, 7 ≤ i.val → 7 ≤ j.val → f i = f j → i = j
  unique : ∀ i j, RegularPair i j → UniqueCommon G (f i) (f j)

abbrev RegularLift := {f : Fin 15 → V // IsRegular G f}

/-- Merge a possible nonincident line label into its point label. -/
def merge (p l i : Fin 15) : Fin 15 := if i = l then p else i

lemma map_merge {f : Fin 15 → V} {p l : Fin 15} (h : f p = f l) (i : Fin 15) :
    f (merge p l i) = f i := by
  by_cases hi : i = l
  · simpa [merge, hi] using h
  · simp [merge, hi]

/-- Adjacency inherited from the original H2 after this one identification.
Extra identifications in a host are permitted. -/
def MergedAdj (p l i j : Fin 15) : Prop :=
  ∃ a b, H2.Adj a b ∧ merge p l a = merge p l i ∧ merge p l b = merge p l j

instance (p l : Fin 15) : DecidableRel (MergedAdj p l) := by
  unfold MergedAdj
  infer_instance

lemma IsRegular.map_merged {f : Fin 15 → V} (hf : IsRegular G f)
    {p l i j : Fin 15} (hc : f p = f l) (h : MergedAdj p l i j) :
    G.Adj (f i) (f j) := by
  obtain ⟨a,b,hab,ha,hb⟩ := h
  have ea : f a = f i := (map_merge hc a).symm.trans
    ((congrArg f ha).trans (map_merge hc i))
  have eb : f b = f j := (map_merge hc b).symm.trans
    ((congrArg f hb).trans (map_merge hc j))
  simpa only [ea, eb] using hf.map_adj a b hab

/-- Kernel-checked recovery rule used in every U-step of the 34 certificates.
The pair is the ORIGINAL same-shore pair, not its possibly mixed-looking image. -/
lemma recover {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    {p l x y z : Fin 15} (hfc : f p = f l) (hgc : g p = g l)
    (hxy : RegularPair x y) (hxz : MergedAdj p l x z) (hyz : MergedAdj p l y z)
    (hx : f (merge p l x) = g (merge p l x))
    (hy : f (merge p l y) = g (merge p l y)) : f z = g z := by
  have ex : f x = g x := by simpa only [map_merge hfc, map_merge hgc] using hx
  have ey : f y = g y := by simpa only [map_merge hfc, map_merge hgc] using hy
  apply hf.unique x y hxy (hf.map_merged G hfc hxz) (hf.map_merged G hfc hyz)
  · rw [ex]; exact hg.map_merged G hgc hxz
  · rw [ey]; exact hg.map_merged G hgc hyz

end FanoExtraction
