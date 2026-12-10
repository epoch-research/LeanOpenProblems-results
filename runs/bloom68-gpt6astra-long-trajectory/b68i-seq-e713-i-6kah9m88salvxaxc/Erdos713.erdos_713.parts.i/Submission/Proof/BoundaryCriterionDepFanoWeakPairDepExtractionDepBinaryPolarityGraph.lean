import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepBinaryPolarityFano
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepBinaryPolarityH2
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Ordinary loopless orthogonal polarity graphs

Adjacency is inequality of normalized projective points AND orthogonality.
The H2 proof starts from an ordinary injective graph homomorphism.  Its two
restrictions supply both shore-injectivity hypotheses of the Fano lemma;
there is no bipartite-double-cover inference.
-/

namespace BinaryPolarity

open Matrix SimpleGraph

variable (K : Type*) [Field K]

/-- The ordinary orthogonal polarity graph, with all loops removed. -/
def polarity : SimpleGraph (Point K) where
  Adj p q := p ≠ q ∧ vec p ⬝ᵥ vec q = 0
  symm.symm _ _ h := ⟨h.1.symm, by simpa only [dotProduct_comm] using h.2⟩
  loopless.irrefl p h := h.1 rfl

instance polarity_decidable [DecidableEq K] : DecidableRel (polarity K).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

lemma polarity_adj_iff (p q : Point K) :
    (polarity K).Adj p q ↔ p ≠ q ∧ vec p ⬝ᵥ vec q = 0 := Iff.rfl

lemma polarity_loopless (p : Point K) : ¬ (polarity K).Adj p p :=
  fun h => h.1 rfl

/-- Any two different vertices have at most one common neighbor. -/
lemma polarity_common_neighbor_unique {p q x y : Point K} (hpq : p ≠ q)
    (hpx : (polarity K).Adj p x) (hqx : (polarity K).Adj q x)
    (hpy : (polarity K).Adj p y) (hqy : (polarity K).Adj q y) : x = y :=
  common_orthogonal_unique hpq hpx.2 hqx.2 hpy.2 hqy.2

/-- No ordinary (not necessarily induced) copy of the four-cycle exists. -/
lemma polarity_C4_free : (cycleGraph 4).Free (polarity K) := by
  rintro ⟨f⟩
  have h : f 1 = f 3 := polarity_common_neighbor_unique K
    (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 1))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 3))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3))
  exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h)

/-- No ordinary injective copy of H2 exists in characteristic two. -/
lemma polarity_H2_free [CharP K 2] : H2.Free (polarity K) := by
  rintro ⟨f⟩
  let p : Fin 7 → Point K := fun i => f (Fin.castLE (by decide) i)
  let l : Fin 8 → Point K := fun i => f (Fin.natAdd 7 i)
  have hp : Function.Injective p := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun k : Fin 15 => k.val) (f.injective hij)
  have hl : Function.Injective l := by
    intro i j hij
    apply Fin.ext
    have h := congrArg Fin.val (f.injective hij)
    change 7 + i.val = 7 + j.val at h
    omega
  have hinc (i j : Fin 15) (h : H2.Adj i j) : vec (f i) ⬝ᵥ vec (f j) = 0 :=
    (f.toHom.map_adj h).2
  apply no_fano_configuration p l hp hl
  all_goals
    dsimp [p, l]
    repeat' apply And.intro
    all_goals exact hinc _ _ (by decide)

end BinaryPolarity
