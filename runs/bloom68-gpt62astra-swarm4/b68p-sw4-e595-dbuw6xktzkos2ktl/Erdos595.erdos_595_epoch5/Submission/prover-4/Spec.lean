import FormalConjecturesUtil
import Submission.Finish

/-!
# Erdős Problem 595

*References:*
- [erdosproblems.com/595](https://www.erdosproblems.com/595)
- [Er87] Erdős, Paul, Problems and results on set systems and hypergraphs. Extremal problems
  for finite sets (Visegrád, 1991), Bolyai Soc. Math. Stud. (1994), 217-227.
- [Fo70] Folkman, Jon, Graphs with monochromatic complete subgraphs in every edge coloring.
  SIAM J. Appl. Math. (1970), 19:340-345.
- [NeRo75] Nešetřil, Jaroslav and Rödl, Vojtěch, Type theory of partition problems of graphs.
  Recent advances in graph theory (Proc. Second Czechoslovak Sympos., Prague, 1974),
  Academia, Prague (1975), 405-412.
-/

open SimpleGraph Set

namespace Erdos595

def IsCountableUnionOfTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i

universe u

private theorem liftArrow {V : Type} [Infinite V] (G : SimpleGraph V) (h₄ : G.CliqueFree 4)
    (h : ∀ c : Sym2 V → ℕ, ∃ a b d, G.Adj a b ∧ G.Adj a d ∧ G.Adj b d ∧
      c s(a,b) = c s(a,d) ∧ c s(a,b) = c s(b,d)) :
    ∃ (W : Type u) (_ : Infinite W) (K : SimpleGraph W),
      K.CliqueFree 4 ∧ ¬ IsCountableUnionOfTriangleFree K := by
  classical
  let e : ULift.{u} V ≃ V := Equiv.ulift
  refine ⟨ULift.{u} V, inferInstance, G.comap e, h₄.comap (Iso.comap e G).isContained, ?_⟩
  rintro ⟨H, hH, heq⟩
  let T (i : ℕ) := (H i).comap e.symm
  have hT (i : ℕ) : (T i).CliqueFree 3 := (hH i).comap (Iso.comap e.symm _).isContained
  have ha {a b : V} (hab : G.Adj a b) : ∃ i, (T i).Adj a b := by
    have hh : (G.comap e).Adj (e.symm a) (e.symm b) := by simpa using hab
    rw [heq, SimpleGraph.iSup_adj] at hh
    exact hh
  let c (s : Sym2 V) : ℕ := if hc : ∃ i, s ∈ (T i).edgeSet then hc.choose else 0
  have hc {a b : V} (hab : G.Adj a b) : (T (c s(a,b))).Adj a b := by
    have hh : ∃ i, s(a,b) ∈ (T i).edgeSet := ha hab
    exact (show s(a,b) ∈ (T (c s(a,b))).edgeSet by simpa only [c, dif_pos hh] using hh.choose_spec)
  obtain ⟨a,b,d,hab,had,hbd,h₁,h₂⟩ := h c
  exact hT (c s(a,b)) _ (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨hc hab, h₁ ▸ hc had, h₂ ▸ hc hbd⟩)

/-
## Main open problem
-/

/--
**Erdős Problem 595 (\$250)**: Is there an infinite graph $G$ which contains no $K_4$ and is
not the union of countably many triangle-free graphs?

A problem of Erdős and Hajnal [Er87].
-/
theorem erdos_595 : 
    ∃ (V : Type*) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬IsCountableUnionOfTriangleFree G := by
  obtain ⟨V, hV, G, h₄, hRamsey⟩ := EZ595.finish
  exact liftArrow G h₄ hRamsey

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
