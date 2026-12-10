import FormalConjecturesUtil
import Submission.Construction21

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

/-- Lift the two-comb witness to any vertex universe, with infinitely many
copies of every vertex. -/
private theorem liftWitness.{u} : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ¬ IsCountableUnionOfTriangleFree G := by
  classical
  obtain ⟨V,G,h4,hcol⟩ := Main21.example_exists
  obtain ⟨x₀,-⟩ := hcol (fun _ _ ↦ 0)
  let W := ULift.{u} (ℕ × V)
  let proj (w : W) := w.down.2
  let emb (x : V) : W := ⟨(0,x)⟩
  let U := SimpleGraph.comap proj G
  have hi : Infinite W := Infinite.of_injective (fun n : ℕ ↦ (⟨(n,x₀)⟩ : W))
    (fun _ _ h ↦ congrArg (fun w : W ↦ w.down.1) h)
  refine ⟨W,hi,U,?_,?_⟩
  · intro t ht
    obtain ⟨a,b,c,d,hn₁,hn₂,hn₃,hn₄,hn₅,hn₆,rfl⟩ := Finset.card_eq_four.mp ht.card_eq
    have hFour (x y z w : W) : U.Adj x y → U.Adj x z → U.Adj x w → U.Adj y z → U.Adj y w →
        U.Adj z w → False := h4 (proj x) (proj y) (proj z) (proj w)
    rcases ht with ⟨hc,-⟩
    apply hFour a b c d <;> apply hc <;> simp_all
  · rintro ⟨H,htri,hU⟩
    let col (a b : V) := sInf {n : ℕ | (H n).Adj (emb a) (emb b)}
    have hmem {a b : V} (hab : G.Adj a b) : (H (col a b)).Adj (emb a) (emb b) := by
      apply Nat.sInf_mem (s := {n : ℕ | (H n).Adj (emb a) (emb b)})
      apply iSup_adj.mp
      rw [← hU]
      exact hab
    obtain ⟨x,y,z,hxy,hxz,hyz,h₁,h₂⟩ := hcol col
    apply htri (col x y) {emb x, emb y, emb z}
    apply is3Clique_triple_iff.mpr
    exact ⟨hmem hxy,h₁ ▸ hmem hxz,h₂ ▸ hmem hyz⟩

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
  exact liftWitness

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
