import FormalConjecturesUtil
import Submission.RowFinal
import Submission.StageFive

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
  classical
  obtain ⟨θ, ι, fork⟩ := RowFinal.exists_rowFork
  let J := θ.ToType
  let I := ι.ToType
  obtain ⟨i, _⟩ := fork (fun _ _ _ _ => 0)
  let _ : Inhabited I := ⟨i⟩
  obtain ⟨K,hK,hm⟩ := Mask.exists_alphabet I (Five.Profile I J)
  let _ : Inhabited K := Classical.inhabited_of_nonempty hK
  obtain ⟨H⟩ := Jacobi.host J (Five.Mask I K) (Five.Cl J I K)
  have impossible (c : H.V → H.V → ℕ)
      (a : ∀ v w p : H.V, H.G.Adj v w → H.G.Adj v p → H.G.Adj w p →
        c v w = c v p → c v p = c w p → False) : False := by
    obtain ⟨D,ok⟩ := Five.frames H c hm
    obtain ⟨d,skew⟩ := Five.skew H.G H.level c D ok H.noSame a
    obtain ⟨i,j,k,x,y,z,hij,hjk,hxy,hyz,e₁,e₂⟩ := fork d
    exact skew i j k x y z hij hjk hxy hyz e₁ e₂
  have hinf : Infinite H.V := by
    apply not_finite_iff_infinite.mp
    intro hf
    obtain ⟨m,hinj⟩ := exists_injective_nat H.V
    exact impossible (fun _ w => m w) (fun _ _ _ _ _ h e _ => h.ne (hinj e))
  refine ⟨H.V,hinf,H.G,H.free4,?_⟩
  rintro ⟨G',ht,hG⟩
  let c (v w : H.V) : ℕ := if h : ∃ n, (G' n).Adj v w then h.choose else 0
  have hc {v w : H.V} (h : H.G.Adj v w) : (G' (c v w)).Adj v w := by
    rw [hG] at h
    have he := iSup_adj.mp h
    simpa only [c,dif_pos he] using he.choose_spec
  apply impossible c
  intro v w p hvw hvp hwp e₁ e₂
  apply ht (c v w) {v, w, p}
  refine is3Clique_triple_iff.mpr ⟨hc hvw, ?_, ?_⟩
  · rw [e₁]; exact hc hvp
  · rw [e₁,e₂]; exact hc hwp

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
