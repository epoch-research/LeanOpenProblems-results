import Submission.Basic
import Submission.Random

/-! # Fixing uniformly good edge slices

Use the finite coloring result on the **subtype** of the routing set `Q`, then map
its edges back. In particular the full ambient vertex type need not be finite.
-/

namespace EG.Routing
noncomputable section
open Finset
open EG.Random (clusterNb clusterEmb cutOn_cluster_iff map_cluster_univ density sample logOrder)
open ElementaryBucketSampling (CutOn)
variable {V : Type*} [DecidableEq V]

/-- Choose `m` edge-disjoint slices, all valid for the same routing set. This choice
is independent of the demand list. Edges outside `Q` do not enter the construction. -/
theorem exists_cut_slices (E : Edges V) (Q : Finset V) {n m : ℕ} {α t : ℝ}
    (hn : 2 ≤ n) (hQn : Q.card ≤ n) (hm : 0 < m) (hcount : m < (2*n)^20) (hα1 : α ≤ 1)
    (hsize : 672 * logOrder n * m ≤ t) (hcut : Cut E Q α t) :
    ∃ C : Fin m → Edges V, (∀ j, C j ⊆ E) ∧ (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ j, Cut (C j) Q α (t/(2*(m:ℝ))) := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  let e : Sym2 Q ↪ Sym2 V := (clusterEmb Q).sym2Map
  let A := univ.filter fun z : Sym2 Q => e z ∈ E
  have hNb : nb A univ = clusterNb E Q := by
    funext x; ext y; simp [nb,A,Random.clusterNb,e,Random.clusterEmb]
  have hA : Cut A univ α t := by
    change CutOn (nb A univ) _ _ _
    rw [hNb]; apply (cutOn_cluster_iff E Q univ α t).mpr
    simpa only [map_cluster_univ] using hcut
  let P (i : Fin m) (ω : Sym2 Q → Fin m) := Cut (sample A {i} ω) univ α (t/(2*(m:ℝ)))
  have hprob (i : Fin m) : Random.prob (fun ω => ¬ P i ω) ≤ Random.failBound n := by
    have hd : 672 * logOrder n ≤ density {i} * t := by
      rw [Random.density_singleton,one_div,inv_mul_eq_div]; exact (le_div_iff₀ hmR).mpr hsize
    have he : density {i} * t / 2 = t/(2*(m:ℝ)) := by
      rw [Random.density_singleton]; field_simp
    simpa only [P,he] using Random.prob_not_edgeCut_le A univ {i} hn
      (by simpa using hQn) hα1 hd hA
  obtain ⟨ω,hω⟩ := Random.exists_all_of_card_lt_budget univ P hn (by simpa using hcount) (fun i _ => hprob i)
  let B (i : Fin m) := sample A {i} ω
  refine ⟨fun i => (B i).map e, ?_, ?_, ?_⟩
  · intro i z hz; obtain ⟨w,hw,hew⟩ := mem_map.mp hz; rw [← hew]
    exact (mem_filter.mp (Random.mem_sample.mp hw).1).2
  · intro i j hij; apply (disjoint_map e).mpr
    apply disjoint_left.mpr; intro z hi hj
    exact hij ((mem_singleton.mp (Random.mem_sample.mp hi).2).symm.trans
      (mem_singleton.mp (Random.mem_sample.mp hj).2))
  · intro i
    have hN : clusterNb ((B i).map e) Q = nb (B i) univ := by
      funext x; ext y; simp only [Random.clusterNb,nb,mem_filter,mem_univ,true_and]
      change e s(x,y) ∈ (B i).map e ↔ s(x,y) ∈ B i
      exact mem_map' e
    have hB : CutOn (clusterNb ((B i).map e) Q) univ α (t/(2*(m:ℝ))) := by
      rw [hN]; exact hω i (mem_univ _)
    simpa only [map_cluster_univ] using (cutOn_cluster_iff _ _ _ _ _).mp hB

end
end EG.Routing
