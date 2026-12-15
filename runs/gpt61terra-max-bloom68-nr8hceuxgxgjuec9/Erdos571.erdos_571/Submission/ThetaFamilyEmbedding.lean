import Submission.ThetaFamilyPath

/-!
# Containment criterion for theta graphs

For positive `p`, containing `θ_{k,p}` is *equivalent* to having `p`
injective length-`k` paths with the same distinct endpoints and disjoint
interiors.  These are non-induced copies; extra edges in the host are
allowed.  The reverse implication is an actual graph copy, not a bound on
labelled paths that can overlap.
-/

open SimpleGraph
open scoped Classical

namespace E571ThetaFamily

/-- A family of ordinary `k`-edge path maps, sharing exactly the two
endpoints and otherwise pairwise disjoint.  The final condition also makes
each individual map injective. -/
def DisjointPathFamily {V : Type*} (G : SimpleGraph V) (k p : ℕ) : Prop :=
  ∃ f : Fin p → Fin (k+1) → V,
    (∀ i u v, (SimpleGraph.pathGraph (k+1)).Adj u v → G.Adj (f i u) (f i v)) ∧
    (∀ i j u, (u.val = 0 ∨ u.val = k) → f i u = f j u) ∧
    (∀ i j u v, f i u = f j v →
      u = v ∧ ((u.val = 0 ∨ u.val = k) ∨ i = j))

/-- From the common-endpoint/disjoint-interior data one obtains an actual
injective, adjacency-preserving copy of the full theta graph. -/
theorem theta_contained_of_disjointPaths {V : Type*} (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hpaths : DisjointPathFamily G k p) : (theta k hk p).IsContained G := by
  classical
  obtain ⟨f, hadj, hends, hcollision⟩ := hpaths
  let witness (x : ThetaVertex k p) : ∃ i u, thread k hk p i u = x :=
    theta_vertices_covered k hk p hp x
  let idx (x : ThetaVertex k p) : Fin p := Classical.choose (witness x)
  let pos (x : ThetaVertex k p) : Fin (k+1) := Classical.choose (Classical.choose_spec (witness x))
  have hchosen (x : ThetaVertex k p) : thread k hk p (idx x) (pos x) = x :=
    Classical.choose_spec (Classical.choose_spec (witness x))
  let F : ThetaVertex k p → V := fun x => f (idx x) (pos x)
  have hF (i : Fin p) (u : Fin (k+1)) : F (thread k hk p i u) = f i u := by
    dsimp only [F]
    have h := (thread_eq_iff k hk p _ _ _ _).mp (hchosen (thread k hk p i u))
    obtain ⟨hpos, hcase⟩ := h
    rw [hpos]
    rcases hcase with hend | hi
    · exact hends _ _ _ (by simpa only [hpos] using hend)
    · rw [hi]
  have hfinj : Function.Injective F := by
    intro x y hxy
    have hxy' : f (idx x) (pos x) = f (idx y) (pos y) := hxy
    have h := (thread_eq_iff k hk p _ _ _ _).mpr (hcollision _ _ _ _ hxy')
    exact (hchosen x).symm.trans (h.trans (hchosen y))
  refine ⟨⟨⟨F, ?_⟩, hfinj⟩⟩
  intro x y hxy
  obtain ⟨i, u, v, huv, rfl, rfl⟩ := (theta_adj_iff k hk p x y).mp hxy
  rw [hF, hF]
  exact hadj i u v huv

/-- Conversely, an actual theta copy supplies the whole disjoint family. -/
theorem disjointPaths_of_theta_contained {V : Type*} (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hcopy : (theta k hk p).IsContained G) :
    DisjointPathFamily G k p := by
  obtain ⟨g⟩ := hcopy
  refine ⟨fun i u => g (thread k hk p i u), ?_, ?_, ?_⟩
  · intro i u v huv
    apply g.toHom.map_adj
    exact (theta_adj_iff k hk p _ _).mpr ⟨i, u, v, huv, rfl, rfl⟩
  · intro i j u hend
    apply congrArg g
    exact (thread_eq_iff k hk p i j u u).mpr ⟨rfl, Or.inl hend⟩
  · intro i j u v huv
    exact (thread_eq_iff k hk p i j u v).mp (g.injective huv)

/-- The exact graph-theoretic meaning of forbidding the positive theta power. -/
theorem theta_contained_iff_disjointPaths {V : Type*} (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    (theta k hk p).IsContained G ↔ DisjointPathFamily G k p :=
  ⟨disjointPaths_of_theta_contained G k hk p,
    theta_contained_of_disjointPaths G k hk p hp⟩

/-- A useful length-three embedding criterion in ordinary vertex notation.
Every internal vertex is different from both endpoints, and the two indexed
internal sequences have no repetitions or mutual intersections. -/
theorem theta_three_of_disjoint_sequences {V : Type*} (G : SimpleGraph V)
    (p : ℕ) (hp : 0 < p) (x y : V) (a b : Fin p → V)
    (hxy : x ≠ y) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j)
    (hax : ∀ i, a i ≠ x) (hay : ∀ i, a i ≠ y)
    (hbx : ∀ i, b i ≠ x) (hby : ∀ i, b i ≠ y)
    (hxa : ∀ i, G.Adj x (a i)) (hab' : ∀ i, G.Adj (a i) (b i))
    (hby' : ∀ i, G.Adj (b i) y) : (theta 3 (by decide) p).IsContained G := by
  apply theta_contained_of_disjointPaths G 3 (by decide) p hp
  refine ⟨fun i => ![x, a i, b i, y], ?_, ?_, ?_⟩
  · intro i u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [SimpleGraph.pathGraph_adj] <;>
      first | exact (hxa i).symm | exact (hab' i).symm | exact (hby' i).symm
  · intro i j u hend
    fin_cases u <;> simp_all
  · intro i j u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [ha.eq_iff, hb.eq_iff, hxy, hxy.symm, hab, hax, hay, hbx, hby,
        Ne.symm (hab i j), Ne.symm (hab j i), Ne.symm (hax i), Ne.symm (hax j),
        Ne.symm (hay i), Ne.symm (hay j), Ne.symm (hbx i), Ne.symm (hbx j),
        Ne.symm (hby i), Ne.symm (hby j)]

end E571ThetaFamily
