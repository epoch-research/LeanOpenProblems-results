import Submission.Routing.Pool

/-! Read the successive ports on an unhit primary walk. Each gap is a legal
hop because every primary edge meets `D`. -/

noncomputable section
open SimpleGraph Finset ErdosGallaiPathPartition
namespace EG.Routing.Pool
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Finset V} {m : ℕ}
    {T : Classes G A m} (P : Pool T)

private lemma walk_reach {x y : V} (w : G.Walk x y)
    (hed : ∀ e ∈ w.edges, Hits T.D e ∧ e ∉ P.H) (hx : x ∈ T.D) (hy : y ∈ T.D) :
    P.Q.Reachable (color T x hx) (color T y hy) := by
  classical
  cases w with
  | nil => exact .rfl
  | @cons _ b _ hab tail =>
    have he₁ := (hed s(x,b) (by simp)).2
    have ht (e) (he : e ∈ tail.edges) := hed e (List.mem_cons_of_mem _ he)
    by_cases hb : b ∈ T.D
    · have step := P.reachable_of_miss (t := ⟨x,b,none⟩)
          ⟨port_color T x hx,port_color T b hb,hab⟩ (by simpa [Hop.edges] using he₁)
      exact step.trans (walk_reach tail ht hb hy)
    · cases tail with
      | nil => exact (hb hy).elim
      | @cons _ k _ hbk rest =>
        obtain ⟨⟨z,hz,hze⟩,he₂⟩ := ht s(b,k) (by simp)
        have hk : k ∈ T.D := by
          obtain rfl | rfl := Sym2.mem_iff.mp hze
          · exact (hb hz).elim
          · exact hz
        have step := P.reachable_of_miss (t := ⟨x,k,some b⟩)
          ⟨port_color T x hx,port_color T k hk,hb,hab,hbk⟩ (by simp [Hop.edges, he₁, he₂])
        exact step.trans (walk_reach rest (fun e he => ht e (List.mem_cons_of_mem _ he)) hk hy)
termination_by w.length
decreasing_by all_goals simp_all [Walk.length]

open Classical in
lemma primary_reach (p : PathPiece G) (hp : PathE p ⊆ OutE G T.D P.S \ P.H)
    {x y : V} (hxp : x ∈ p.walk.support) (hyp : y ∈ p.walk.support) (hx : x ∈ T.D) (hy : y ∈ T.D) :
    P.Q.Reachable (color T x hx) (color T y hy) := by
  -- Going back to the start and forward again avoids imposing any order on x,y.
  let w := (p.walk.takeUntil x hxp).reverse.append (p.walk.takeUntil y hyp)
  apply P.walk_reach w _ hx hy
  intro e he
  have he' : e ∈ p.walk.edges := by
    simp only [w, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he
    exact he.elim (fun h => p.walk.edges_takeUntil_subset_edges hxp h)
      (fun h => p.walk.edges_takeUntil_subset_edges hyp h)
  obtain ⟨hO,hH⟩ := mem_sdiff.mp (hp (List.mem_toFinset.mpr he'))
  exact ⟨(mem_filter.mp hO).2.1,hH⟩

end EG.Routing.Pool
