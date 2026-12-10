import Submission.Cover
import Submission.Fault
import Submission.Glue

/-! # The sparse-scale shell criterion for four-colorability -/
open SimpleGraph
namespace E74

/-- Test size at scale `i`: covers both a prescribed `i`-vertex subgraph and a
bounded-colorability test for the regions reached from the cumulative deleted edges. -/
def shellL (i : ℕ) := max i (coverBound (i+1) (2*(i+2)^2))

theorem colorable_of_sparse_scales {V : Type*} (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ W : Finset V, W.card ≤ shellL i → ∃ c : V → Bool, ∀ ⦃x y : V⦄,
        x ∈ W → y ∈ W → (G.deleteEdges (E : Set _)).Adj x y → c x ≠ c y) : G.Colorable 4 := by
  classical
  choose E hE hg using h
  let T (i : ℕ) := (Finset.range (i+1)).biUnion (fun j => endpoints (E j))
  have ht {i j : ℕ} (hij : i ≤ j) : endpoints (E i) ⊆ T j := fun v hv =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), hv⟩
  have hmono : Monotone T := by
    intro i j hij v hv
    obtain ⟨k,hk,hv⟩ := Finset.mem_biUnion.1 hv
    exact ht (Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hij) hv
  have htcard (i : ℕ) : (T i).card ≤ 2*(i+1)^2 := by
    calc
      (T i).card ≤ (Finset.range (i+1)).card * (2*i) :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun j hj =>
          (card_endpoints_le _).trans (Nat.mul_le_mul_left _ ((hE j).trans (by simpa [Nat.lt_succ_iff] using hj))))
      _ ≤ 2*(i+1)^2 := by simp; nlinarith
  let U (i : ℕ) : Set V := {x | ∃ t ∈ T i, ∃ p : G.Walk x t, p.length ≤ i}
  have hide {i : ℕ} {x y : V} (he : s(x,y) ∈ E i) : x ∈ U i :=
    ⟨x, ht le_rfl (endpoints_left he), .nil, by simp⟩
  apply layers_colorable U
  · intro i j hij x hx
    rcases hx with ⟨t,ht',p,hp⟩
    exact ⟨t,hmono hij ht',p,hp.trans hij⟩
  · intro i x y hx hxy
    rcases hx with ⟨t,ht',p,hp⟩
    exact ⟨t,hmono (Nat.le_succ _) ht', .cons hxy.symm p, Nat.succ_le_succ hp⟩
  · apply Set.eq_empty_iff_forall_notMem.2
    rintro x ⟨t,ht',p,hp⟩
    have hE0 := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (hE 0))
    simp [T, hE0] at ht'
  · intro i
    let H := G.deleteEdges (↑(E i) : Set _)
    have hcov : ∀ x ∈ U (i+1), ∃ t ∈ T (i+1), ∃ p : H.Walk x t, p.length ≤ i+1 := by
      rintro x ⟨t,ht',p,hp⟩
      obtain ⟨z, (hz|hz), q, hq⟩ := lastFault (E i) (T (i+1)) ht' p hp
      · exact ⟨z,hz,q,hq⟩
      · exact ⟨z,ht (Nat.le_succ i) hz,q,hq⟩
    have cb : coverBound (i+1) (T (i+1)).card ≤ shellL i := by
      apply le_trans _ (le_max_right _ _)
      unfold coverBound
      gcongr <;> first | exact htcard _ | decide
    obtain ⟨c,hc⟩ := coverColor H (U (i+1)) (T (i+1)) (i+1) hcov (by
      intro W hW
      rcases hg i W (hW.trans cb) with ⟨c,hc⟩
      exact ⟨c, fun _ hx _ hy => hc hx hy⟩)
    exact ⟨c, fun _ _ hx hy hxy => hc _ hx.1 _ hy.1
      (deleteEdges_adj.2 ⟨hxy,fun he => hx.2 (hide he)⟩)⟩
  · intro W
    obtain ⟨c,hc⟩ := hg W.card W (le_max_left _ _)
    exact ⟨W.card,c,fun _ _ hx hy hxo _ hxy => hc hx hy
      (deleteEdges_adj.2 ⟨hxy, fun he => hxo (hide he)⟩)⟩

end E74
