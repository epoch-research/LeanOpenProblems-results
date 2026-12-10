import Submission.Layers
import Submission.Endpoints
import Submission.Cover

/-! # Four-coloring by shells of low bipartization cost -/
namespace E74

open SimpleGraph

def shellL (i : ℕ) := i + coverBound (i+1) (2*(i+2)^2)

theorem colorable_of_sparse_scales {V : Type*} (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧ ∀ W : Finset V, W.card ≤ shellL i →
      ∃ c : V → Bool, ∀ ⦃x y⦄, x ∈ W → y ∈ W → (G.deleteEdges (E : Set _)).Adj x y → c x ≠ c y) :
    G.Colorable 4 := by
  classical
  choose E hE hW using h
  let D (i : ℕ) := endpoints (E i)
  have hD (i : ℕ) : (D i).card ≤ 2*i := (card_endpoints_le _).trans (Nat.mul_le_mul_left _ (hE i))
  let T := prefixCenters D
  let U (i : ℕ) : Set V := {x | ∃ t ∈ T i, ∃ p : G.Walk x t, p.length ≤ i}
  have hbase : U 0 = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨t, ht, -⟩
    obtain ⟨j, hj, hd⟩ := (mem_prefixCenters_iff D).mp ht
    have hz : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    have : (D 0).card = 0 := Nat.eq_zero_of_le_zero (by simpa using hD 0)
    simp [Finset.card_eq_zero.mp this] at hd
  have hpad : ∀ {i x y}, x ∈ U i → G.Adj x y → y ∈ U (i+1) := by
    rintro i x y ⟨t, ht, p, hp⟩ ha
    exact ⟨_, prefixCenters_mono D (Nat.le_succ _) ht, .cons ha.symm p, Nat.succ_le_succ hp⟩
  have hkill {i x y} (he : s(x,y) ∈ E i) : x ∈ U i := by
    exact ⟨x, subset_prefixCenters D (le_refl _) (endpoints_left he), .nil, Nat.zero_le _⟩
  have hshell (i : ℕ) : ∃ c : V → Bool, ∀ ⦃x y⦄,
      x ∈ U (i+1) \ U i → y ∈ U (i+1) \ U i → G.Adj x y → c x ≠ c y := by
    let H := G.deleteEdges (E i : Set _)
    let S := U (i+1) \ U i
    have hcov : ∀ x ∈ S, ∃ t ∈ T (i+1), ∃ p : H.Walk x t, p.length ≤ i+1 := by
      intro x hx
      obtain ⟨t, ht, p, hp⟩ := hx.1
      obtain ⟨z, hz, q, hq⟩ := fault_prefix (E i) p
      refine ⟨z, ?_, q, hq.trans hp⟩
      rcases hz with rfl | hz
      · exact ht
      · exact subset_prefixCenters D (Nat.le_succ _) hz
    have hL : coverBound (i+1) (T (i+1)).card ≤ shellL i := by
      refine le_trans ?_ (Nat.le_add_left _ _)
      dsimp only [coverBound]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (prefixCenters_card D hD (i+1)))
    obtain ⟨c, hc⟩ := coverColor H S (T (i+1)) (i+1) hcov <| by
      intro W hw
      obtain ⟨c, hc⟩ := hW i W (hw.trans hL)
      exact ⟨c, fun _ hx _ hy => hc hx hy⟩
    exact ⟨c, fun _ _ hx hy hxy => hc _ hx _ hy (deleteEdges_adj.mpr ⟨hxy, fun he => hx.2 (hkill he)⟩)⟩
  -- Even vertices lying in no shell must be colored. Restrict to edges between such vertices.
  let out (x : V) := ∀ i, x ∉ U i
  let K : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ out x ∧ out y
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hh : Nonempty (K.Coloring Bool) := by
    apply nonempty_hom_of_forall_finite_subgraph_hom
    intro A hA
    let W := hA.toFinset
    let i := W.card
    have hw : W.card ≤ shellL i := Nat.le_add_right _ _
    let c := (hW i W hw).choose
    refine SimpleGraph.Coloring.mk (fun v : A.verts => c v.val) ?_
    intro x y hxy
    have hk := A.adj_sub hxy
    exact (hW i W hw).choose_spec (hA.mem_toFinset.mpr x.2) (hA.mem_toFinset.mpr y.2)
      (deleteEdges_adj.mpr ⟨hk.1, fun he => hk.2.1 i (hkill he)⟩)
  exact layerPalette G U (@hpad) hbase hshell (hh.some : V → Bool)
    (fun _ _ hx hy hxy => hh.some.valid ⟨hxy, hx, hy⟩)

end E74
