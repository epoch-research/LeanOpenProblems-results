import Submission.Cover
import Submission.P9ShellColor
import Submission.P15Fault
import Submission.Layers

/-! # Coloring using bipartite shells
Take at each scale all earlier endpoints of the global exceptional edge sets, then grow the
region of earlier endpoints by one more step at each scale. All edges wholly within a shell
avoid the exceptional edges for that scale, and the shell is covered by small-radius balls.
The radius has not changed after deleting the exceptional edges: any covering walk affected
by a deletion can simply be truncated, since the new end is also a center. -/
namespace E74
open SimpleGraph

def shellL (i : ℕ) : ℕ := i + coverBound (i+1) (2*(i+2)^2)

theorem colorable_of_sparse_scales {V : Type*} (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ W : Finset V, W.card ≤ shellL i → ∃ c : V → Bool, ∀ ⦃x y : V⦄,
      x ∈ W → y ∈ W → (G.deleteEdges (E : Set _)).Adj x y → c x ≠ c y) : G.Colorable 4 := by
  classical
  choose E hE hsmall using h
  let T := fun i => endpoints (E i)
  let C := prefixCenters T
  let U (i : ℕ) : Set V := {x | ∃ t ∈ C i, ∃ p : G.Walk x t, p.length ≤ i}
  have hTc (j : ℕ) : (T j).card ≤ 2*j := (card_endpoints_le _).trans (Nat.mul_le_mul_left _ (hE j))
  have hC (i : ℕ) : (C i).card ≤ 2*(i+1)^2 := prefixCenters_card T hTc i
  have hinside {i : ℕ} {v : V} (hv : v ∈ T i) : v ∈ U i :=
    ⟨v, subset_prefixCenters T le_rfl hv, .nil, Nat.zero_le _⟩
  have delete_ok {i : ℕ} {x y : V} (hx : x ∉ U i) (hxy : G.Adj x y) :
      (G.deleteEdges (E i : Set _)).Adj x y :=
    deleteEdges_adj.mpr ⟨hxy, fun he => hx (hinside (endpoints_left he))⟩
  apply layers_colorable U
  · rintro i j hij v ⟨t, ht, p, hp⟩
    exact ⟨t, prefixCenters_mono T hij ht, p, hp.trans hij⟩
  · rintro i x y ⟨t, ht, p, hp⟩ hxy
    exact ⟨t, prefixCenters_mono T (Nat.le_succ _) ht, .cons hxy.symm p,
      Nat.succ_le_succ hp⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨t, ht, _, _⟩
    obtain ⟨i, hi, hi'⟩ := (mem_prefixCenters_iff T).mp ht
    have he0 : i = 0 := by omega
    subst i
    have hc0 : (T 0).card = 0 := by simpa using hTc 0
    simp [Finset.card_eq_zero.mp hc0] at hi'
  · intro i
    have hcov (x : V) (hx : x ∈ U (i+1) \ U i) :
        ∃ t ∈ C (i+1), ∃ p : (G.deleteEdges (E i : Set _)).Walk x t, p.length ≤ i+1 := by
      obtain ⟨t, ht, p, hp⟩ := hx.1
      obtain ⟨z, hz, q, hq⟩ := lastFault (E i) (C (i+1)) ht p hp
      exact ⟨z, hz.elim id (fun hz => subset_prefixCenters T (Nat.le_succ i) hz), q, hq⟩
    have bound : coverBound (i+1) (C (i+1)).card ≤ shellL i := by
      unfold shellL
      refine le_trans ?_ (Nat.le_add_left _ _)
      unfold coverBound
      gcongr <;> first | decide | exact hC (i+1)
    obtain ⟨c, hc⟩ := coverColor (G.deleteEdges (E i : Set _)) _ _ (i+1) hcov
      (fun W hW => by obtain ⟨c, hc⟩ := hsmall i W (hW.trans bound); exact ⟨c, fun _ hx _ hy hxy => hc hx hy hxy⟩)
    exact ⟨c, fun x y hx hy hxy => hc x hx y hy (delete_ok hx.2 hxy)⟩
  · intro W
    obtain ⟨c, hc⟩ := hsmall W.card W (Nat.le_add_right W.card _)
    exact ⟨W.card, c, fun _ _ hx hy hxn _ hxy => hc hx hy (delete_ok hxn hxy)⟩
end E74
