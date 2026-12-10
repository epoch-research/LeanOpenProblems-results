import Submission.Rooted10
import Submission.Kernel11

/-! # The edge bound obtained by removing one leaf from the forbidden tree -/

open SimpleGraph Finset
open scoped BigOperators
namespace Erdos548.RankTree10

noncomputable def rankKernel (W : Type*) [DecidableEq W] : LossKernel W where
  loss := Kernel11.h
  anti := Kernel11.h_mono
  zero := Kernel11.h_true_of _ _
  one := Kernel11.h_false_of _ _
  subadd := fun _ _ _ h => Kernel11.h_subadd
    fun S hS A hA => h S hS A (S\A) hA sdiff_subset disjoint_sdiff
  pivotal := fun X {_} _ => Kernel11.sum_piv X _

/-- If the rooted tree with one leaf omitted fits before a reserved neighbor,
attach that neighbor as the missing leaf. -/
lemma extend_leaf {V W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {T : SimpleGraph V} {l p : V} (hlp : T.Adj l p) (hp : ∀ x, T.Adj l x → x = p)
    {u v : W} (huv : G.Adj u v) {S : Finset W} (hS : S ⊆ ground u v)
    (hf : Fits G (T.induce {l}ᶜ) ⟨p,hlp.ne.symm⟩ u S) : T.IsContained G := by
  classical
  obtain ⟨f, hr, hrest⟩ := hf
  have havoid (q : ↥({l}ᶜ : Set V)) : f q ≠ v := by
    by_cases e : q = ⟨p,hlp.ne.symm⟩
    · exact e ▸ hr ▸ huv.ne
    · exact (mem_erase.mp (hS (hrest q e))).1
  let F (x : V) := if h : x = l then v else f ⟨x,h⟩
  have hFinj : Function.Injective F := by
    intro x y hxy
    by_cases hx : x = l <;> by_cases hy : y = l
    · exact hx.trans hy.symm
    · exact (havoid ⟨y,hy⟩ (by simpa [F,hx,hy] using hxy.symm)).elim
    · exact (havoid ⟨x,hx⟩ (by simpa [F,hx,hy] using hxy)).elim
    · exact congrArg Subtype.val (f.injective (by simpa [F,hx,hy] using hxy))
  have hFadj {x y : V} (hxy : T.Adj x y) : G.Adj (F x) (F y) := by
    by_cases hx : x = l
    · subst x; obtain rfl := hp y hxy; simpa [F,hxy.ne.symm,hr] using huv.symm
    by_cases hy : y = l
    · subst y; obtain rfl := hp x hxy.symm; simpa [F,hx,hr] using huv
    simpa [F,hx,hy] using f.toHom.map_adj (show (T.induce {l}ᶜ).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
  exact ⟨⟨⟨F, hFadj⟩, hFinj⟩⟩

theorem conclusion (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  by_cases h0 : k = 0
  · subst k
    let f : Fin (0 + 1) ↪ Fin n := Fin.castLEEmb hk
    have hs (a b : Fin (0+1)) : a = b := Fin.ext (by omega)
    exact ⟨⟨⟨f, fun {x y} h => (h.ne (hs x y)).elim⟩,f.injective⟩⟩
  have : Nontrivial (Fin (k+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hLp, hp⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  let A : Set (Fin (k+1)) := {l}ᶜ
  let B := T.induce A
  let r : A := ⟨p,hLp.ne.symm⟩
  have hb : B.IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl,hT.isAcyclic.induce _⟩
  let L := rankKernel (Fin n)
  have h := rooted_bound L G B hb r
  by_contra hn
  have hbad {u v : Fin n} (huv : G.Adj u v) : L.loss (ground u v) (Fits G B r u) = 1 := by
    apply L.one
    intro S hS hf
    exact hn (extend_leaf hLp hp huv hS hf)
  have hs (u : Fin n) : (∑ v ∈ G.neighborFinset u, L.loss (ground u v) (Fits G B r u)) = (G.degree u : ℚ) := by
    rw [sum_congr rfl (fun v hv => hbad ((G.mem_neighborFinset u v).mp hv))]; simp
  have hedges : localMass L G (Fits G B r) = 2 * (G.edgeSet.ncard : ℚ) := by
    unfold localMass
    rw [sum_congr rfl (fun u _ => hs u), ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges,
      Nat.cast_mul, Nat.cast_ofNat, Set.ncard_eq_toFinset_card']
    rfl
  have hcard : Fintype.card A = k := by
    change Fintype.card {x : Fin (k+1) // ¬x ∈ ({l} : Set (Fin (k+1)))} = k
    rw [Fintype.card_subtype_compl]
    simp
  rw [hedges,hcard,Fintype.card_fin] at h
  linarith

end Erdos548.RankTree10
