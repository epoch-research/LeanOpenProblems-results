import Submission.CountingGlue
import Submission.LeafBuild

/-! # Growing an arbitrary finite tree

The same final weight works with prefix orders from *every* root. To add a leaf,
use an old order starting at the leaf's parent. Join the new coordinate to that
order one prefix at a time. The supermodular mass bound preserves the loss bound
in both directions: one can append the new vertex last, or start the order there.
-/

open Finset Function SimpleGraph
namespace Erdos548.Count
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
variable {T : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]

lemma Cert.good {r s p} (a : Cert T G r s p) : Good T G s p := by
  cases a with
  | root => exact good_root _ _ _
  | snoc _ _ _ _ hg _ _ => exact hg

lemma Cert.root_mem {r s p} (a : Cert T G r s p) : r ∈ s := by
  induction a with
  | root => simp
  | snoc _ _ _ _ _ _ _ ih => exact mem_insert_of_mem ih

lemma Cert.bound {r s p} (a : Cert T G r s p) :
    mass {r} (rootW G r) - ((s.card:ℚ)-1)*oneLoss U V ≤ mass s p := by
  induction a with
  | root => simp
  | @snoc s p hc x hx q hg hcap hloss ih =>
    rw [card_insert_of_notMem hx]; push_cast; linarith

private theorem append_leaf (hK : CanCouple V) {r s p} (a : Cert T G r s p) (y : U)
    (hy : y ∉ s) (hu : ∀ z ∈ s, T.Adj y z → z = r) :
    ∃ W, Cert T G y (insert y s) W ∧ ExtendsAt y p W ∧
      mass s p - mass (insert y s) W ≤ oneLoss U V := by
  induction a with
  | root =>
    have hne : r ≠ y := fun e ↦ hy (e ▸ mem_singleton_self r)
    refine ⟨edgeW G r y,?_,root_extends G hne,edge_loss G hne⟩
    rw [Finset.pair_comm, edgeW_swap G r y]
    exact .snoc .root r (by simpa using hne) (edgeW G y r)
      (by simpa [Finset.pair_comm] using good_edge G T y r)
      (root_extends G hne.symm) (edge_loss G hne.symm)
  | @snoc s p a x hx q hq hr hloss ih =>
    have hy0 : y ∉ s := fun e ↦ hy (mem_insert_of_mem e)
    have hne : x ≠ y := fun e ↦ hy (e ▸ mem_insert_self x s)
    have hno : ¬T.Adj x y := fun e ↦ hx (hu x (mem_insert_self ..) e.symm ▸ a.root_mem)
    obtain ⟨p',ap',hp',hloss'⟩ := ih hy0 (fun z hz ↦ hu z (mem_insert_of_mem hz))
    obtain ⟨W,hW,hY,hX,hM⟩ := cell hK hx hy0 hne hno a.good hq ap'.good hr hp'
    rw [Finset.insert_comm x y] at hW hM
    refine ⟨W,?_,hY,by linarith⟩
    rw [Finset.insert_comm y x] at hW hM ⊢
    exact .snoc ap' x (by simp [hne,hx]) W hW hX (by linarith)

private theorem all_laws (hK : CanCouple V) (hT : T.IsTree) :
    ∃ p : Wt U V, ∀ r, Cert T G r univ p := by
  let P := fun s : Finset U ↦ ∃ p : Wt U V, ∀ r ∈ s, Cert T G r s p
  have p0 (u : U) : P {u} := by
    refine ⟨rootW G u,?_⟩; intro r hr; obtain rfl := mem_singleton.mp hr; exact .root
  have step (s) (x y : U) (hx : x ∈ s) (hy : y ∉ s) (_ : T.Adj y x)
      (hz : ∀ z ∈ s, T.Adj y z → z = x) (ps : P s) : P (insert y s) := by
    obtain ⟨p,hp⟩ := ps
    obtain ⟨W,hc,hY,hstep⟩ := append_leaf hK (hp x hx) y hy hz
    refine ⟨W,?_⟩; intro r hr
    obtain rfl | hr := mem_insert.mp hr
    · exact hc
    · exact .snoc (hp r hr) y hy W hc.good hY hstep
  obtain ⟨p,hp⟩ := tree_leaf_induction T hT P p0 step
  exact ⟨p, fun r ↦ hp r (mem_univ r)⟩

theorem contained (hK : CanCouple V) [Nonempty V] (hT : T.IsTree)
    (h : (Fintype.card U : ℚ) * Fintype.card V < 2 * G.edgeSet.ncard + 2 * Fintype.card V) :
    T.IsContained G := by
  classical
  let r : U := hT.connected.nonempty.some
  obtain ⟨p,hp⟩ := all_laws (G := G) hK hT
  have b := (hp r).bound
  rw [mass_rootW,card_univ] at b
  have Npos : (0:ℚ) < Fintype.card (U → V) := by exact_mod_cast Fintype.card_pos
  have hm : 0 < mass univ p := lt_of_lt_of_le (by
    unfold oneLoss; nlinarith only [mul_pos Npos (sub_pos.mpr h)]) b
  obtain ⟨f, hf⟩ : ∃ f, 0 < p f := by
    by_contra! hn
    have hc : ∑ f, p f ≤ 0 := sum_nonpos fun f _ ↦ hn f
    have : mass univ p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    exact hm.not_ge this
  have gg := (hp r).good
  exact ⟨(show T →g G from ⟨f, fun {a b} hab ↦ gg.hom f hf a (mem_univ _) b (mem_univ _) hab⟩).toCopy
    (fun {a b} e ↦ gg.inj f hf (by simp) (by simp) e)⟩

end Erdos548.Count
