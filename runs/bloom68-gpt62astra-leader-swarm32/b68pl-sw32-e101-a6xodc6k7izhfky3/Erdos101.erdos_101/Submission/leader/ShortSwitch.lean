import FormalConjecturesUtil

/-! ShortSwitch. -/

namespace Erdos101.ShortSwitch
open SimpleGraph Finset
open scoped BigOperators Classical
variable {V : Type*} [Fintype V]

noncomputable def neighbors (G : SimpleGraph V) (a : V) : Finset V := univ.filter (G.Adj a)

theorem short_dist (G : SimpleGraph V) (k L : ℕ) (hk : k>0) (hn : Fintype.card V ≤ L*k)
    (hd : ∀ u, k ≤ (neighbors G u).card) (a b : V) : G.dist a b < 3*L := by
  classical
  by_contra! h
  have hL : 0 < L := by
    let : Nonempty V := ⟨a⟩
    have := Fintype.card_pos (α := V)
    by_contra! hh; rw [Nat.eq_zero_of_le_zero hh,zero_mul] at hn; omega
  have hr : G.Reachable a b := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  let site (j : Fin (L+1)) := p.getVert (3*j.val)
  have ds (j : Fin (L+1)) : G.dist a (site j) = 3*j.val := by
    have hs := G.length_eq_dist_of_subwalk hp (p.isSubwalk_take (3*j.val))
    rw [p.take_length,inf_eq_left.mpr (by omega : 3*j.val ≤ p.length)] at hs; exact hs.symm
  have disj : (↑(univ : Finset (Fin (L+1))) : Set (Fin (L+1))).PairwiseDisjoint (fun j ↦ neighbors G (site j)) := by
    intro i _ j _ hij; apply Finset.disjoint_left.mpr; intro z hz he
    have hi := ((mem_filter.mp hz).2 : G.Adj (site i) z).diff_dist_adj (u := a)
    have hj := ((mem_filter.mp he).2 : G.Adj (site j) z).diff_dist_adj (u := a)
    rw [ds i] at hi; rw [ds j] at hj
    exact hij (Fin.ext (by omega))
  have hu := card_biUnion disj
  have hw : (L+1)*k ≤ Fintype.card V := calc
    _ = ∑ _j : Fin (L+1), k := by simp
    _ ≤ ∑ j : Fin (L+1), (neighbors G (site j)).card := sum_le_sum fun _ _ ↦ hd _
    _ = _ := hu.symm
    _ ≤ _ := card_le_univ _
  rw [Nat.add_mul,one_mul] at hw; omega

structure Error (V A : Type*) [Group A] where
  eval : V → A → V → ℕ
  one : ∀ v, eval v 1 v = 0
  inverse : ∀ u v g, eval v g⁻¹ u = eval u g v
  tri : ∀ u v w g h, eval u (g*h) w ≤ eval u g v + eval v h w

variable {A : Type*} [Group A]

omit [Fintype V] in
lemma path_gain (G : SimpleGraph V) (err : Error V A) (s : ℕ)
    (step : ∀ u v, G.Adj u v → ∃ g, err.eval u g v ≤ s) {u v : V} (p : G.Walk u v) :
    ∃ g, err.eval u g v ≤ p.length*s := by
  induction p with
  | nil => exact ⟨1, by simp [err.one]⟩
  | @cons u v w h p ih =>
    obtain ⟨g,hg⟩ := step u v h; obtain ⟨g',hg'⟩ := ih
    refine ⟨g*g', (err.tri u v w g g').trans ?_⟩
    rw [Walk.length_cons,Nat.add_mul,one_mul]; omega

theorem switch (G : SimpleGraph V) (k L s : ℕ) (hk : k>0) (hn : Fintype.card V ≤ L*k)
    (hd : ∀ u, k ≤ (neighbors G u).card) (err : Error V A)
    (step : ∀ u v, G.Adj u v → ∃ g, err.eval u g v ≤ s) :
    ∃ sc : V → A, ∀ u v, G.Reachable u v → ∀ g, err.eval u g v ≤ s →
      let r := (G.connectedComponentMk u).out
      err.eval r (sc u * g * (sc v)⁻¹) r ≤ (6*L+1)*s := by
  classical
  let rt := fun t ↦ (G.connectedComponentMk t).out
  have hr t : G.Reachable (rt t) t := ConnectedComponent.exact (G.connectedComponentMk t).out_eq
  have hsc t : ∃ g, err.eval (rt t) g t ≤ (3*L)*s := by
    obtain ⟨p,hp⟩ := (hr t).exists_walk_length_eq_dist
    obtain ⟨g,hg⟩ := path_gain G err s step p
    refine ⟨g,hg.trans (Nat.mul_le_mul_right _ ?_)⟩
    exact hp.le.trans (short_dist G k L hk hn hd _ _).le
  choose sc hsc using hsc
  refine ⟨sc,?_⟩; intro u v reach g h; change err.eval (rt u) (sc u * g * (sc v)⁻¹) (rt u) ≤ _
  have he : rt v=rt u := congrArg Quot.out (ConnectedComponent.sound reach.symm)
  have hq : err.eval v (sc v)⁻¹ (rt u) ≤ (3*L)*s := by rw [←he,err.inverse]; exact hsc v
  calc
    _ ≤ err.eval (rt u) (sc u*g) v + err.eval v (sc v)⁻¹ (rt u) := err.tri ..
    _ ≤ (err.eval (rt u) (sc u) u + err.eval u g v) + (3*L)*s := Nat.add_le_add (err.tri ..) hq
    _ ≤ ((3*L)*s+s)+(3*L)*s := by gcongr; exact hsc u
    _ = _ := by ring

end Erdos101.ShortSwitch
