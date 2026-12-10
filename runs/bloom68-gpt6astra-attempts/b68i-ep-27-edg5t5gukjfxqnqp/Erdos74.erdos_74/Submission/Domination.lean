import FormalConjecturesUtil

/-! # Finite witnesses for bipartiteness under bounded-radius domination -/

namespace E74

open SimpleGraph

universe u

/-- A finite witness bound for graphs dominated at distance `r` by `s` centers. -/
def domBound (r s : ℕ) : ℕ := s + (2 * r + 2) * 2 ^ s

theorem domBound_mono {r r' s s' : ℕ} (hr : r ≤ r') (hs : s ≤ s') :
    domBound r s ≤ domBound r' s' := by
  unfold domBound
  exact Nat.add_le_add hs
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hs))

theorem domBound_monotone (r : ℕ) : Monotone (domBound r) :=
  fun _ _ hs => domBound_mono le_rfl hs

private theorem coloring_walk_eval {A : Type u} {H : SimpleGraph A}
    (d : H.Coloring Bool) {a b : A} (p : H.Walk a b) :
    d b = if Even p.length then d a else !(d a) := by
  classical
  have he := d.even_length_iff_congr p
  by_cases h : Even p.length
  · rw [if_pos h]
    exact (Bool.eq_iff_iff.mpr (he.mp h)).symm
  · rw [if_neg h]
    have hne : d a ≠ d b := fun hEq => h (he.mpr (Bool.eq_iff_iff.mp hEq))
    cases ha : d a <;> cases hb : d b <;> simp_all

private theorem induced_coloring_walk_eval {V : Type u} {G : SimpleGraph V}
    {T : Set V} (d : (G.induce T).Coloring Bool) {a b : V}
    (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ T) :
    d ⟨b, hp b p.end_mem_support⟩ =
      if Even p.length then d ⟨a, hp a p.start_mem_support⟩
      else !(d ⟨a, hp a p.start_mem_support⟩) := by
  classical
  have hlen : (p.induce T hp).length = p.length := by
    simpa using ((p.induce T hp).length_map (SimpleGraph.Embedding.induce T).toHom).symm
  simpa only [hlen] using coloring_walk_eval d (p.induce T hp)

/-- If every vertex has a walk of length at most `r` from one of finitely many centers,
then bipartiteness can be tested on induced subgraphs of size at most `domBound r S.card`.
No finiteness assumption on the whole vertex type is needed. -/
theorem dominated_bipartite {V : Type u} (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (hdom : ∀ v, ∃ s ∈ S, ∃ p : G.Walk s v, p.length ≤ r)
    (hsmall : ∀ T : Finset V, T.card ≤ domBound r S.card →
      (G.induce (T : Set V)).IsBipartite) : G.IsBipartite := by
  classical
  choose root hroot p hp using hdom
  let col (b : ↥S → Bool) (v : V) : Bool :=
    if Even (p v).length then b ⟨root v, hroot v⟩ else !(b ⟨root v, hroot v⟩)
  by_contra hnot
  have hbad (b : ↥S → Bool) : ∃ x y, G.Adj x y ∧ col b x = col b y := by
    by_contra! h
    apply hnot
    let c : G.Coloring Bool := .mk (col b) (fun {x y} hxy => h x y hxy)
    simpa using c.colorable
  choose x y hxy heq using hbad
  let pieces (b : ↥S → Bool) : Finset V :=
    (p (x b)).support.toFinset ∪ (p (y b)).support.toFinset
  let W : Finset V := S ∪ Finset.univ.biUnion pieces
  have hpcard (v : V) : (p v).support.toFinset.card ≤ r + 1 := by
    calc
      (p v).support.toFinset.card ≤ (p v).support.length := List.toFinset_card_le _
      _ = (p v).length + 1 := (p v).length_support
      _ ≤ r + 1 := Nat.add_le_add_right (hp v) 1
  have hpieces (b : ↥S → Bool) : (pieces b).card ≤ 2 * r + 2 := by
    calc
      (pieces b).card ≤ (p (x b)).support.toFinset.card +
          (p (y b)).support.toFinset.card := Finset.card_union_le _ _
      _ ≤ (r + 1) + (r + 1) := Nat.add_le_add (hpcard _) (hpcard _)
      _ = 2 * r + 2 := by omega
  have hW : W.card ≤ domBound r S.card := by
    calc
      W.card ≤ S.card + (Finset.univ.biUnion pieces).card := Finset.card_union_le _ _
      _ ≤ S.card + ∑ b : ↥S → Bool, (pieces b).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ S.card + ∑ _b : ↥S → Bool, (2 * r + 2) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun b _ => hpieces b) _
      _ = domBound r S.card := by simp [domBound, Nat.mul_comm]
  have hS (s : V) (hs : s ∈ S) : s ∈ W := Finset.mem_union_left _ hs
  have hx (b : ↥S → Bool) (v : V) (hv : v ∈ (p (x b)).support) : v ∈ W := by
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_left _ (List.mem_toFinset.mpr hv)⟩
  have hy (b : ↥S → Bool) (v : V) (hv : v ∈ (p (y b)).support) : v ∈ W := by
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (List.mem_toFinset.mpr hv)⟩
  let d : (G.induce (W : Set V)).Coloring Bool := (hsmall W hW).toColoring (by decide)
  let b : ↥S → Bool := fun s => d ⟨s, hS s s.property⟩
  have hcx : col b (x b) = d ⟨x b, hx b _ (p (x b)).end_mem_support⟩ := by
    exact (induced_coloring_walk_eval d (p (x b)) (hx b)).symm
  have hcy : col b (y b) = d ⟨y b, hy b _ (p (y b)).end_mem_support⟩ := by
    exact (induced_coloring_walk_eval d (p (y b)) (hy b)).symm
  have hadj : (G.induce (W : Set V)).Adj
      ⟨x b, hx b _ (p (x b)).end_mem_support⟩
      ⟨y b, hy b _ (p (y b)).end_mem_support⟩ := hxy b
  exact d.valid hadj (hcx.symm.trans ((heq b).trans hcy))

end E74
