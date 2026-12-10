import Submission.Basic

/-!
# Patching local switches into a four-coloring

The boundaries of nested regions with two-step neighborhood closure have a common
Boolean coloring. Starting with an actual global Boolean coloring, we then apply
local switches in descending order. The only monochromatic edges left at the end
cross one of these boundaries, so pairing the two Boolean colorings gives four colors.
-/

namespace Erdos74Proof

universe u
variable {V : Type u}

/-- The endpoints are on opposite sides of the region `S`. -/
def CrossesRegion (S : Set V) (v w : V) : Prop :=
  (v ∈ S ∧ w ∉ S) ∨ (w ∈ S ∧ v ∉ S)

lemma CrossesRegion.symm {S : Set V} {v w : V}
    (h : CrossesRegion S v w) : CrossesRegion S w v := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

lemma CrossesRegion.not_both_mem {S : Set V} {v w : V}
    (h : CrossesRegion S v w) (hv : v ∈ S) (hw : w ∈ S) : False := by
  rcases h with h | h
  · exact h.2 hw
  · exact h.2 hv

/-- An endpoint of a boundary edge and each of its neighbors lie in the next region. -/
lemma boundary_endpoint_and_neighbor_mem (G : SimpleGraph V) (U : ℕ → Set V)
    (hU : ∀ i, U i ⊆ U (i + 1))
    (hN₁ : ∀ i v, v ∈ U i → ∀ w, G.Adj v w → w ∈ U (i + 1))
    (hN₂ : ∀ i v, v ∈ U i → ∀ w x,
      G.Adj v w → G.Adj w x → x ∈ U (i + 1))
    {i : ℕ} {v w x : V} (hvw : G.Adj v w)
    (hc : CrossesRegion (U i) v w) (hvx : G.Adj v x) :
    v ∈ U (i + 1) ∧ x ∈ U (i + 1) := by
  rcases hc with ⟨hv, _⟩ | ⟨hw, _⟩
  · exact ⟨hU i hv, hN₁ i v hv x hvx⟩
  · exact ⟨hN₁ i w hw v hvw.symm, hN₂ i w hw v x hvw.symm hvx⟩

/-- A vertex cannot be incident to boundaries at two different indices. -/
lemma boundary_index_unique (G : SimpleGraph V) (U : ℕ → Set V)
    (hU : ∀ i, U i ⊆ U (i + 1))
    (hN₁ : ∀ i v, v ∈ U i → ∀ w, G.Adj v w → w ∈ U (i + 1))
    (hN₂ : ∀ i v, v ∈ U i → ∀ w x,
      G.Adj v w → G.Adj w x → x ∈ U (i + 1))
    {i j : ℕ} {v w x : V} (hvw : G.Adj v w) (hvx : G.Adj v x)
    (hi : CrossesRegion (U i) v w) (hj : CrossesRegion (U j) v x) : i = j := by
  have hmono : Monotone U := monotone_nat_of_le_succ hU
  have hsep : ∀ {a b : ℕ} {v w x : V}, a < b → G.Adj v w → G.Adj v x →
      CrossesRegion (U a) v w → ¬CrossesRegion (U b) v x := by
    intro a b v w x hab hvw hvx ha hb
    obtain ⟨hv, hx⟩ := boundary_endpoint_and_neighbor_mem G U hU hN₁ hN₂ hvw ha hvx
    exact hb.not_both_mem (hmono (Nat.succ_le_of_lt hab) hv)
      (hmono (Nat.succ_le_of_lt hab) hx)
  have hij : ¬i < j := fun h => hsep h hvw hvx hi hj
  have hji : ¬j < i := fun h => hsep h hvx hvw hj hi
  omega

/-- All edges crossing any of the regions have a single Boolean coloring.
Vertices incident to no boundary edge receive `false`. -/
theorem boundary_union_bipartite (G : SimpleGraph V) (U : ℕ → Set V)
    (hU : ∀ i, U i ⊆ U (i + 1))
    (hN₁ : ∀ i v, v ∈ U i → ∀ w, G.Adj v w → w ∈ U (i + 1))
    (hN₂ : ∀ i v, v ∈ U i → ∀ w x,
      G.Adj v w → G.Adj w x → x ∈ U (i + 1)) :
    ∃ b : V → Bool, ∀ i ⦃v w : V⦄,
      G.Adj v w → CrossesRegion (U i) v w → b v ≠ b w := by
  classical
  let b : V → Bool := fun v =>
    if h : ∃ i w, G.Adj v w ∧ CrossesRegion (U i) v w then
      decide (v ∈ U h.choose)
    else false
  have hb (i : ℕ) {v w : V} (ha : G.Adj v w) (hc : CrossesRegion (U i) v w) :
      b v = decide (v ∈ U i) := by
    have hi : ∃ j w, G.Adj v w ∧ CrossesRegion (U j) v w := ⟨i, w, ha, hc⟩
    dsimp only [b]
    rw [dif_pos hi]
    obtain ⟨x, hx, hcross⟩ := hi.choose_spec
    have heq : hi.choose = i := boundary_index_unique G U hU hN₁ hN₂ hx ha hcross hc
    rw [heq]
  refine ⟨b, ?_⟩
  intro i v w ha hc
  rw [hb i ha hc, hb i ha.symm hc.symm]
  rcases hc with ⟨hv, hw⟩ | ⟨hw, hv⟩ <;> simp [hv, hw]

/-- The local exactness and global support conditions maintained during descent.
At level `i`, all other monochromatic edges cross regions with indices in `(i, n]`. -/
structure PatchingInvariant (G : SimpleGraph V) (F : ℕ → Finset (V × V))
    (U : ℕ → Set V) (n i : ℕ) (c : V → Bool) : Prop where
  compatible : ∀ ⦃v w : V⦄, v ∈ U (i + 1) → w ∈ U (i + 1) → G.Adj v w →
    (c v = c w ↔ (v, w) ∈ F i)
  support : ∀ ⦃v w : V⦄, G.Adj v w → c v = c w →
    (v, w) ∈ F i ∨ ∃ k, i < k ∧ k ≤ n ∧ CrossesRegion (U k) v w

private lemma xor_eq_iff (a b p q : Bool) :
    Bool.xor a p = Bool.xor b q ↔ (a = b ↔ p = q) := by
  cases a <;> cases b <;> cases p <;> cases q <;> decide

/-- Apply one local switch to an actual global coloring, leaving it unchanged
outside `U (i + 1)`. Only edges crossing this region can acquire new errors. -/
lemma patching_step (G : SimpleGraph V) (F : ℕ → Finset (V × V))
    (U : ℕ → Set V) {n i : ℕ}
    (hF : ∀ e ∈ F (i + 1), e.1 ∈ U (i + 1) ∧ e.2 ∈ U (i + 1))
    (hU : U (i + 1) ⊆ U (i + 1 + 1)) (hi : i < n)
    {c p : V → Bool} (hc : PatchingInvariant G F U n (i + 1) c)
    (hp : SwitchOn G (U (i + 1)) (F (i + 1)) (F i) p) :
    ∃ d : V → Bool, PatchingInvariant G F U n i d := by
  classical
  let d : V → Bool := fun v =>
    if v ∈ U (i + 1) then Bool.xor (c v) (p v) else c v
  have hd : ∀ ⦃v w : V⦄, v ∈ U (i + 1) → w ∈ U (i + 1) → G.Adj v w →
      (d v = d w ↔ (v, w) ∈ F i) := by
    intro v w hv hw ha
    have hcc := hc.compatible (hU hv) (hU hw) ha
    have hpp := hp hv hw ha
    simp only [d, if_pos hv, if_pos hw]
    rw [xor_eq_iff, hcc, hpp]
    tauto
  refine ⟨d, ⟨hd, ?_⟩⟩
  intro v w ha hsame
  by_cases hv : v ∈ U (i + 1)
  · by_cases hw : w ∈ U (i + 1)
    · exact Or.inl ((hd hv hw ha).mp hsame)
    · exact Or.inr ⟨i + 1, Nat.lt_succ_self i, Nat.succ_le_of_lt hi, Or.inl ⟨hv, hw⟩⟩
  · by_cases hw : w ∈ U (i + 1)
    · exact Or.inr ⟨i + 1, Nat.lt_succ_self i, Nat.succ_le_of_lt hi, Or.inr ⟨hw, hv⟩⟩
    · have hsame_old : c v = c w := by
        simpa only [d, if_neg hv, if_neg hw] using hsame
      rcases hc.support ha hsame_old with he | ⟨k, hik, hkn, hcross⟩
      · exact (hv (hF (v, w) he).1).elim
      · exact Or.inr ⟨k, lt_trans (Nat.lt_succ_self i) hik, hkn, hcross⟩

/-- Descend from a globally compatible coloring at level `n` to any level `i ≤ n`.
No feasibility assumption for an abstract parity system is needed: each step
patches the global coloring produced by the preceding step. -/
theorem patching_descent (G : SimpleGraph V) (F : ℕ → Finset (V × V))
    (U : ℕ → Set V) (n : ℕ)
    (hF : ∀ i e, e ∈ F i → e.1 ∈ U i ∧ e.2 ∈ U i)
    (hU : ∀ i, U i ⊆ U (i + 1))
    (hswitch : ∀ i < n, ∃ p : V → Bool,
      SwitchOn G (U (i + 1)) (F (i + 1)) (F i) p)
    (hcompatible : CompatibleOn G (F n) Set.univ) {i : ℕ} (hi : i ≤ n) :
    ∃ c : V → Bool, PatchingInvariant G F U n i c := by
  refine Nat.decreasingInduction
    (motive := fun i _ => ∃ c : V → Bool, PatchingInvariant G F U n i c) ?_ ?_ hi
  · intro j hj ih
    obtain ⟨c, hc⟩ := ih
    obtain ⟨p, hp⟩ := hswitch j hj
    exact patching_step G F U (hF (j + 1)) (hU (j + 1)) hj hc hp
  · obtain ⟨c, hc⟩ := hcompatible
    refine ⟨c, ⟨?_, ?_⟩⟩
    · intro v w _ _ ha
      exact hc (Set.mem_univ v) (Set.mem_univ w) ha
    · intro v w ha heq
      exact Or.inl ((hc (Set.mem_univ v) (Set.mem_univ w) ha).mp heq)

/-- Abstract finite patching theorem: nested regions with one- and two-step
neighborhood closure, supported exceptional edges, and local switching potentials
turn a globally compatible final edge pattern into a proper four-coloring. -/
theorem finite_patching (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (F : ℕ → Finset (V × V)) (U : ℕ → Set V) (n : ℕ)
    (hF₀ : F 0 = ∅)
    (hF : ∀ i e, e ∈ F i → e.1 ∈ U i ∧ e.2 ∈ U i)
    (hU : ∀ i, U i ⊆ U (i + 1))
    (hN₁ : ∀ i v, v ∈ U i → ∀ w, G.Adj v w → w ∈ U (i + 1))
    (hN₂ : ∀ i v, v ∈ U i → ∀ w x,
      G.Adj v w → G.Adj w x → x ∈ U (i + 1))
    (hswitch : ∀ i < n, ∃ p : V → Bool,
      SwitchOn G (U (i + 1)) (F (i + 1)) (F i) p)
    (hcompatible : CompatibleOn G (F n) Set.univ) : G.Colorable 4 := by
  obtain ⟨c, hc⟩ := patching_descent G F U n hF hU hswitch hcompatible (Nat.zero_le n)
  obtain ⟨b, hb⟩ := boundary_union_bipartite G U hU hN₁ hN₂
  let C : G.Coloring (Bool × Bool) := SimpleGraph.Coloring.mk (fun v => (c v, b v)) (by
    intro v w ha heq
    have heqc : c v = c w := congrArg Prod.fst heq
    have heqb : b v = b w := congrArg Prod.snd heq
    rcases hc.support ha heqc with he | ⟨k, _, _, hcross⟩
    · simp [hF₀] at he
    · exact hb k ha hcross heqb)
  simpa using C.colorable

end Erdos74Proof
