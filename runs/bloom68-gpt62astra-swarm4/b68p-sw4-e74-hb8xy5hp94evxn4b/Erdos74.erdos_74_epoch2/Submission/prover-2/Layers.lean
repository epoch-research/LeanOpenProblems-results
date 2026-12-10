import Submission.Balls

/-!
# A four-coloring from sparse short odd-walk covers

For each scale `i`, keep the endpoints of the edges used up to that scale, and
put their radius-`i` neighborhood into the first `i+1` layers. Each layer alone
is close to the centers, but does not meet the centers from the preceding
scale. It is therefore bipartite by the short-walk bound. Edges between layers
can only jump by one, so two alternating pairs of colors suffice.
-/

open SimpleGraph

namespace Erdos74.Negative

def radius (i : ℕ) : ℕ :=
  2 * ((2 * (i + 2)^2) * (2 * (i + 1) + 1) + (i + 1)) + 1

private lemma colorable_of_layers {V : Type*} (G : SimpleGraph V) (idx : V → ℕ)
    (hs : ∀ {u v}, G.Adj u v → idx u ≤ idx v + 1)
    (hc : ∀ i, (G.induce {v : V | idx v = i}).Colorable 2) : G.Colorable 4 := by
  classical
  let c : ℕ → V → Fin 2 := fun i x =>
    if hx : idx x = i then (hc i).some ⟨x, hx⟩ else 0
  have hgood (i : ℕ) (u v : V) (hu : idx u = i) (hv : idx v = i) (huv : G.Adj u v) :
      c i u ≠ c i v := by
    simpa only [c, dif_pos hu, dif_pos hv] using
      ((hc i).some.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv)
  let d : V → Fin 2 × Fin 2 := fun x =>
    (⟨idx x % 2, Nat.mod_lt _ (by decide)⟩, c (idx x) x)
  have hvalid {u v : V} (huv : G.Adj u v) : d u ≠ d v := by
    intro he
    have hpar : idx u % 2 = idx v % 2 := congrArg (fun z : Fin 2 × Fin 2 => z.1.val) he
    have h1 := hs huv
    have h2 := hs huv.symm
    have hsame : idx u = idx v := by omega
    have hcol : c (idx u) u = c (idx v) v := congrArg Prod.snd he
    exact hgood (idx v) u v hsame rfl huv (hsame ▸ hcol)
  have C : G.Coloring (Fin 2 × Fin 2) := Coloring.mk d hvalid
  simpa using C.colorable

/-- Sparse covers, at all scales, of the short odd closed walks force bounded chromatic number. -/
theorem colorable_of_short {V : Type*} (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ v (p : (G.deleteEdges (E : Set (Sym2 V))).Walk v v),
        p.length ≤ radius i → Even p.length) : G.Colorable 4 := by
  classical
  choose E hcard hshort using h
  -- The vertex centers at a scale include all earlier endpoints as well.
  let U (j : ℕ) := (E j).biUnion Sym2.toFinset
  let W (i : ℕ) := (Finset.range (i+1)).biUnion U
  have hend {i j : ℕ} (hji : j ≤ i) (u v : V) (he : s(u,v) ∈ E j) : u ∈ W i := by
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr ?_⟩
    exact ⟨_, he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩
  have hmono (i : ℕ) : W i ⊆ W (i+1) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hjx⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr
      (lt_trans (Finset.mem_range.mp hj) (Nat.lt_succ_self _)), hjx⟩
  have hW (i : ℕ) : (W i).card ≤ 2 * (i + 1)^2 := calc
    (W i).card ≤ (Finset.range (i+1)).card * (2 * (i+1)) := by
      apply Finset.card_biUnion_le_card_mul
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hU : (U j).card ≤ (E j).card * 2 := by
        apply Finset.card_biUnion_le_card_mul
        intro e _
        rw [Sym2.card_toFinset]
        split <;> decide
      have := hcard j
      omega
    _ = 2 * (i+1)^2 := by rw [Finset.card_range]; ring
  -- The accumulated sets, and the jump bound across an edge.
  let S (i : ℕ) : Set V := {v | ∃ w ∈ W i, ∃ p : G.Walk v w, p.length ≤ i}
  have hcenter {i : ℕ} {v : V} (hw : v ∈ W i) : v ∈ S i :=
    ⟨v, hw, .nil, Nat.zero_le _⟩
  have hstep {i : ℕ} {u v : V} (huv : G.Adj u v) (hu : u ∈ S i) : v ∈ S (i+1) := by
    rcases hu with ⟨w, hw, p, hp⟩
    exact ⟨w, hmono i hw, .cons huv.symm p, by simpa only [Walk.length_cons] using Nat.succ_le_succ hp⟩
  have he0 : E 0 = ∅ := Finset.card_eq_zero.mp (by have := hcard 0; omega)
  have hW0 : W 0 = ∅ := by simp [W, U, he0]
  have hS0 (x : V) : x ∉ S 0 := by
    rintro ⟨w, hw, _⟩
    simp [hW0] at hw
  -- Give points outside all accumulated sets index zero.
  let idx (x : V) : ℕ := if hx : ∃ i, x ∈ S i then Nat.find hx else 0
  have hh {x : V} (hx : ∃ i, x ∈ S i) : x ∈ S (idx x) := by
    simpa only [idx, dif_pos hx] using Nat.find_spec hx
  have hmin {x : V} {i : ℕ} (hx : x ∈ S i) : idx x ≤ i := by
    have hex : ∃ j, x ∈ S j := ⟨i, hx⟩
    simpa only [idx, dif_pos hex] using Nat.find_min' hex hx
  have hzero {x : V} (hx : idx x = 0) (j : ℕ) : x ∉ S j := by
    intro hj
    exact hS0 x (hx ▸ hh ⟨j, hj⟩)
  have hor {x : V} : idx x = 0 ∨ x ∈ S (idx x) := by
    by_cases hx : ∃ i, x ∈ S i
    · exact Or.inr (hh hx)
    · exact Or.inl (by simp [idx, hx])
  apply colorable_of_layers G idx
  · intro u v huv
    rcases hor (x := u) with heq | hu
    · simp [heq]
    rcases hor (x := v) with heq | hv
    · exact (hzero heq _ (hstep huv hu)).elim
    · exact hmin (hstep huv.symm hv)
  -- The zero layer is untouched by every edge set. Every closed walk there
  -- is short at some scale (its own length suffices).
  intro i
  cases i with
  | zero =>
    apply two_colorable_iff_forall_loop_even.mpr
    intro x p
    let j := p.length
    let f : G.induce {v : V | idx v = 0} →g G.deleteEdges (E j : Set (Sym2 V)) := {
      toFun := Subtype.val
      map_rel' := by
        intro a b hab
        apply deleteEdges_adj.mpr
        refine ⟨hab, ?_⟩
        intro he
        exact hzero a.2 j (hcenter (hend (le_refl j) a.val b.val he))
    }
    have hr : p.length ≤ radius j := by unfold radius; dsimp only [j]; omega
    have := hshort j (f x) (p.map f) (by simpa using hr)
    simpa using this
  | succ i =>
    apply layer_bipartite G _ (W (i+1)) (E i) (i+1) (radius i) (hshort i)
    · unfold radius
      have hcard' : (W (i+1)).card ≤ 2 * (i+2)^2 := hW (i+1)
      gcongr
    · intro x hx
      change idx x = i+1 at hx
      rcases hor (x := x) with h0 | hhit
      · omega
      · exact hx ▸ hhit
    · exact hend (Nat.le_succ i)
    · intro u hu v _ _ he
      change idx u = i+1 at hu
      have := hmin (hcenter (hend (le_refl i) u v he))
      omega

end Erdos74.Negative
