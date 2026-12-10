import Submission.Base

/-!
# Bounded witnesses under a short path cover

If every vertex being tested is near a finite set of centers, two-coloring after a
fixed family of edge deletions is certified by a bounded set of vertices.  Treat the
endpoints of the deletions as extra centers.  The colors of the centers then dictate
the color at each vertex along its path to a center (truncate at the first deletion).
For each assignment on the centers we only retain two paths witnessing a violation.
-/

open SimpleGraph

namespace Erdos74Tools

variable {V : Type*}

private theorem restrictGood {G : SimpleGraph V} {A B : Finset V} {E : Finset (Sym2 V)}
    {b : V → Bool} (h : A ⊆ B) (hb : Good G B E b) : Good G A E b :=
  fun x hx y hy he hf => hb x (h hx) y (h hy) he hf

/-- A short path forces the color at its start in terms of a terminal color,
provided the coloring is good on the path's support. -/
private theorem colorPath [DecidableEq V] {G : SimpleGraph V} (C : Finset V)
    (E : Finset (Sym2 V)) {x a : V} (p : G.Walk x a) (ha : a ∈ C) :
    ∃ u ∈ (C ∪ E.biUnion Sym2.toFinset), ∃ f : Bool → Bool,
      ∀ b : V → Bool, Good G p.support.toFinset E b → b x = f (b u) := by
  induction p with
  | nil => exact ⟨_, Finset.mem_union_left _ ha, id, fun _ _ => rfl⟩
  | @cons x y a e p ih =>
    by_cases h : s(x,y) ∈ E
    · exact ⟨x, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, h, by simp⟩),
          id, fun _ _ => rfl⟩
    obtain ⟨u, hu, f, hforced⟩ := ih ha
    refine ⟨u, hu, fun c => !(f c), ?_⟩
    intro b hb
    have hp : p.support.toFinset ⊆ (Walk.cons e p).support.toFinset := by
      simp
    have heq := hforced b (restrictGood hp hb)
    have hx : x ∈ (Walk.cons e p).support.toFinset := by simp
    have hy : y ∈ (Walk.cons e p).support.toFinset := hp (by simp)
    have hxy := hb x hx y hy e h
    exact (Bool.eq_not_of_ne hxy).trans (congrArg Bool.not heq)

/-- A bounded obstruction to bipartiteness after a fixed set of edge deletions
inside a union of balls. -/
theorem shortWitness (G : SimpleGraph V) (X C : Finset V) (r : ℕ) (E : Finset (Sym2 V))
    (hd : ∀ x ∈ X, ∃ a ∈ C, ∃ p : G.Walk x a, p.length ≤ r ∧ ∀ z ∈ p.support, z ∈ X)
    (hn : ¬ ∃ b, Good G X E b) :
    ∃ T : Finset V, T ⊆ X ∧ T.card ≤ (2*r+2)*2^(C.card+2*E.card) ∧ ¬ ∃ b, Good G T E b := by
  classical
  let K := C ∪ E.biUnion Sym2.toFinset
  have hpaths (x : X) : ∃ u : K, ∃ f : Bool → Bool, ∃ W : Finset V,
      x.val ∈ W ∧ W ⊆ X ∧ W.card ≤ r+1 ∧
      ∀ b : V → Bool, Good G W E b → b x.val = f (b u.val) := by
    obtain ⟨a, ha, p, hp, hall⟩ := hd x x.property
    obtain ⟨u, hu, f, hf⟩ := colorPath C E p ha
    refine ⟨⟨u, hu⟩, f, p.support.toFinset, by simp, ?_, ?_, hf⟩
    · intro z hz
      exact hall z (List.mem_toFinset.mp hz)
    · exact (List.toFinset_card_le ..).trans (by simpa using Nat.succ_le_succ hp)
  choose u op W hxW hWX hcard hforce using hpaths
  let val (t : K → Bool) (x : X) := op x (t (u x))
  have violate (t : K → Bool) : ∃ x y : X, G.Adj x.val y.val ∧ s(x.val,y.val) ∉ E ∧
      val t x = val t y := by
    by_contra! h
    refine hn ⟨fun v => if hv : v ∈ X then val t ⟨v, hv⟩ else false, ?_⟩
    intro x hx y hy hxy hE
    simpa [hx, hy] using h ⟨x, hx⟩ ⟨y, hy⟩ hxy hE
  choose x y hadj hdel hEq using violate
  let P (t : K → Bool) := W (x t) ∪ W (y t)
  let T := Finset.univ.biUnion P
  have hPT (t : K → Bool) : P t ⊆ T := Finset.subset_biUnion_of_mem P (Finset.mem_univ t)
  have hKT : K.card ≤ C.card + 2 * E.card := by
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add_left
    rw [Nat.mul_comm]
    apply Finset.card_biUnion_le_card_mul
    intro z _
    rw [Sym2.card_toFinset]
    split <;> omega
  refine ⟨T, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hz
    exact Finset.union_subset (hWX (x t)) (hWX (y t)) ht
  · have hT : T.card ≤ Finset.univ.card * (2*r+2) :=
      Finset.card_biUnion_le_card_mul (Finset.univ : Finset (K → Bool)) P _ (fun t _ =>
        (Finset.card_union_le _ _).trans (by have := hcard (x t); have := hcard (y t); omega))
    have hTk : T.card ≤ 2^K.card * (2*r+2) := by simpa using hT
    rw [Nat.mul_comm]
    exact hTk.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hKT))
  · rintro ⟨b, hb⟩
    let t : K → Bool := fun k => b k.val
    have hxT : W (x t) ⊆ T := Finset.Subset.trans Finset.subset_union_left (hPT t)
    have hyT : W (y t) ⊆ T := Finset.Subset.trans Finset.subset_union_right (hPT t)
    have heqX : b (x t).val = val t (x t) := hforce (x t) b (restrictGood hxT hb)
    have heqY : b (y t).val = val t (y t) := hforce (y t) b (restrictGood hyT hb)
    exact hb (x t) (hxT (hxW _)) (y t) (hyT (hxW _)) (hadj t) (hdel t)
      ((heqX.trans (hEq t)).trans heqY.symm)

end Erdos74Tools
