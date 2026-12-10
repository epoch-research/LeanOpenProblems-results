import Submission.Basic

/-! Neighborhood clusters and intrinsic radii, using extended graph distance throughout. -/
namespace Erdos74Proof

universe u v
variable {V : Type u}

/-- A walk whose links have ambient distance at most `L` has ambient distance at
most `L` times its length. -/
theorem edist_le_mul_walk_length {W : Type v} (H : SimpleGraph V)
    (K : SimpleGraph W) (f : W → V) (L : ℕ)
    (hlink : ∀ ⦃a b⦄, K.Adj a b → H.edist (f a) (f b) ≤ (L : ℕ∞))
    {a b : W} (p : K.Walk a b) :
    H.edist (f a) (f b) ≤ ((L * p.length : ℕ) : ℕ∞) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
      calc
        H.edist (f a) (f c) ≤ H.edist (f a) (f b) + H.edist (f b) (f c) :=
          H.edist_triangle
        _ ≤ (L : ℕ∞) + ((L * p.length : ℕ) : ℕ∞) := add_le_add (hlink hab) ih
        _ = ((L * (SimpleGraph.Walk.cons hab p).length : ℕ) : ℕ∞) := by
          simp only [SimpleGraph.Walk.length_cons, Nat.mul_add, Nat.mul_one, Nat.cast_add]
          exact add_comm _ _

/-- The radius-`r` neighborhood of a finite set admits labels in that set which
are constant across all edges of the neighborhood. Each label is within the
ambient radius `(2*r+1)*S.card` of every vertex carrying it. -/
theorem neighborhood_clusters (H : SimpleGraph V) (S : Finset V) (r : ℕ) :
    ∃ label : V → V,
      (∀ x, Near H S r x → label x ∈ S ∧
        H.edist (label x) x ≤ (((2 * r + 1) * S.card : ℕ) : ℕ∞)) ∧
      (∀ x y, H.Adj x y → Near H S r x → Near H S r y → label x = label y) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hS
    let center : V → S := fun x =>
      if hx : Near H S r x then ⟨hx.choose, hx.choose_spec.1⟩ else ⟨s₀, hs₀⟩
    have hcenter (x : V) (hx : Near H S r x) :
        H.edist (center x : V) x ≤ (r : ℕ∞) := by
      simpa only [center, dif_pos hx] using hx.choose_spec.2
    let K : SimpleGraph S := {
      Adj := fun a b => a ≠ b ∧ H.edist (a : V) (b : V) ≤ ((2 * r + 1 : ℕ) : ℕ∞)
      symm.symm := by
        intro a b hab
        exact ⟨hab.1.symm, by simpa only [H.edist_comm] using hab.2⟩
      loopless.irrefl := by intro a ha; exact ha.1 rfl }
    let rep : S → S := fun a => (K.connectedComponentMk a).out
    have hrep (a : S) : K.Reachable (rep a) a :=
      SimpleGraph.ConnectedComponent.exact (K.connectedComponentMk a).out_eq
    refine ⟨fun x => (rep (center x) : V), ?_, ?_⟩
    · intro x hx
      refine ⟨(rep (center x)).property, ?_⟩
      obtain ⟨p, hp⟩ := (hrep (center x)).exists_isPath
      have hlen : p.length + 1 ≤ S.card := by
        simpa only [Fintype.card_coe, Nat.lt_iff_add_one_le] using hp.length_lt
      have hpath := edist_le_mul_walk_length H K (fun a : S => (a : V)) (2 * r + 1)
        (fun _ _ h => h.2) p
      calc
        H.edist (rep (center x) : V) x ≤
            H.edist (rep (center x) : V) (center x : V) + H.edist (center x : V) x :=
          H.edist_triangle
        _ ≤ (((2 * r + 1) * p.length : ℕ) : ℕ∞) + (r : ℕ∞) :=
          add_le_add hpath (hcenter x hx)
        _ = (((2 * r + 1) * p.length + r : ℕ) : ℕ∞) := by simp
        _ ≤ (((2 * r + 1) * S.card : ℕ) : ℕ∞) := by
          exact_mod_cast (show (2 * r + 1) * p.length + r ≤ (2 * r + 1) * S.card by
            have hm := Nat.mul_le_mul_left (2 * r + 1) hlen
            nlinarith)
    · intro x y hxy hx hy
      have hdist : H.edist (center x : V) (center y : V) ≤ ((2 * r + 1 : ℕ) : ℕ∞) := by
        calc
          H.edist (center x : V) (center y : V) ≤
              H.edist (center x : V) x + H.edist x (center y : V) := H.edist_triangle
          _ ≤ H.edist (center x : V) x + (H.edist x y + H.edist y (center y : V)) :=
            add_le_add le_rfl H.edist_triangle
          _ ≤ (r : ℕ∞) + (1 + (r : ℕ∞)) := by
            apply add_le_add (hcenter x hx)
            apply add_le_add
            · exact le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hxy)
            · simpa only [H.edist_comm] using hcenter y hy
          _ = ((2 * r + 1 : ℕ) : ℕ∞) := by
            push_cast
            ring
      have hreach : K.Reachable (center x) (center y) := by
        by_cases heq : center x = center y
        · rw [heq]
        · exact SimpleGraph.Adj.reachable ⟨heq, hdist⟩
      exact congrArg (fun C : K.ConnectedComponent => (C.out : V))
        (SimpleGraph.ConnectedComponent.sound hreach)
  · refine ⟨id, ?_, ?_⟩
    · intro x hx
      exact False.elim (hS ⟨hx.choose, hx.choose_spec.1⟩)
    · intro x y _ hx _
      exact False.elim (hS ⟨hx.choose, hx.choose_spec.1⟩)

/-- Restricting to a set which contains a walk's support preserves the walk's
length, and consequently bounds the restricted extended distance. -/
theorem restrict_edist_le_of_walk (G : SimpleGraph V) (A : Set V)
    {a b : V} (p : G.Walk a b) (hp : ∀ y ∈ p.support, y ∈ A) :
    (restrict G A).edist a b ≤ (p.length : ℕ∞) := by
  have he : ∀ e ∈ p.edges, e ∈ (restrict G A).edgeSet := by
    intro e
    refine Sym2.inductionOn e ?_
    intro x y hxy
    exact ⟨p.edges_subset_edgeSet hxy,
      hp x (p.fst_mem_support_of_mem_edges hxy),
      hp y (p.snd_mem_support_of_mem_edges hxy)⟩
  simpa only [SimpleGraph.Walk.length_transfer] using (p.transfer (restrict G A) he).edist_le

/-- Every vertex on a walk is at distance from its starting point at most the
length of the whole walk. -/
theorem edist_le_length_of_mem_support (G : SimpleGraph V)
    {a b y : V} (p : G.Walk a b) (hy : y ∈ p.support) :
    G.edist a y ≤ (p.length : ℕ∞) := by
  classical
  exact (p.takeUntil y hy).edist_le.trans
    (by exact_mod_cast p.length_takeUntil_le_length hy)

/-- Intrinsic distance from a closed ball's center agrees with ambient distance.
A shortest ambient walk stays in the ball, since all its prefixes are short. -/
theorem edist_restrict_closedBall (G : SimpleGraph V) (c : V) (R : ℕ)
    {x : V} (hx : G.edist c x ≤ (R : ℕ∞)) :
    (restrict G {y | G.edist c y ≤ (R : ℕ∞)}).edist c x = G.edist c x := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hx)
  apply le_antisymm
  · calc
      (restrict G {y | G.edist c y ≤ (R : ℕ∞)}).edist c x ≤ (p.length : ℕ∞) :=
        restrict_edist_le_of_walk G _ p (fun y hy =>
          (edist_le_length_of_mem_support G p hy).trans (hp.trans_le hx))
      _ = G.edist c x := hp
  · exact SimpleGraph.edist_anti (restrict_le G _)

/-- A closed ambient ball has the same intrinsic radius bound, even without
finiteness or connectedness assumptions on the ambient graph. -/
theorem closedBall_intrinsic_radius (G : SimpleGraph V) (c : V) (R : ℕ)
    {x : V} (hx : G.edist c x ≤ (R : ℕ∞)) :
    (restrict G {y | G.edist c y ≤ (R : ℕ∞)}).edist c x ≤ (R : ℕ∞) := by
  rw [edist_restrict_closedBall G c R hx]
  exact hx

end Erdos74Proof
