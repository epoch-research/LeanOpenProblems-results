import FormalConjecturesUtil

/-! # Bipartiteness of subsets covered by few small balls -/

open SimpleGraph

namespace E74Work

variable {V : Type*}

private theorem lift_walk_bound {A B : Type*} (K : SimpleGraph A) (H : SimpleGraph B)
    (f : A → B) (D : ℕ)
    (hedge : ∀ ⦃x y⦄, K.Adj x y → ∃ p : H.Walk (f x) (f y), p.length ≤ D)
    {x y : A} (p : K.Walk x y) : ∃ q : H.Walk (f x) (f y), q.length ≤ p.length * D := by
  induction p with
  | nil => exact ⟨Walk.nil, by simp⟩
  | cons hxy p ih =>
    obtain ⟨a, ha⟩ := hedge hxy
    obtain ⟨b, hb⟩ := ih
    exact ⟨a.append b, by simp only [Walk.length_append, Walk.length_cons, Nat.add_mul, Nat.one_mul]; omega⟩

/-- If the centers are all within a sufficiently small scale compared with the least odd
closed-walk length, every adjacency of the covered graph reverses rooted path parity. -/
theorem covered_bipartite (H : SimpleGraph V) (S : Set V) (T : Finset V) (r L : ℕ)
    (cover : ∀ x ∈ S, ∃ c ∈ T, ∃ p : H.Walk c x, p.length ≤ r)
    (hlen : (4*r+4)*(T.card+1) ≤ L)
    (heven : ∀ (v : V) (p : H.Walk v v), p.length ≤ L → Even p.length) :
    (H.induce S).IsBipartite := by
  classical
  have hcov (x : S) : ∃ c : T, ∃ p : H.Walk c.1 x.1, p.length ≤ r := by
    obtain ⟨c, hc, p, hp⟩ := cover x x.2
    exact ⟨⟨c,hc⟩, p, hp⟩
  choose cent to_v h_to_v using hcov
  let D := 2*r+1
  let K : SimpleGraph T := {
    Adj := fun c d => c ≠ d ∧ ∃ p : H.Walk c.1 d.1, p.length ≤ D
    symm := ⟨by
      rintro c d ⟨hn, p, hp⟩
      exact ⟨hn.symm, p.reverse, by simpa using hp⟩⟩
    loopless := ⟨by rintro c ⟨hn, _⟩; exact hn rfl⟩ }
  have near {x y : S} (hxy : (H.induce S).Adj x y) : K.Reachable (cent x) (cent y) := by
    by_cases h : cent x = cent y
    · rw [h]
    · have hxy' : H.Adj x.1 y.1 := hxy
      apply Adj.reachable
      refine ⟨h, (to_v x).append (Walk.cons hxy' (to_v y).reverse), ?_⟩
      simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse, D]
      have := h_to_v x
      have := h_to_v y
      omega
  let root (x : S) : T := Quot.out (K.connectedComponentMk (cent x) : K.ConnectedComponent)
  have root_walk (x : S) : ∃ p : H.Walk (root x).1 x.1, p.length ≤ T.card * D + r := by
    have h : K.Reachable (root x) (cent x) :=
      ConnectedComponent.exact (Quot.out_eq _)
    obtain ⟨q, hq⟩ := h.exists_isPath
    have hq' : q.length ≤ T.card := le_of_lt (by simpa using hq.length_lt)
    obtain ⟨p, hp⟩ := lift_walk_bound K H Subtype.val D (fun _ _ h => h.2) q
    exact ⟨p.append (to_v x), by
      simpa only [Walk.length_append] using Nat.add_le_add (hp.trans (Nat.mul_le_mul_right _ hq')) (h_to_v x)⟩
  choose w hw using root_walk
  refine ⟨Coloring.mk (fun x => ⟨(w x).length % 2, by omega⟩) ?_⟩
  intro x y hxy heq
  have hxy' : H.Adj x.1 y.1 := hxy
  have heq' := congrArg Fin.val heq
  have hr : root y = root x := congrArg Quot.out (ConnectedComponent.sound (near hxy).symm)
  let cycle : H.Walk (root x).1 (root x).1 := (w x).append
      (Walk.cons hxy' ((w y).reverse.copy rfl (congrArg Subtype.val hr)))
  have hcycle : cycle.length = (w x).length + (w y).length + 1 := by
    simp only [cycle, Walk.length_append, Walk.length_cons, Walk.length_reverse, Walk.length_copy]; omega
  have hshort : cycle.length ≤ L := by
    apply le_trans _ hlen
    have hx := hw x
    have hy := hw y
    rw [hcycle]
    dsimp [D] at hx hy
    nlinarith
  have hp := Nat.even_iff.mp (heven _ cycle hshort)
  change (w x).length % 2 = (w y).length % 2 at heq'
  rw [hcycle] at hp
  omega

end E74Work
