import Submission.Configuration

/-! # Transport after an unsuccessful test

When no free vertex is adjacent to the image of `p`, the entire free list is a valid
rejection bin at `p`. Its position at the head of the bins makes the transport injective.
-/

namespace Erdos548.Count

variable {R V : Type*} [Fintype R] [Fintype V] [Inhabited V] [DecidableEq R]

private def stopConfig {T : SimpleGraph R} {G : SimpleGraph V} {S : Finset R} {q : R → ℕ}
    (p : R) (c : Config T G S q true) (h : ¬ Hit c p) : Config T G S (bump q p) false where
  img := c.img
  bins := Function.update c.bins p (c.free :: c.bins p)
  free := c.rest
  rest := []
  inactive := c.inactive
  lengths v := by
    by_cases hv : v = p
    · subst v
      simp [bump, c.lengths]
    · simp [bump, hv, c.lengths]
  closed _ := rfl
  adj := c.adj
  avoid v l hl a ha := by
    by_cases hv : v = p
    · subst v
      rw [Function.update_self, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact fun hadj => h ⟨a, ha, hadj⟩
      · exact c.avoid p l hl a ha
    · rw [Function.update_of_ne hv] at hl
      exact c.avoid v l hl a ha
  full := by
    have hs : (∑ v, ((Function.update c.bins p (c.free :: c.bins p) v).flatten : Multiset V)) =
        (c.free : Multiset V) + ∑ v, ((c.bins v).flatten : Multiset V) := by
      calc
        _ = ∑ v, ((if v = p then (c.free : Multiset V) else 0) +
            ((c.bins v).flatten : Multiset V)) := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases hv : v = p
          · subst v
            simp
          · simp [hv]
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [hs, Multiset.coe_nil, add_zero, ← c.full]
    ac_rfl

/-- Store the unsuccessful free list as the first bin at `p` and release the reserve. -/
noncomputable def stopEmbedding (T : SimpleGraph R) (G : SimpleGraph V) (S : Finset R)
    (q : R → ℕ) (p : R) : {c : Config T G S q true // ¬ Hit c p} ↪
      Config T G S (bump q p) false where
  toFun c := stopConfig p c.val c.property
  inj' := by
    intro x y h
    have hb (v : R) : Function.update x.val.bins p (x.val.free :: x.val.bins p) v =
        Function.update y.val.bins p (y.val.free :: y.val.bins p) v :=
      congrArg (fun d : Config T G S (bump q p) false => d.bins v) h
    have hp := hb p
    simp only [Function.update_self, List.cons.injEq] at hp
    have hi := congrArg Config.img h
    have hr := congrArg Config.free h
    apply Subtype.ext
    refine Config.ext hi ?_ hp.1 hr
    funext v
    by_cases hv : v = p
    · subst v
      exact hp.2
    · simpa only [Function.update_of_ne hv] using hb v

end Erdos548.Count
