import Submission.Defs

/-! Moment estimates for position-labelled walks, over the natural numbers. -/

namespace Erdos571
namespace CycleEstimate
open SimpleGraph

variable {X : Type} {G : SimpleGraph X}

/-- Remove the first position of a nonempty labelled walk. -/
private def seqTail {j : ℕ} (w : WalkSeq G (j + 1)) : WalkSeq G j :=
  ⟨fun i => w.val i.succ, fun i => w.property i.succ⟩

/-- Read a position-labelled walk as an inductive `SimpleGraph.Walk`. -/
def readWalk : {j : ℕ} → (w : WalkSeq G j) → G.Walk (w.val 0) (w.val (Fin.last j))
  | 0, _ => .nil
  | _j + 1, w => .cons (w.property 0) (readWalk (seqTail w))

@[simp] theorem length_readWalk {j : ℕ} (w : WalkSeq G j) : (readWalk w).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (· + 1) (ih (seqTail w))

private theorem getVert_readWalk {j : ℕ} (w : WalkSeq G j) (i : Fin (j+1)) :
    (readWalk w).getVert i.val = w.val i := by
  induction j with
  | zero => fin_cases i; rfl
  | succ j ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Walk.getVert_zero _
    · exact ih (seqTail w) i

private def labelWalk {u v : X} {j : ℕ} (p : G.Walk u v) (h : p.length = j) : WalkSeq G j :=
  ⟨fun i => p.getVert i.val, fun i => p.adj_getVert_succ (h.symm ▸ i.isLt)⟩

/-- Fixed-endpoint labelled walks and ordinary walks of fixed length are equivalent. -/
private def walkEquiv (j : ℕ) (u v : X) :
    {w : WalkSeq G j // w.val 0 = u ∧ w.val (Fin.last j) = v} ≃
      {p : G.Walk u v // p.length = j} where
  toFun w := ⟨(readWalk w.val).copy w.property.1 w.property.2, by simp⟩
  invFun p := ⟨labelWalk p.val p.property, Walk.getVert_zero _,
    p.val.getVert_of_length_le p.property.le⟩
  left_inv w := by
    apply Subtype.ext; apply Subtype.ext; funext i
    exact (Walk.getVert_copy ..).trans (getVert_readWalk w.val i)
  right_inv p := by
    let w := labelWalk p.val p.property
    let q := (readWalk w).copy (Walk.getVert_zero _) (p.val.getVert_of_length_le p.property.le)
    have hl : q.length = j := (Walk.length_copy ..).trans (length_readWalk w)
    apply Subtype.ext
    change q = p.val
    apply Walk.ext_getVert_le_length (hl.trans p.property.symm)
    intro i hi
    exact (Walk.getVert_copy ..).trans (getVert_readWalk w ⟨i, by omega⟩)

variable [Fintype X] (G) [DecidableRel G.Adj] [DecidableEq X]

/-- The usual matrix interpretation, also valid at length zero. -/
theorem numWalk_eq_pow (j : ℕ) (u v : X) :
    numWalk G j u v = (G.adjMatrix ℕ ^ j) u v := by
  simp only [numWalk, G.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (walkEquiv (G := G) j u v)

/-- The diagonal of a power can be factored at any position. -/
private theorem diag_add (a b : ℕ) (v : X) :
    (G.adjMatrix ℕ ^ (a+b)) v v =
    ∑ z, (G.adjMatrix ℕ ^ a) v z * (G.adjMatrix ℕ ^ b) v z := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun z _ => congrArg _ (((G.isSymm_adjMatrix (α := ℕ)).pow b).apply v z)

/-- The even diagonal moments, expressed using the original walk counts. -/
noncomputable def localMoment (G : SimpleGraph X) (v : X) (j : ℕ) : ℕ := numWalk G (2*j) v v

private theorem localMoment_sqSum (v : X) (j : ℕ) :
    localMoment G v j = ∑ z, (G.adjMatrix ℕ ^ j) v z ^ 2 := by
  simp only [localMoment, numWalk_eq_pow, two_mul, diag_add, pow_two]

theorem moment_eq_sum_local (j : ℕ) : moment G j = ∑ v, localMoment G v j := by
  simp [moment, localMoment_sqSum, numWalk_eq_pow]

theorem localMoment_one (v : X) : localMoment G v 1 = G.degree v := by
  simpa [localMoment, numWalk_eq_pow, pow_two] using G.adjMatrix_mul_self_apply_self (α := ℕ) v

theorem moment_zero : moment G 0 = Fintype.card X := by
  rw [moment_eq_sum_local]
  simp [localMoment, numWalk_eq_pow]

/-- Local log-convexity follows by splitting length `2*j+2` at positions `j` and `j+2`
  and applying Cauchy–Schwarz to the two rows. -/
theorem local_logConvex (v : X) (j : ℕ) :
    localMoment G v (j+1)^2 ≤ localMoment G v j * localMoment G v (j+2) := by
  rw [localMoment_sqSum G v j, localMoment_sqSum G v (j+2)]
  rw [localMoment, numWalk_eq_pow, show 2 * (j+1) = j + (j+2) by omega, diag_add]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Cauchy–Schwarz preserves local log-convexity on summing over the base vertex. -/
theorem moment_logConvex (j : ℕ) : moment G (j+1)^2 ≤ moment G j * moment G (j+2) := by
  simp only [moment_eq_sum_local]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (fun v _ => local_logConvex G v j)


/-- Discrete log-convexity, with no division and no positivity assumption. -/
private def LC (f : ℕ → ℕ) : Prop := ∀ j, f (j+1)^2 ≤ f j * f (j+2)

private theorem lc_step {f : ℕ → ℕ} (hf : LC f) {a b : ℕ} (hab : a ≤ b) :
    f (a+1) * f b ≤ f a * f (b+1) := by
  induction b, hab using Nat.le_induction with
  | base => exact (Nat.mul_comm ..).le
  | succ b _ ih =>
    have h := hf b
    by_cases hz : f b = 0
    · have hz' : f (b+1) = 0 := by simpa [hz] using h
      simp [hz']
    · apply le_of_mul_le_mul_right (a := f b) _ (Nat.pos_of_ne_zero hz)
      calc
        f (a+1) * f (b+1) * f b = f (a+1) * f b * f (b+1) := by ring
        _ ≤ (f a * f (b+1)) * f (b+1) := Nat.mul_le_mul_right _ ih
        _ = f a * f (b+1)^2 := by ring
        _ ≤ f a * (f b * f (b+2)) := Nat.mul_le_mul_left _ h
        _ = f a * f (b+1+1) * f b := by ring

private theorem lc_split_aux {f : ℕ → ℕ} (hf : LC f) (a b : ℕ) (hab : a ≤ b) :
    f (a+1) * f (b+1) ≤ f 1 * f (a+b+1) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    calc
      f (a+1+1) * f (b+1) ≤ f (a+1) * f (b+1+1) := lc_step hf (by omega)
      _ ≤ f 1 * f (a+(b+1)+1) := ih (b+1) (by omega)
      _ = f 1 * f (a+1+b+1) := by rw [show a+(b+1)+1 = a+1+b+1 by omega]

private theorem lc_split {f : ℕ → ℕ} (hf : LC f) (a b : ℕ) :
    f (a+1) * f (b+1) ≤ f 1 * f (a+b+1) := by
  rcases le_total a b with h | h
  · exact lc_split_aux hf a b h
  · simpa only [Nat.mul_comm (f (b+1)) (f (a+1)), Nat.add_comm b a] using lc_split_aux hf b a h

private theorem lc_small_prev {f : ℕ → ℕ} (hf : LC f) (d j : ℕ)
    (h : f (j+2) ≤ d * f (j+1)) : f (j+1) ≤ d * f j := by
  by_contra! hn
  have hp : 0 < f (j+1) := lt_of_le_of_lt (Nat.zero_le _) hn
  have ha := Nat.mul_le_mul_left (f j) h
  have hb := Nat.mul_lt_mul_of_pos_right hn hp
  nlinarith only [hf j, ha, hb]

private theorem lc_small_bound {f : ℕ → ℕ} (hf : LC f) (d j : ℕ)
    (h : f (j+1) ≤ d * f j) : f (j+1) ≤ f 0 * d^(j+1) := by
  induction j with
  | zero => simpa [mul_comm] using h
  | succ j ih =>
    have hw := ih (lc_small_prev hf d j h)
    calc
      f (j+1+1) ≤ d * f (j+1) := h
      _ ≤ d * (f 0 * d^(j+1)) := Nat.mul_le_mul_left _ hw
      _ = f 0 * d^(j+1+1) := by ring

private theorem lc_shorter {f : ℕ → ℕ} (hf : LC f) {a d k : ℕ}
    (ha : f 0 ≤ a) (hk : f k ≤ a*d^k) {j : ℕ} (hj : j ≤ k) : f j ≤ a*d^j := by
  induction k with
  | zero => simpa [Nat.eq_zero_of_le_zero hj] using hk
  | succ k ih =>
    rcases eq_or_lt_of_le hj with rfl | hj
    · exact hk
    apply ih _ (by omega)
    rcases k with _ | k
    · simpa using ha
    by_cases h : f (k+1+1) ≤ d*f (k+1)
    · exact (lc_small_bound hf d k (lc_small_prev hf d k h)).trans (Nat.mul_le_mul_right _ ha)
    · have hs : d*f (k+1) < a*d^(k+1)*d := by simpa only [pow_succ d (k+1), Nat.mul_assoc] using lt_of_lt_of_le (lt_of_not_ge h) hk
      by_contra! hn
      have hx := Nat.mul_le_mul_left d hn.le
      nlinarith only [hs, hx]

/-- Putting almost all the length on one factor is the worst same-vertex split. -/
theorem local_split (v : X) (a b : ℕ) :
    localMoment G v (a+1) * localMoment G v (b+1) ≤ G.degree v * localMoment G v (a+b+1) := by
  classical
  rw [← localMoment_one]
  exact lc_split (local_logConvex G v) a b

/-- If the last moment grows by a factor at most `d`, its predecessors do too. -/
theorem moment_le_of_small_step (d k : ℕ) (h : moment G (k+1) ≤ d * moment G k) :
    moment G (k+1) ≤ Fintype.card X * d^(k+1) := by
  classical
  simpa only [moment_zero] using lc_small_bound (moment_logConvex G) d k h

end CycleEstimate

/-- A low top moment bounds all shorter moments at the corresponding degree scale.
No bipartiteness or degree hypothesis is needed for this interpolation. -/
theorem moment_le_of_top_le {X : Type} [Fintype X] (G : SimpleGraph X) {C D t j : ℕ}
    (ht : moment G t ≤ C * Fintype.card X * D^t) (hj : j ≤ t) :
    moment G j ≤ max C 1 * Fintype.card X * D^j := by
  classical
  apply CycleEstimate.lc_shorter (CycleEstimate.moment_logConvex G) _ _ hj
  · rw [CycleEstimate.moment_zero]
    simpa only [one_mul] using Nat.mul_le_mul_right (Fintype.card X) (le_max_right C 1)
  · exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left C 1)))

end Erdos571
