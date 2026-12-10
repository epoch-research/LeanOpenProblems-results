import Submission.Upper.FinitePaths
import Submission.Upper.FiniteCounting

/-!
# Bounded-degree path counting with forbidden vertices

The estimates use fixed-length vertex sequences. Fixing one positive position
saves one factor of the maximum degree. The union bound then gives the audited
`|Z| k Δ^(k-1)` bound, even for walks, and hence for injective paths.
-/

namespace Erdos571.Upper

open Finset Function

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace FWalk

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A fixed start and the tail determine a nonempty walk. -/
theorem eq_of_start_tail {k : ℕ} {p q : FWalk G (k + 1)}
    (hs : p.start = q.start) (ht : p.tail = q.tail) : p = q := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hs
  · exact congrFun (congrArg Subtype.val ht) j

/-- The first-step equivalence, with an arbitrary predicate on the tail. -/
def tailSubtypeEquiv (k : ℕ) (v : V) (P : FWalk G k → Prop) :
    {p : From G (k + 1) v // P p.val.tail} ≃
      Σ w : G.neighborSet v, {p : From G k w.val // P p.val} where
  toFun p := ⟨(fromSuccEquiv G k v p.val).1,
    ⟨(fromSuccEquiv G k v p.val).2, p.property⟩⟩
  invFun p := ⟨(fromSuccEquiv G k v).symm ⟨p.1, p.2.val⟩, by
    simpa [fromSuccEquiv] using p.2.property⟩
  left_inv p := by
    apply Subtype.ext
    exact (fromSuccEquiv G k v).left_inv p.val
  right_inv p := by
    rcases p with ⟨⟨w, hw⟩, ⟨p, hp⟩, hP⟩
    dsimp [fromSuccEquiv]
    cases hp
    rfl

/-- Count an arbitrary condition that depends only on the tail. -/
theorem card_tail_filter (k : ℕ) (v : V) (P : FWalk G k → Prop)
    [DecidablePred P] :
    Fintype.card {p : From G (k + 1) v // P p.val.tail} =
      ∑ w : G.neighborSet v, Fintype.card {p : From G k w.val // P p.val} := by
  rw [Fintype.card_congr (tailSubtypeEquiv k v P), Fintype.card_sigma]

/-- Fixing the first vertex after the start saves one degree factor. -/
theorem card_first_step_le (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (k : ℕ) (v w : V) :
    Fintype.card {p : From G (k + 1) v // p.val.val (0 : Fin (k + 1)).succ = w}
      ≤ Δ ^ k := by
  let f : {p : From G (k + 1) v // p.val.val (0 : Fin (k + 1)).succ = w} →
      From G k w := fun p => ⟨p.val.val.tail, p.property⟩
  have hf : Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    apply eq_of_start_tail (p.val.property.trans q.val.property.symm)
    exact congrArg (fun r : From G k w => r.val) hpq
  exact (Fintype.card_le_of_injective f hf).trans (card_from_le Δ hΔ k w)

/-- Fixing any positive position saves one degree factor. The specified vertex
need not be different from the start, and walks may repeat vertices. -/
theorem card_at_le (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (k : ℕ) (v w : V) (i : Fin (k + 1)) :
    Fintype.card {p : From G (k + 1) v // p.val.val i.succ = w} ≤ Δ ^ k := by
  induction k generalizing v w with
  | zero =>
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    exact card_first_step_le Δ hΔ 0 v w
  | succ k ih =>
    refine Fin.cases (card_first_step_le Δ hΔ (k + 1) v w) (fun i => ?_) i
    change Fintype.card {p : From G (k + 2) v //
      (fun q : FWalk G (k + 1) => q.val i.succ = w) p.val.tail} ≤ _
    rw [card_tail_filter (k + 1) v (fun q : FWalk G (k + 1) => q.val i.succ = w)]
    calc
      (∑ u : G.neighborSet v,
          Fintype.card {p : From G (k + 1) u.val // p.val.val i.succ = w}) ≤
          ∑ _u : G.neighborSet v, Δ ^ k := sum_le_sum fun u _ => ih u.val w i
      _ = G.degree v * Δ ^ k := by
        simp only [sum_const, card_univ, nsmul_eq_mul,
          SimpleGraph.card_neighborSet_eq_degree, Nat.cast_id]
      _ ≤ Δ * Δ ^ k := Nat.mul_le_mul_right _ (hΔ v)
      _ = Δ ^ (k + 1) := by rw [pow_succ']

/-- Bounded avoidance, in the exact natural-number form used in the rich-tree
lemma. The `v ∉ Z` assumption is essential: position zero has no degree saving. -/
theorem card_hit_le (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (k : ℕ) (v : V) (Z : Finset V) (hv : v ∉ Z) :
    Fintype.card {p : From G (k + 1) v //
      ∃ i : Fin (k + 2), p.val.val i ∈ Z} ≤ Z.card * (k + 1) * Δ ^ k := by
  classical
  let Q : (Fin (k + 1) × Z) → From G (k + 1) v → Prop :=
    fun iz p => p.val.val iz.1.succ = iz.2.val
  have hcover : ∀ p : From G (k + 1) v,
      (∃ i : Fin (k + 2), p.val.val i ∈ Z) → ∃ iz, Q iz p := by
    intro p ⟨i, hi⟩
    refine Fin.cases ?_ (fun j hj => ?_) i hi
    · intro h
      exact (hv (p.property ▸ h)).elim
    · exact ⟨(j, ⟨p.val.val j.succ, hj⟩), rfl⟩
  calc
    Fintype.card {p : From G (k + 1) v // ∃ i : Fin (k + 2), p.val.val i ∈ Z} ≤
        ∑ iz, Fintype.card {p // Q iz p} := card_le_sum_cover _ Q hcover
    _ ≤ ∑ _iz : Fin (k + 1) × Z, Δ ^ k := by
      apply sum_le_sum
      intro iz _
      exact card_at_le Δ hΔ k v iz.2.val iz.1
    _ = Z.card * (k + 1) * Δ ^ k := by simp [mul_comm, mul_left_comm]

/-- A large family still contains many walks after deleting a fixed forbidden
vertex set. This statement applies to any subfamily, not only all walks. -/
theorem many_avoiding (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (k : ℕ) (v : V) (Z : Finset V) (hv : v ∉ Z)
    (s : Finset (From G (k + 1) v)) (L : ℕ)
    (hs : Z.card * (k + 1) * Δ ^ k + L < s.card) :
    L < (s.filter (fun p => ∀ i, p.val.val i ∉ Z)).card := by
  classical
  have hbad : (s.filter (fun p => ¬ ∀ i, p.val.val i ∉ Z)).card ≤
      Z.card * (k + 1) * Δ ^ k := by
    apply le_trans _ (card_hit_le Δ hΔ k v Z hv)
    rw [Fintype.card_subtype]
    apply card_le_card
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    simpa only [not_forall, not_not] using hp.2
  have hc := card_filter_add_card_filter_not (s := s)
    (p := fun p => ∀ i, p.val.val i ∉ Z)
  omega

end FWalk

namespace FPath

/-- The same bounded-avoidance estimate for injective paths. -/
theorem card_hit_le (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (k : ℕ) (v : V) (Z : Finset V) (hv : v ∉ Z) :
    Fintype.card {p : From G (k + 1) v //
      ∃ i : Fin (k + 2), p.val.val.val i ∈ Z} ≤ Z.card * (k + 1) * Δ ^ k := by
  classical
  let f : {p : From G (k + 1) v // ∃ i, p.val.val.val i ∈ Z} →
      {p : FWalk.From G (k + 1) v // ∃ i, p.val.val i ∈ Z} :=
    fun p => ⟨⟨p.val.val.val, p.val.property⟩, p.property⟩
  have hf : Injective f := by
    intro p q hpq
    have hw : p.val.val.val = q.val.val.val :=
      congrArg (fun r : {p : FWalk.From G (k + 1) v // ∃ i, p.val.val i ∈ Z} =>
        r.val.val) hpq
    exact Subtype.ext (Subtype.ext (Subtype.ext hw))
  exact (Fintype.card_le_of_injective f hf).trans (FWalk.card_hit_le Δ hΔ k v Z hv)

end FPath
end Erdos571.Upper
