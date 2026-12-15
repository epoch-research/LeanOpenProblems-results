import Submission.ConflictThetaHomEquiv

/-!
# An elementary minimum-degree lower bound for even-cycle homomorphisms

A graph of minimum degree `d` has at least `n*d^k` length-`k` walks.
Counting pairs with equal endpoints and applying Cauchy--Schwarz gives at
least `d^(2k)` homomorphisms from `C_{2k}` when the vertex type is nonempty.
This supplies the easy lower-count component of a potential bad-cycle
estimate; it does not itself bound the number of bad cycles.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571ConflictWalkAverage

open E571ConflictFiberAverage E571ThetaFamily

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At each vertex of minimum degree at least `d`, choose `d` different
neighbors, with a fixed index set. -/
theorem exists_neighbor_choices (d : ℕ) (hmin : ∀ v, d ≤ G.degree v) :
    ∃ next : V → Fin d → V,
      (∀ v, Function.Injective (next v)) ∧ (∀ v i, G.Adj v (next v i)) := by
  classical
  have hex (v : V) : ∃ f : Fin d → V,
      Function.Injective f ∧ ∀ i, G.Adj v (f i) := by
    have hc : d ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact hmin v
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hc
    let e : Fin d ≃ ↥S := (Finset.equivFinOfCardEq hScard).symm
    refine ⟨fun i => (e i).val, ?_, ?_⟩
    · intro i j hij
      exact e.injective (Subtype.ext hij)
    · intro i
      exact (G.mem_neighborFinset v _).mp (hSsub (e i).property)
  choose next hnext using hex
  exact ⟨next, fun v => (hnext v).1, fun v i => (hnext v).2 i⟩

/-- One controlled transition; after the prescribed `k` steps it is the
identity, so no inhabitant of `Fin d` is required when `d=0`. -/
def chosenStep (k d : ℕ) (next : V → Fin d → V) (c : Fin k → Fin d)
    (t : ℕ) (x : V) : V :=
  if ht : t < k then next x (c ⟨t,ht⟩) else x

/-- The successive states determined by a start vertex and `k` choices. -/
def chosenState (k d : ℕ) (next : V → Fin d → V) (c : Fin k → Fin d)
    (x : V) : ℕ → V
  | 0 => x
  | t+1 => chosenStep k d next c t (chosenState k d next c x t)

@[simp] theorem chosenState_zero (k d : ℕ) (next : V → Fin d → V)
    (c : Fin k → Fin d) (x : V) : chosenState k d next c x 0 = x := rfl

theorem chosenState_succ_of_lt (k d : ℕ) (next : V → Fin d → V)
    (c : Fin k → Fin d) (x : V) (t : ℕ) (ht : t < k) :
    chosenState k d next c x (t+1) = next (chosenState k d next c x t) (c ⟨t,ht⟩) := by
  simp [chosenState, chosenStep, ht]

/-- Encode the start vertex and all choices as an actual graph walk. -/
def generatedWalk (k d : ℕ) (next : V → Fin d → V)
    (hnext : ∀ v i, G.Adj v (next v i)) (a : V × (Fin k → Fin d)) : KWalk G k := by
  refine ⟨fun i => chosenState k d next a.2 a.1 i.val, ?_⟩
  intro u v huv
  change G.Adj (chosenState k d next a.2 a.1 u.val) (chosenState k d next a.2 a.1 v.val)
  rcases (pathGraph_adj.mp huv) with h | h
  · have hu : u.val < k := by have := v.isLt; omega
    have hs : chosenState k d next a.2 a.1 v.val =
        next (chosenState k d next a.2 a.1 u.val) (a.2 ⟨u.val,hu⟩) := by
      rw [← h]
      exact chosenState_succ_of_lt k d next a.2 a.1 u.val hu
    rw [hs]
    exact hnext _ _
  · have hv : v.val < k := by have := u.isLt; omega
    have hs : chosenState k d next a.2 a.1 u.val =
        next (chosenState k d next a.2 a.1 v.val) (a.2 ⟨v.val,hv⟩) := by
      rw [← h]
      exact chosenState_succ_of_lt k d next a.2 a.1 v.val hv
    rw [hs]
    exact (hnext _ _).symm

@[simp] theorem generatedWalk_start (k d : ℕ) (next : V → Fin d → V)
    (hnext : ∀ v i, G.Adj v (next v i)) (a : V × (Fin k → Fin d)) :
    (generatedWalk G k d next hnext a).val ⟨0, by omega⟩ = a.1 := rfl

/-- Each indexed step of the generated walk uses precisely the indexed
neighbor choice. -/
theorem generatedWalk_succ (k d : ℕ) (next : V → Fin d → V)
    (hnext : ∀ v i, G.Adj v (next v i)) (a : V × (Fin k → Fin d)) (j : Fin k) :
    (generatedWalk G k d next hnext a).val ⟨j.val+1, by have := j.isLt; omega⟩ =
      next ((generatedWalk G k d next hnext a).val ⟨j.val, by have := j.isLt; omega⟩)
        (a.2 j) := by
  exact chosenState_succ_of_lt k d next a.2 a.1 j.val j.isLt

/-- Distinct start/choice data generate distinct walks when the local
neighbor choices are injective. -/
theorem generatedWalk_injective (k d : ℕ) (next : V → Fin d → V)
    (hnext : ∀ v i, G.Adj v (next v i)) (hinj : ∀ v, Function.Injective (next v)) :
    Function.Injective (generatedWalk G k d next hnext) := by
  intro a b hab
  have hstart : a.1 = b.1 := by
    have h := congrArg (fun w : KWalk G k => w.val ⟨0, by omega⟩) hab
    simpa only [generatedWalk_start] using h
  have hchoice : a.2 = b.2 := by
    funext j
    have hprev := congrArg (fun w : KWalk G k =>
      w.val ⟨j.val, by have := j.isLt; omega⟩) hab
    have hstep := congrArg (fun w : KWalk G k =>
      w.val ⟨j.val+1, by have := j.isLt; omega⟩) hab
    simp only [generatedWalk_succ] at hstep
    rw [hprev] at hstep
    exact hinj _ hstep
  exact Prod.ext hstart hchoice

/-- Counting the injectively encoded walks gives the elementary minimum-
degree lower bound for the number of length-`k` walks. -/
theorem card_kWalks_ge (k d : ℕ) (hmin : ∀ v, d ≤ G.degree v) :
    Fintype.card V * d^k ≤ Fintype.card (KWalk G k) := by
  classical
  obtain ⟨next, hinj, hnext⟩ := exists_neighbor_choices G d hmin
  have hc := Fintype.card_le_of_injective (generatedWalk G k d next hnext)
    (generatedWalk_injective G k d next hnext hinj)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hc

/-- Every walk belongs to exactly one ordered-endpoint fiber. -/
theorem card_kWalks_eq_sum_fibers (k : ℕ) :
    Fintype.card (KWalk G k) =
      ∑ ab : V × V, Fintype.card (Fiber (endpoints G k) ab) := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (endpoints G k))
  rw [Fintype.card_sigma] at h
  convert! h.symm

private theorem card_instance_independent {α : Type*} (i j : Fintype α) :
    @Fintype.card α i = @Fintype.card α j := by
  have h : i = j := Subsingleton.elim _ _
  cases h
  rfl

set_option maxHeartbeats 1000000 in
/-- Cauchy--Schwarz for ordered endpoint fibers. -/
theorem card_kWalks_sq_le (k : ℕ) :
    (Fintype.card (KWalk G k))^2 ≤ (Fintype.card V)^2 * totalPairedWalks G k := by
  classical
  have hc := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (V × V)))
    (f := fun ab => Fintype.card (Fiber (endpoints G k) ab))
  calc
    (Fintype.card (KWalk G k))^2 =
        (∑ ab : V × V, Fintype.card (Fiber (endpoints G k) ab))^2 := by
      rw [card_kWalks_eq_sum_fibers]
    _ ≤ (Fintype.card V)^2 * totalPairedWalks G k := by
      simp only [Finset.card_univ, Fintype.card_prod, Nat.cast_id] at hc
      convert! hc using 1 <;> simp only [totalPairedWalks, totalPairs, pow_two]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      congr 1 <;> apply card_instance_independent

/-- In a nonempty graph with minimum degree at least `d`, at least
`d^(2k)` equal-endpoint ordered pairs of length-`k` walks exist. -/
theorem minDegree_pow_le_totalPairedWalks [Nonempty V] (k d : ℕ)
    (hmin : ∀ v, d ≤ G.degree v) :
    d^(2*k) ≤ totalPairedWalks G k := by
  have hwalk := card_kWalks_ge G k d hmin
  have hc := card_kWalks_sq_le G k
  have hle := (Nat.pow_le_pow_left hwalk 2).trans hc
  have hpower : (Fintype.card V * d^k)^2 = (Fintype.card V)^2 * d^(2*k) := by
    simp only [mul_pow, ← pow_mul, Nat.mul_comm k 2]
  rw [hpower] at hle
  have hpos : 0 < (Fintype.card V)^2 := Nat.pow_pos Fintype.card_pos
  exact Nat.le_of_mul_le_mul_left hle hpos

/-- The same lower bound in terms of actual labelled even-cycle
homomorphisms. -/
theorem minDegree_pow_le_cycleHom_card [Nonempty V] (k : ℕ) (hk : 2 ≤ k) (d : ℕ)
    (hmin : ∀ v, d ≤ G.degree v) :
    d^(2*k) ≤ Fintype.card ((cycleGraph (2*k)) →g G) := by
  rw [← totalPairedWalks_eq_cycleHom_card G k hk]
  exact minDegree_pow_le_totalPairedWalks G k d hmin

end E571ConflictWalkAverage
