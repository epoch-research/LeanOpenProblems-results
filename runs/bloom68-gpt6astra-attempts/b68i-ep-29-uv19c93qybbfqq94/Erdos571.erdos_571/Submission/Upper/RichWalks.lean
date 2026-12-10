import Submission.Upper.WalkBounds

/-!
# The walk-threshold lemma underlying rich-tree extraction

`rich G Y M a` is the iterated `M`-neighbor threshold set starting at `Y`.
Outside the `a`th threshold set there are at most `a M Δ^(a-1)` walks of
length `a` into `Y`. This is the counting argument of audit §1.3, proved for
actual finite indexed walks. The common-prefix lemma is also quantified.
-/

namespace Erdos571.Upper

open Finset Function

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Iterated neighbor threshold sets. For avoidance, either use the graph with
forbidden vertices isolated, or include the forbidden-set size in `M`. -/
def rich (Y : Finset V) (M : ℕ) : ℕ → Finset V
  | 0 => Y
  | a + 1 => univ.filter (fun v => M ≤
      ((G.neighborFinset v).filter (fun w => w ∈ rich Y M a)).card)

@[simp] theorem rich_zero (Y : Finset V) (M : ℕ) : rich G Y M 0 = Y := rfl

@[simp] theorem mem_rich_succ (Y : Finset V) (M a : ℕ) (v : V) :
    v ∈ rich G Y M (a + 1) ↔
      M ≤ ((G.neighborFinset v).filter (fun w => w ∈ rich G Y M a)).card := by
  simp [rich]

namespace FWalk

variable {G}

/-- Rewrite the walk recursion as a sum over the actual neighbor finset. -/
theorem countTo_succ_neighbors (Y : Finset V) (k : ℕ) (v : V) :
    countTo G Y (k + 1) v = ∑ w ∈ G.neighborFinset v, countTo G Y k w := by
  rw [countTo_succ]
  exact (Finset.sum_subtype (G.neighborFinset v) (by simp)
    (fun w => countTo G Y k w)).symm

@[simp] theorem countTo_one (Y : Finset V) (v : V) :
    countTo G Y 1 v = ((G.neighborFinset v).filter (fun w => w ∈ Y)).card := by
  rw [countTo_succ_neighbors]
  simp [Finset.card_filter]

/-- Audit §1.3. This bound is valid for every maximum degree, including zero;
no implicit large-degree hypothesis is used. -/
theorem countTo_le_of_not_rich (Y : Finset V) (M Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (a : ℕ) (v : V)
    (hv : v ∉ rich G Y M (a + 1)) :
    countTo G Y (a + 1) v ≤ (a + 1) * M * Δ ^ a := by
  induction a generalizing v with
  | zero =>
    simp only [countTo_one, Nat.zero_add, pow_zero, mul_one, one_mul]
    exact Nat.le_of_lt (Nat.lt_of_not_ge ((mem_rich_succ G Y M 0 v).not.mp hv))
  | succ a ih =>
    let U := rich G Y M (a + 1)
    let A := (G.neighborFinset v).filter (fun w => w ∈ U)
    let B := (G.neighborFinset v).filter (fun w => w ∉ U)
    have hA : A.card ≤ M :=
      Nat.le_of_lt (Nat.lt_of_not_ge ((mem_rich_succ G Y M (a + 1) v).not.mp hv))
    have hB : B.card ≤ Δ :=
      (Finset.card_filter_le _ _).trans (by simpa using hΔ v)
    have hsplit : countTo G Y (a + 2) v =
        (∑ w ∈ A, countTo G Y (a + 1) w) +
          ∑ w ∈ B, countTo G Y (a + 1) w := by
      rw [countTo_succ_neighbors]
      exact (sum_filter_add_sum_filter_not _ _ _).symm
    have hAsum : (∑ w ∈ A, countTo G Y (a + 1) w) ≤ A.card * Δ ^ (a + 1) := by
      calc
        _ ≤ ∑ _w ∈ A, Δ ^ (a + 1) :=
          sum_le_sum fun w _ => countTo_le Y Δ hΔ (a + 1) w
        _ = _ := by simp
    have hBsum : (∑ w ∈ B, countTo G Y (a + 1) w) ≤
        B.card * ((a + 1) * M * Δ ^ a) := by
      calc
        _ ≤ ∑ _w ∈ B, (a + 1) * M * Δ ^ a := by
          apply sum_le_sum
          intro w hw
          exact ih w (mem_filter.mp hw).2
        _ = _ := by simp
    calc
      countTo G Y (a + 2) v ≤
          A.card * Δ ^ (a + 1) + B.card * ((a + 1) * M * Δ ^ a) := by
        rw [hsplit]
        exact add_le_add hAsum hBsum
      _ ≤ M * Δ ^ (a + 1) + Δ * ((a + 1) * M * Δ ^ a) :=
        add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
      _ = (a + 2) * M * Δ ^ (a + 1) := by rw [pow_succ]; ring

/-- Many walks into a terminal set force membership in the iterated threshold
set, and therefore supply the starting point for greedy tree embedding. -/
theorem mem_rich_of_many (Y : Finset V) (M Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (a : ℕ) (v : V)
    (h : (a + 1) * M * Δ ^ a < countTo G Y (a + 1) v) :
    v ∈ rich G Y M (a + 1) := by
  by_contra hv
  exact (not_lt_of_ge (countTo_le_of_not_rich Y M Δ hΔ a v hv)) h

/-- Common-prefix pigeonhole, without any division or nonzero-degree
assumption. More than `Δ^p L` walks leave a prefix whose terminal vertex has
more than `L` continuations. The prefix itself is supplied as data. -/
theorem exists_large_tail (Y : Finset V) (Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (p h L : ℕ) (v : V)
    (hmany : Δ ^ p * L < countTo G Y (p + h) v) :
    ∃ q : From G p v, L < countTo G Y h q.val.finish := by
  induction p generalizing v with
  | zero =>
    refine ⟨(fromZeroEquiv G v).symm (), ?_⟩
    simpa [fromZeroEquiv, finish] using hmany
  | succ p ih =>
    have hw : ∃ w ∈ G.neighborFinset v,
        Δ ^ p * L < countTo G Y (p + h) w := by
      by_contra hw
      push Not at hw
      have hb : countTo G Y (p + 1 + h) v ≤ Δ ^ (p + 1) * L := by
        rw [show p + 1 + h = (p + h) + 1 by omega, countTo_succ_neighbors]
        calc
          _ ≤ ∑ _w ∈ G.neighborFinset v, Δ ^ p * L := sum_le_sum hw
          _ = G.degree v * (Δ ^ p * L) := by simp
          _ ≤ Δ * (Δ ^ p * L) := Nat.mul_le_mul_right _ (hΔ v)
          _ = Δ ^ (p + 1) * L := by rw [pow_succ']; ring
      exact (not_lt_of_ge hb) hmany
    obtain ⟨w, hw, hw'⟩ := hw
    obtain ⟨q, hq⟩ := ih w hw'
    refine ⟨⟨cons v q.val ?_, rfl⟩, ?_⟩
    · rw [q.property]
      exact (G.mem_neighborFinset v w).mp hw
    · simpa using hq

/-- The common-prefix step followed by the walk-threshold lemma. -/
theorem exists_rich_tail (Y : Finset V) (M Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (p a : ℕ) (v : V)
    (hmany : Δ ^ p * ((a + 1) * M * Δ ^ a) <
      countTo G Y (p + (a + 1)) v) :
    ∃ q : From G p v, q.val.finish ∈ rich G Y M (a + 1) := by
  obtain ⟨q, hq⟩ := exists_large_tail Y Δ hΔ p (a + 1)
    ((a + 1) * M * Δ ^ a) v hmany
  exact ⟨q, mem_rich_of_many Y M Δ hΔ a q.val.finish hq⟩

end FWalk
end Erdos571.Upper
