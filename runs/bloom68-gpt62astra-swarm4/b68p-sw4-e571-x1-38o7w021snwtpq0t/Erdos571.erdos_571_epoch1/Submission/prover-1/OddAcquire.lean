import Submission.OddSpineSchedule
import Submission.OddSPRows
import Submission.HostRefine

/-! Interfaces between the finite odd moves, persistent path refinement and the backward spine schedule.
The width and dense refinement are chosen before the *arbitrary* finite taboo cap and lift amplitude. -/
namespace Erdos571.OddAcquire
open Filter Function Finset SimpleGraph OddSpine
noncomputable section

open scoped Classical in
def shore (S : HostSeq) (i : ℕ) (b : Bool) : Finset (Fin (S.n i)) := univ.filter (fun x ↦ S.color i x = b)
theorem mem_shore {S : HostSeq} {i : ℕ} {b : Bool} {x : Fin (S.n i)} : x ∈ shore S i b ↔ S.color i x = b := by
  classical
  simp [shore]

variable {V : Type*}
inductive Kind | naked | pair | buffer | exactStar
  deriving DecidableEq
/-- Fixed-width local oracle. Input nbs in H, output in K. `R` is written from the
retained parent (also for ExactStar). Later `Pair` reverses the exact-star promise. -/
def Oracle (kind : Kind) (H K : SimpleGraph V) (S : Finset V) (R : V → V → Prop) (r q M t cap : ℕ) : Prop :=
  match kind with
  | .naked => NakedOracle H K S R r M t cap
  | .pair => PairOracle H K S R r q M t cap
  | .buffer => ∀ (w : V) (p : Fin M ↪ V), (∀ i, H.Adj w (p i)) → (∀ i, p i ∈ S) →
      ∀ W : Finset V, W.card ≤ cap → w ∈ W → (∀ i, p i ∈ W) →
        ∃ ι : Fin t ↪ Fin M, Nonempty (OddStep.Buffer K S W (fun i => p (ι i)) R r q)
  | .exactStar => ∀ (w : V) (p : Fin M ↪ V), (∀ i, H.Adj w (p i)) → (∀ i, p i ∈ S) →
      ∀ W : Finset V, W.card ≤ cap → w ∈ W → (∀ i, p i ∈ W) →
        ∃ ι : Fin t ↪ Fin M, Nonempty (OddStep.FreshStar K S W (fun i => p (ι i)) R)

/-- Acquire one local move, at arbitrary final rich amplitude and arbitrary current taboo cap.
Nothing is assumed about a partial target embedding. -/
def Acquires (kind : Kind) (S : HostSeq) (b : Bool) (j r q : ℕ) : Prop :=
  ∀ t, 0 < t → ∃ (F : S.Ref) (M : ℕ), 0 < M ∧ ∀ amp cap : ℕ, ∀ᶠ i in atTop,
    Oracle kind (F.val.G i) (S.G (F.val.index i)) (shore S (F.val.index i) b)
      (SP.Rich (S.G (F.val.index i)) j amp) r q M t cap

/-- One finite host expansion: actual path-level data, with short caps in `HighStars`
independent of current amplitude. Here the degree coefficient is exactly 1, as in HostSeq.
Both ends are on the active shore because these moves are for *even* j. -/
structure Table (s : OddKernel.Split) (h j amp P Mi Mh B d : ℕ) (G H : SimpleGraph V) (S : Finset V) where
  len : j = s.extra+1+h
  paths : Finset (SP.Path G j)
  oriented : OddSPRows.Oriented paths S (by have := len; omega)
  phase : ∀ p ∈ paths, p.finish ∈ S
  red : ∀ p ∈ paths, SP.Rich G j amp p.start p.finish
  high : OddSPRows.HighStars len paths S oriented red H 1 d P Mi Mh B
  degree : ∀ v, Nat.card (G.neighborSet v) ≤ d

/-- A single common dense refinement providing finite tables at amplitude tending to infinity.
No positivity of ambient n at every index is needed. -/
structure Tables (S : HostSeq) (b : Bool) (s : OddKernel.Split) (h j : ℕ) where
  ref : S.Ref
  P : ℕ
  Mi : ℕ
  Mh : ℕ
  B : ℕ
  P_pos : 0 < P
  available : ∀ᶠ i in atTop,
    Nonempty (Table s h j i P Mi Mh B (S.D (ref.val.index i)) (S.G (ref.val.index i))
      (ref.val.G i) (shore S (ref.val.index i) b))
end
end Erdos571.OddAcquire
