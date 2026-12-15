import Submission.W.Find
import Submission.W.Lay

/-! Limits of empirical averages. Ranks on each curve are cycled in order. -/
noncomputable section
namespace Erdos104.T
open Erdos104 D A M W Filter Topology

structure Time where
  F : Ultrafilter ℕ
  top : (F : Filter ℕ) ≤ atTop

abbrev Time.U (t : Time) := (t.F : Filter ℕ)

abbrev time0 : Time := ⟨hyperfilter ℕ, Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite⟩

/-- Limit along the fixed ultrafilter. -/
abbrev limU (t : Time) {X : Type} [TopologicalSpace X] [Nonempty X] (f : ℕ → X) := limUnder t.U f

def Bd (t : Time) {X : Type} [Norm X] (f : ℕ → X) : Prop := ∃ C, ∀ᶠ i in t.U, ‖f i‖ ≤ C

theorem Bd.tend {t : Time} {X : Type} [NormedAddCommGroup X] [ProperSpace X] {f : ℕ → X} (h : Bd t f) :
    Tendsto f t.U (𝓝 (limU t f)) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨l,_,hl⟩ := (isCompact_closedBall (0:X) C).ultrafilter_le_nhds' (t.F.map f)
    (show ∀ᶠ i in t.U, f i ∈ Metric.closedBall (0:X) C by simpa using hC)
  have ht : Tendsto f t.U (𝓝 l) := hl
  rwa [limU,ht.limUnder_eq]

lemma Bd.of_le {t : Time} {f : ℕ → ℝ} (h : ∀ᶠ i in t.U, 0 ≤ f i)
    {C : ℝ} (h' : ∀ᶠ i in t.U, f i ≤ C) : Bd t f :=
  ⟨C,(h.and h').mono fun _ hi => by rw [Real.norm_eq_abs, abs_of_nonneg hi.1]; exact hi.2⟩

structure Clock where
  P : Finset Pair
  step : Pair → Pair
  bij : Set.BijOn step ↑P ↑P
  m : ℝ
  pos : 0 < m

def Clock.avg (c : Clock) (f : Pair → ℝ) := (∑ p ∈ c.P, f p)/c.m

structure Stream where
  time : Time
  c : ℕ → Clock

instance : CoeFun Stream (fun _ => ℕ → Clock) := ⟨Stream.c⟩
abbrev Stream.U (s : Stream) := s.time.U
lemma Stream.Utop (s : Stream) : s.U ≤ atTop := s.time.top

abbrev Pay := ℕ → Pair → ℝ

def Limited (s : Stream) : Prop := ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in s.U, ((s i).P.card:ℝ) ≤ B*(s i).m

def Bounded (s : Stream) (f : Pay) :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in s.U, ∀ p ∈ (s i).P, |f i p| ≤ B

def Slow (s : Stream) (f : Pay) : Prop :=
  Tendsto (fun i => (s i).avg fun p => |f i ((s i).step p)-f i p|) s.U (𝓝 0)

/-- An upper bound by a bounded difference and a small total error. -/
def Cheap (s : Stream) (g : Pay) := ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
  ∀ᶠ i in s.U, ∃ b : Pair → ℝ, (∀ p ∈ (s i).P, |b p| ≤ L) ∧
    (s i).avg (fun p => max (g i p - (b p - b ((s i).step p))) 0) ≤ ε

def Capped (s : Stream) (C g : Pay) := ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
  ∀ᶠ i in s.U, ∃ b : Pair → ℝ, ∀ p ∈ (s i).P,
    |b p| ≤ L ∧ g i p ≤ b p - b ((s i).step p) + ε * C i p

def Quiet (s : Stream) (C g : Pay) := Capped s C g ∧ Capped s C (-g)

def Budget (s : Stream) (C : Pay) :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ i in s.U, (s i).avg (C i) ≤ B ∧ ∀ p ∈ (s i).P, 1 ≤ C i p

def flag (F : Finset Pair) (p : Pair) : ℝ := if p ∈ F then 1 else 0

def dots (e : Edge) : Finset Pair :=
  pairs (Finset.univ.image (v e))

def marked (E : System) := E.biUnion dots

structure Live (s : Stream) (E : ℕ → System) (A : ℕ → Finset Pair) (τ : ℝ) : Prop where
  freq : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in s.U, δ * (s i).m ≤ (E i).card
  sub : ∀ᶠ i in s.U, marked (E i) ⊆ A i ∧ A i ⊆ (s i).P
  slow : Slow s (fun i => flag (A i))
  low : Cheap s (fun i p => τ * flag (A i) p - flag (marked (E i)) p)

end Erdos104.T
