import Submission.Maynard.CollisionKernel

/-!
# Separating the directed collision divisors

A directed edge divisor constrains one coordinate of each of the two
coefficient vectors.  Taking the lcm of outgoing (respectively incoming)
edge divisors with the ordinary Selberg divisor gives two independent
coordinatewise divisibility conditions.  This module proves that exact
finite change of variables and a reusable bilinear sum rearrangement.
-/

open Finset
open scoped BigOperators

namespace Maynard.CollisionCoordinates

open Maynard.CoefficientSupport Maynard.CollisionKernel

/-- Lcm of the divisors on edges leaving a coordinate. -/
noncomputable def outgoing {k : ℕ} (s : Edge k → ℕ) (i : Fin k) : ℕ := by
  classical
  exact Finset.univ.lcm (fun a : Edge k => if a.val.1 = i then s a else 1)

/-- Lcm of the divisors on edges entering a coordinate. -/
noncomputable def incoming {k : ℕ} (s : Edge k → ℕ) (i : Fin k) : ℕ := by
  classical
  exact Finset.univ.lcm (fun a : Edge k => if a.val.2 = i then s a else 1)

/-- Required divisor vector for the left coefficient. -/
noncomputable def leftRequired {k : ℕ} (u : Fin k → ℕ) (s : Edge k → ℕ) : Fin k → ℕ :=
  fun i => Nat.lcm (u i) (outgoing s i)

/-- Required divisor vector for the right coefficient. -/
noncomputable def rightRequired {k : ℕ} (u : Fin k → ℕ) (s : Edge k → ℕ) : Fin k → ℕ :=
  fun i => Nat.lcm (u i) (incoming s i)

/-- The independent left and right divisibility conditions exactly encode
the original diagonal divisor and all directed collision divisors. -/
theorem required_dvd_iff {k : ℕ} (u d e : Fin k → ℕ) (s : Edge k → ℕ) :
    VectorDvd (leftRequired u s) d ∧ VectorDvd (rightRequired u s) e ↔
      VectorDvd u d ∧ VectorDvd u e ∧ EdgeDivides s d e := by
  classical
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact (Nat.dvd_lcm_left _ _).trans (hl i)
    · intro i
      exact (Nat.dvd_lcm_left _ _).trans (hr i)
    · intro a
      have ho : s a ∣ outgoing s a.val.1 := by
        unfold outgoing
        have hh := Finset.dvd_lcm (s := Finset.univ)
          (f := fun b : Edge k => if b.val.1 = a.val.1 then s b else 1) (Finset.mem_univ a)
        simpa using hh
      have hi : s a ∣ incoming s a.val.2 := by
        unfold incoming
        have hh := Finset.dvd_lcm (s := Finset.univ)
          (f := fun b : Edge k => if b.val.2 = a.val.2 then s b else 1) (Finset.mem_univ a)
        simpa using hh
      exact ⟨ho.trans ((Nat.dvd_lcm_right _ _).trans (hl a.val.1)),
        hi.trans ((Nat.dvd_lcm_right _ _).trans (hr a.val.2))⟩
  · rintro ⟨hud, hue, hs⟩
    constructor
    · intro i
      apply Nat.lcm_dvd (hud i)
      unfold outgoing
      apply Finset.lcm_dvd
      intro a ha
      by_cases h : a.val.1 = i
      · simpa [h] using (h ▸ (hs a).1)
      · simp [h]
    · intro i
      apply Nat.lcm_dvd (hue i)
      unfold incoming
      apply Finset.lcm_dvd
      intro a ha
      by_cases h : a.val.2 = i
      · simpa [h] using (h ▸ (hs a).2)
      · simp [h]

/-- A completely general finite bilinear rearrangement. -/
theorem bilinear_rearrange {α β γ : Type*} (D : Finset α) (U : Finset β) (S : Finset γ)
    (w : β → γ → ℝ) (l r : β → γ → α → ℝ) :
    (∑ d ∈ D, ∑ e ∈ D, ∑ u ∈ U, ∑ s ∈ S,
      w u s * l u s d * r u s e) =
      ∑ u ∈ U, ∑ s ∈ S, w u s * (∑ d ∈ D, l u s d) * (∑ e ∈ D, r u s e) := by
  classical
  calc
    _ = ∑ d ∈ D, ∑ u ∈ U, ∑ e ∈ D, ∑ s ∈ S,
        w u s * l u s d * r u s e := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
    _ = ∑ d ∈ D, ∑ u ∈ U, ∑ s ∈ S, ∑ e ∈ D,
        w u s * l u s d * r u s e := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_comm]
    _ = ∑ u ∈ U, ∑ d ∈ D, ∑ s ∈ S, ∑ e ∈ D,
        w u s * l u s d * r u s e := by rw [Finset.sum_comm]
    _ = ∑ u ∈ U, ∑ s ∈ S, ∑ d ∈ D, ∑ e ∈ D,
        w u s * l u s d * r u s e := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro s hs
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]

/-- The all-one edge vector. -/
def trivialEdges {k : ℕ} : Edge k → ℕ := fun _ => 1

theorem trivialEdges_mem_box {k R : ℕ} (hR : 1 ≤ R) : trivialEdges ∈ edgeBox k R := by
  apply Fintype.mem_piFinset.mpr
  intro a
  exact Finset.mem_Icc.mpr ⟨le_rfl, hR⟩

theorem outgoing_trivial {k : ℕ} (i : Fin k) : outgoing (trivialEdges (k := k)) i = 1 := by
  classical
  unfold outgoing trivialEdges
  simp only [ite_self]
  apply Nat.dvd_one.mp
  apply Finset.lcm_dvd
  simp

theorem incoming_trivial {k : ℕ} (i : Fin k) : incoming (trivialEdges (k := k)) i = 1 := by
  classical
  unfold incoming trivialEdges
  simp only [ite_self]
  apply Nat.dvd_one.mp
  apply Finset.lcm_dvd
  simp

theorem required_trivial {k : ℕ} (u : Fin k → ℕ) :
    leftRequired u trivialEdges = u ∧ rightRequired u trivialEdges = u := by
  constructor <;> funext i <;> simp [leftRequired, rightRequired, outgoing_trivial, incoming_trivial]

theorem edgeMu_trivial {k : ℕ} : edgeMu (trivialEdges (k := k)) = 1 := by
  simp [edgeMu, trivialEdges, ArithmeticFunction.moebius_apply_one]

#print axioms required_dvd_iff
#print axioms bilinear_rearrange
#print axioms trivialEdges_mem_box
#print axioms required_trivial
#print axioms edgeMu_trivial

end Maynard.CollisionCoordinates
