import Submission.GraphCore

/-! Signed representatives for a rooted odd-cycle coloring and estimates along short walks. -/

namespace Erdos74Proof.RootedFactorAux

open SimpleGraph

universe u

/-- The cycle with signed labels `-D,...,D`. -/
def SignedAdj (D : ℕ) (a b : ℤ) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨
    (a = -(D : ℤ) ∧ b = D) ∨ (b = -(D : ℤ) ∧ a = D)

theorem signedAdj_symm {D : ℕ} {a b : ℤ} (h : SignedAdj D a b) :
    SignedAdj D b a := by
  unfold SignedAdj at *
  tauto

/-- Signed reduction modulo the length `2D+1` of the source cycle. -/
def signedRep (D : ℕ) (a : ℤ) : ℤ :=
  (a + D) % (2 * (D : ℤ) + 1) - D

theorem signedRep_bounds (D : ℕ) (a : ℤ) :
    -(D : ℤ) ≤ signedRep D a ∧ signedRep D a ≤ D := by
  have hp : 0 < 2 * (D : ℤ) + 1 := by omega
  have h0 := Int.emod_nonneg (a + D) (ne_of_gt hp)
  have h1 := Int.emod_lt_of_pos (a + D) hp
  unfold signedRep
  omega

@[simp] theorem signedRep_zero (D : ℕ) : signedRep D 0 = 0 := by
  have h : (D : ℤ) % (2 * (D : ℤ) + 1) = D :=
    Int.emod_eq_of_lt (by omega) (by omega)
  simp [signedRep, h]

theorem signedRep_period (D : ℕ) (a : ℤ) :
    signedRep D (a + (2 * (D : ℤ) + 1)) = signedRep D a := by
  unfold signedRep
  congr 1
  rw [show a + (2 * (D : ℤ) + 1) + D = (a + D) + (2 * (D : ℤ) + 1) by ring]
  simp

theorem signedRep_step (D : ℕ) (a : ℤ) :
    SignedAdj D (signedRep D a) (signedRep D (a + 1)) := by
  have hp : 0 < 2 * (D : ℤ) + 1 := by omega
  have h0 := Int.emod_nonneg (a + D) (ne_of_gt hp)
  have h1 := Int.emod_lt_of_pos (a + D) hp
  have hadd : (a + 1 + D) % (2 * (D : ℤ) + 1) =
      ((a + D) % (2 * (D : ℤ) + 1) + 1) % (2 * (D : ℤ) + 1) := by
    rw [show a + 1 + (D : ℤ) = (a + D) + 1 by ring]
    simp only [Int.add_emod, Int.emod_emod]
  by_cases hlt : (a + D) % (2 * (D : ℤ) + 1) < 2 * D
  · have hsmall : ((a + D) % (2 * (D : ℤ) + 1) + 1) % (2 * (D : ℤ) + 1) =
        (a + D) % (2 * (D : ℤ) + 1) + 1 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    unfold SignedAdj signedRep
    rw [hadd, hsmall]
    omega
  · have htop : (a + D) % (2 * (D : ℤ) + 1) = 2 * D := by omega
    unfold SignedAdj signedRep
    rw [hadd, htop, Int.emod_self]
    omega

theorem signedRep_cycleAdj (D : ℕ) (t : ℤ) {a b : ℤ}
    (h : CycleAdj (2 * D) a b) :
    SignedAdj D (signedRep D (a - t)) (signedRep D (b - t)) := by
  rcases h with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [← h, show a + 1 - t = (a - t) + 1 by ring]
    exact signedRep_step D (a - t)
  · rw [← h, show b + 1 - t = (b - t) + 1 by ring]
    exact signedAdj_symm (signedRep_step D (b - t))
  · have hs := signedAdj_symm (signedRep_step D (((2 * D : ℕ) : ℤ) - t))
    have heq : ((2 * D : ℕ) : ℤ) - t + 1 = (0 - t) + (2 * (D : ℤ) + 1) := by
      push_cast
      ring
    rw [heq, signedRep_period] at hs
    exact hs
  · have hs := signedRep_step D (((2 * D : ℕ) : ℤ) - t)
    have heq : ((2 * D : ℕ) : ℤ) - t + 1 = (0 - t) + (2 * (D : ℤ) + 1) := by
      push_cast
      ring
    rw [heq, signedRep_period] at hs
    exact hs

/-- Rotate a cycle coloring so that the specified root has signed label zero. -/
theorem exists_signed_coloring {V : Type u} (H : SimpleGraph V) (D : ℕ) (u : V)
    (hc : CycleColorable H (2 * D)) :
    ∃ s : V → ℤ, (∀ x, -(D : ℤ) ≤ s x ∧ s x ≤ D) ∧ s u = 0 ∧
      ∀ ⦃x y⦄, H.Adj x y → SignedAdj D (s x) (s y) := by
  obtain ⟨c, _, hc⟩ := hc
  refine ⟨fun x => signedRep D (c x - c u), ?_, ?_, ?_⟩
  · intro x
    exact signedRep_bounds D _
  · simp
  · intro x y hxy
    exact signedRep_cycleAdj D (c u) (hc hxy)

/-- Up to length `D`, a walk starting at signed label zero never crosses the wrap edge. -/
theorem signed_walk_estimate {V : Type u} {H : SimpleGraph V} {D : ℕ}
    (s : V → ℤ) (hs : ∀ ⦃x y⦄, H.Adj x y → SignedAdj D (s x) (s y))
    {u v : V} (p : H.Walk u v) (hu : s u = 0) (hp : p.length ≤ D) :
    -(p.length : ℤ) ≤ s v ∧ s v ≤ p.length ∧ s v % 2 = (p.length : ℤ) % 2 := by
  have hall : ∀ {a b : V} (q : H.Walk a b), s a = 0 → q.length ≤ D →
      -(q.length : ℤ) ≤ s b ∧ s b ≤ q.length ∧ s b % 2 = (q.length : ℤ) % 2 := by
    intro a b q
    induction q using SimpleGraph.Walk.concatRec with
    | @Hnil a =>
      intro ha hq
      simp [ha]
    | @Hconcat a b c q hbc ih =>
      intro ha hq
      have hlen : q.length + 1 ≤ D := by simpa using hq
      have he := ih ha (by omega)
      have hadj := hs hbc
      simp only [Walk.length_concat, Nat.cast_add, Nat.cast_one]
      unfold SignedAdj at hadj
      rcases hadj with hadj | hadj | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  exact hall p hu hp

/-- The reachable distance inherits the signed-label bounds and parity. -/
theorem signed_dist_estimate {V : Type u} {H : SimpleGraph V} {D : ℕ}
    (s : V → ℤ) (hs : ∀ ⦃x y⦄, H.Adj x y → SignedAdj D (s x) (s y))
    {u v : V} (hu : s u = 0) (hv : H.Reachable u v) (hd : H.dist u v ≤ D) :
    -(H.dist u v : ℤ) ≤ s v ∧ s v ≤ H.dist u v ∧
      s v % 2 = (H.dist u v : ℤ) % 2 := by
  obtain ⟨p, hp⟩ := hv.exists_walk_length_eq_dist
  simpa only [hp] using signed_walk_estimate s hs p hu (by omega)

end Erdos74Proof.RootedFactorAux
