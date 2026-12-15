import Submission.GPY.ShiftedTotient
import Submission.GPY.CollisionCounting

/-!
# Reduced wheel classes with a distance congruence

A distance congruence modulo a modulus coprime to the wheel is independent
of reducedness modulo the wheel.  The full period has exactly `φ(W)` such
classes; counting each class in a finite initial interval gives the main
term with the correct `φ(W)/W` density and an explicit boundary term.
-/

open Finset
open scoped BigOperators

namespace Maynard.ReducedCounting

open GPY.IndependentCRT GPY.ShiftedTotient GPY.RootCRT GPY.ResidueCounts
open GPY.SingularBoxes GPY.SingularCollision GPY.CollisionCounting

/-- A single congruence class has one representative in a positive complete
residue system. -/
theorem card_classes_modEq (m a : ℕ) (hm : 0 < m) :
    (classes m (fun r => r ≡ a [MOD m])).card = 1 := by
  classical
  have heq : classes m (fun r => r ≡ a [MOD m]) = {a % m} := by
    ext r
    simp only [classes, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hmod⟩
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using hmod
    · intro hr
      subst r
      exact ⟨Nat.mod_lt _ hm, Nat.mod_modEq _ _⟩
  rw [heq]
  simp

/-- The reduced-residue/distance-congruence condition occupies exactly
`φ(W)` classes in a complete period `W*m`. -/
theorem card_reduced_distance_period (W v m a : ℕ) (hm : 0 < m)
    (hcop : Nat.Coprime W m) :
    (mixedClasses W m (fun s => Nat.Coprime (s + v) W)
      (fun s => s ≡ a [MOD m])).card = W.totient := by
  have hP : ∀ s, Nat.Coprime (s % W + v) W ↔ Nat.Coprime (s + v) W :=
    fun s => shifted_coprime_mod_iff s W v
  have hQ : ∀ s, (s % m ≡ a [MOD m]) ↔ (s ≡ a [MOD m]) := by
    intro s
    simp only [Nat.ModEq, Nat.mod_mod]
  have h := card_mixedClasses W m hcop (fun s => Nat.Coprime (s + v) W)
    (fun s => s ≡ a [MOD m]) hP hQ
  have hfirst : (classes W (fun s => Nat.Coprime (s + v) W)).card = W.totient :=
    card_shiftedReduced W v
  rw [hfirst, card_classes_modEq m a hm] at h
  simpa using h

/-- Finite initial-interval count, uniform in the shift and in any modulus
coprime to the wheel. -/
theorem reduced_distance_count_le (H W v m a : ℕ)
    (hW : 0 < W) (hm : 0 < m) (hcop : Nat.Coprime W m) :
    (((Finset.range H).filter (fun s => Nat.Coprime (v + s) W ∧
      m ∣ Nat.dist s a)).card : ℝ) ≤
      (W.totient : ℝ) * ((H : ℝ) / ((W : ℝ) * (m : ℝ)) + 1) := by
  classical
  let P : ℕ → Prop := fun s => Nat.Coprime (s + v) W
  let Q : ℕ → Prop := fun s => s ≡ a [MOD m]
  let T := mixedClasses W m P Q
  let M := W * m
  have hM : 0 < M := Nat.mul_pos hW hm
  have hP : ∀ s, P (s % W) ↔ P s := fun s => shifted_coprime_mod_iff s W v
  have hQ : ∀ s, Q (s % m) ↔ Q s := by
    intro s
    simp [Q, Nat.ModEq]
  have hPM (s : ℕ) : P (s % M) ↔ P s := by
    calc
      P (s % M) ↔ P ((s % M) % W) := (hP _).symm
      _ ↔ P (s % W) := by rw [Nat.mod_mod_of_dvd _ (dvd_mul_right W m)]
      _ ↔ P s := hP s
  have hQM (s : ℕ) : Q (s % M) ↔ Q s := by
    calc
      Q (s % M) ↔ Q ((s % M) % m) := (hQ _).symm
      _ ↔ Q (s % m) := by rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m W)]
      _ ↔ Q s := hQ s
  have hT (s : ℕ) : s % M ∈ T ↔ P s ∧ Q s := by
    have hlt : s % M < W * m := Nat.mod_lt s hM
    simp only [T, mixedClasses, Finset.mem_filter, Finset.mem_range, hlt, true_and, hPM, hQM]
  have hcount : (((Finset.range H).filter (fun s => Nat.Coprime (v + s) W ∧
      m ∣ Nat.dist s a)).card : ℝ) =
      ∑ r ∈ T, (residueCount H M r : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    calc
      _ = ∑ s ∈ Finset.range H, if P s ∧ Q s then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro s hs
        simp only [P, Q, Nat.add_comm v s, modEq_iff_dvd_dist]
      _ = ∑ s ∈ Finset.range H, ∑ r ∈ T,
          if s % M = r then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [Finset.sum_ite_eq]
        simp only [hT]
      _ = ∑ r ∈ T, ∑ s ∈ Finset.range H,
          if s ≡ r [MOD M] then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r hr
        have hrlt : r < M := by
          have hr' : r < W * m ∧ P r ∧ Q r := by
            simpa only [T, mixedClasses, Finset.mem_filter, Finset.mem_range] using hr
          exact hr'.1
        apply Finset.sum_congr rfl
        intro s hs
        simp only [Nat.ModEq, Nat.mod_eq_of_lt hrlt]
      _ = _ := by simp only [← residueCount_eq_sum]
  rw [hcount]
  calc
    _ ≤ ∑ _r ∈ T, ((H : ℝ) / (M : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro r hr
      exact residueCount_le H M r hM
    _ = _ := by
      have hc : T.card = W.totient := card_reduced_distance_period W v m a hm hcop
      simp only [Finset.sum_const, nsmul_eq_mul, hc, M, Nat.cast_mul]

/-- In particular, reduced classes alone have the expected density with an
explicit boundary at most `φ(W)`. -/
theorem reduced_count_le (H W v : ℕ) (hW : 0 < W) :
    (((Finset.range H).filter (fun s => Nat.Coprime (v + s) W)).card : ℝ) ≤
      (W.totient : ℝ) * ((H : ℝ) / (W : ℝ) + 1) := by
  simpa using reduced_distance_count_le H W v 1 0 hW (by norm_num) (by simp)

#print axioms card_classes_modEq
#print axioms card_reduced_distance_period
#print axioms reduced_distance_count_le
#print axioms reduced_count_le

end Maynard.ReducedCounting
