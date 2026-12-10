import Submission.DyadicBlock
import Submission.LatticeBridge8

/-! # Turning primitive lattice approximations into distinct-subset-sum sets -/

open Filter Finset Matrix
open scoped Topology

namespace End13

theorem small_rows {n : ℕ} (C : ℝ) (a : ℕ → Fin (n+1) → ℤ) (u : Fin (n+1) → ℝ)
    (hs : ∀ g (v : Fin (n+1) → ℤ), (∀ i, (v i).natAbs < 2 ^ g) → a g ⬝ᵥ v = 0 → v = 0)
    (ht : ∀ i, Tendsto (fun g ↦ ((a g i).natAbs : ℝ) / ((2 : ℝ)^g)^n) atTop (𝓝 (u i)))
    (hu : ∀ i, u i < C) :
    ∃ (g M : ℕ), 0 < M ∧ DyadicBlock.Sep (a g) (2^g) ∧
      (∀ i, (a g i).natAbs ≤ M) ∧ ((M*2^(g-1) : ℕ) : ℝ) ≤ C*2^((n+1)*g) := by
  classical
  have he : ∀ᶠ g in atTop, ∀ i, ((a g i).natAbs : ℝ) / ((2 : ℝ)^g)^n < C :=
    eventually_all.2 fun i ↦ (ht i).eventually_lt_const (hu i)
  obtain ⟨g, hg, hga⟩ := ((eventually_ge_atTop 1).and he).exists
  let M := univ.sup fun i ↦ (a g i).natAbs
  have hM (i) : (a g i).natAbs ≤ M := Finset.le_sup (f := fun i ↦ (a g i).natAbs) (mem_univ i)
  obtain ⟨i, _, hi⟩ := univ.exists_mem_eq_sup univ_nonempty (fun i ↦ (a g i).natAbs)
  change M = _ at hi
  have hs' : DyadicBlock.Sep (a g) (2^g) := by
    intro z hz hsum
    have hb (i : _) : (z i).natAbs < 2^g := by
      have ht := hz i
      rw [← Int.natCast_natAbs] at ht
      exact_mod_cast ht
    have hz' : z = 0 := hs g z hb hsum
    simp [hz']
  have hMpos : 0 < M := by
    by_contra! hh
    have h0 (i) : a g i = 0 := Int.natAbs_eq_zero.mp (by have := hM i; omega)
    have hpow : (1 : ℤ) < ((2^g : ℕ) : ℤ) := by exact_mod_cast Nat.one_lt_two_pow (by omega : g ≠ 0)
    have h := hs' (fun _ ↦ 1) (by simpa using fun (_ : Fin (n+1)) ↦ hpow) (by simp [h0]) (0 : Fin (n+1))
    norm_num at h
  refine ⟨g, M, hMpos, hs', hM, ?_⟩
  have hLt : (M : ℝ) < C * ((2:ℝ)^g)^n := by
    rw [hi]; exact (div_lt_iff₀ (by positivity)).mp (hga i)
  push_cast
  calc (M : ℝ) * 2^(g-1) ≤ M * 2^g := by gcongr <;> norm_num
       _ ≤ (C * ((2:ℝ)^g)^n) * 2^g := by gcongr
       _ = C * 2^((n+1)*g) := by rw [mul_assoc, ← pow_mul, ← pow_add]; congr 2; ring

theorem refute (h : ∀ C : ℝ, 0 < C → ∃ (n : ℕ) (a : ℕ → Fin (n+1) → ℤ) (u : Fin (n+1) → ℝ),
    (∀ g (v : Fin (n+1) → ℤ), (∀ i, (v i).natAbs < 2 ^ g) → a g ⬝ᵥ v = 0 → v = 0) ∧
    (∀ i, Tendsto (fun g ↦ ((a g i).natAbs : ℝ) / ((2 : ℝ)^g)^n) atTop (𝓝 (u i))) ∧
    ∀ i, u i < C) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ),
      (A ⊆ Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) ↦ S.sum id).Injective) →
      N ≠ 0 → C * 2 ^ A.card < N) := by
  apply DyadicBlock.disproof_of_rows
  intro C hC
  obtain ⟨n, a, u, hs, ht, hu⟩ := h C hC
  obtain ⟨g, M, hM, hs', hle, hr⟩ := small_rows C a u hs ht hu
  exact ⟨n+1, g, M, a g, hM, hs', hle, hr⟩

/-- A family of integer column lattices of minimum height at least two and
    arbitrarily small normalized maximal minors supplies counterexamples. -/
theorem refute_of_lattices (h : ∀ C : ℝ, 0 < C → ∃ (n : ℕ) (K : Matrix (Fin (n+1)) (Fin n) ℤ),
    (∀ v ≠ 0, 2 ≤ ErdosLattice8.ht (K *ᵥ v)) ∧
    ∀ i : Fin (n+1), ((K.submatrix i.succAbove id).det.natAbs : ℝ) / 2^n < C) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ),
      (A ⊆ Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) ↦ S.sum id).Injective) →
      N ≠ 0 → C * 2 ^ A.card < N) := by
  apply refute
  intro C hC
  obtain ⟨n, K, hh, hK⟩ := h C hC
  obtain ⟨a, hs, ht⟩ := ErdosLattice8.dyadic_row_approx K (D:=2) (by decide) hh
  exact ⟨n, a, _, hs, ht, hK⟩

end End13
