import Submission.ThetaFamilyLower

/-!
# The two-thread cycle inside a theta graph

The first two paths of a theta graph form a cycle of length `2k`.  We give
an actual non-induced graph embedding for every `k ≥ 2` and `p ≥ 2`, with
an explicit cyclic vertex ordering.  This also lets any available even-cycle
lower bound transfer to the corresponding theta graphs.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571ThetaFamily

/-- An edge of a finite cycle either joins consecutive natural labels or
is the wraparound edge. -/
theorem cycle_adj_nat {m : ℕ} (hm : 2 ≤ m) (u v : Fin m)
    (h : (SimpleGraph.cycleGraph m).Adj u v) :
    u.val+1 = v.val ∨ v.val+1 = u.val ∨
      (u.val = 0 ∧ v.val+1 = m) ∨ (v.val = 0 ∧ u.val+1 = m) := by
  haveI : NeZero m := ⟨by omega⟩
  have hone : (1 : Fin m).val = 1 := by
    change 1 % m = 1
    exact Nat.mod_eq_of_lt (by omega)
  have step (a b : Fin m) (hab : (a-b).val = 1) :
      b.val+1 = a.val ∨ (a.val = 0 ∧ b.val+1 = m) := by
    have hsub : a-b = (1 : Fin m) := by
      apply Fin.ext
      simpa only [hone] using hab
    have hadd : a = 1 + b := (sub_eq_iff_eq_add).mp hsub
    have hv := congrArg Fin.val hadd
    simp only [Fin.val_add, hone] at hv
    by_cases hlt : b.val+1 < m
    · left
      rw [Nat.add_comm, Nat.mod_eq_of_lt hlt] at hv
      exact hv.symm
    · right
      have hlast : b.val+1 = m := by have := b.isLt; omega
      rw [Nat.add_comm, hlast, Nat.mod_self] at hv
      exact ⟨hv, hlast⟩
  rcases SimpleGraph.cycleGraph_adj'.mp h with h | h
  · rcases step u v h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases step v u h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))

/-- Position on the chosen thread while traversing the cycle. -/
def cyclePosition (k : ℕ) (hk : 2 ≤ k) (z : Fin (2*k)) : Fin (k+1) :=
  if h : z.val ≤ k then ⟨z.val, by omega⟩ else ⟨2*k-z.val, by have := z.isLt; omega⟩

/-- Choose the first thread on the outward half and the second on the
return half. -/
def cycleThread (k p : ℕ) (hp : 2 ≤ p) (z : Fin (2*k)) : Fin p :=
  if z.val ≤ k then ⟨0, by omega⟩ else ⟨1, by omega⟩

/-- The explicit cyclic labelling of the two-thread subgraph. -/
noncomputable def cycleMap (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (z : Fin (2*k)) : ThetaVertex k p :=
  thread k hk p (cycleThread k p hp z) (cyclePosition k hk z)

/-- The cyclic vertex ordering has no repetition. -/
theorem cycleMap_injective (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p) :
    Function.Injective (cycleMap k hk p hp) := by
  intro u v huv
  have h := (thread_eq_iff k hk p _ _ _ _).mp huv
  have hpos := congrArg Fin.val h.1
  have hu := u.isLt
  have hv := v.isLt
  apply Fin.ext
  by_cases hu' : u.val ≤ k <;> by_cases hv' : v.val ≤ k
  · simp [cyclePosition, hu', hv'] at hpos
    omega
  · simp [cyclePosition, hu', hv'] at hpos
    have hh := h.2
    simp [cyclePosition, cycleThread, hu', hv', Fin.ext_iff] at hh
    omega
  · simp [cyclePosition, hu', hv'] at hpos
    have hh := h.2
    simp [cyclePosition, cycleThread, hu', hv', Fin.ext_iff] at hh
    omega
  · simp [cyclePosition, hu', hv'] at hpos
    omega

/-- Consecutive natural cycle labels are joined by a theta edge. -/
theorem cycleMap_adj_of_succ (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (u v : Fin (2*k)) (hs : u.val+1 = v.val) :
    (theta k hk p).Adj (cycleMap k hk p hp u) (cycleMap k hk p hp v) := by
  let i₀ : Fin p := ⟨0, by omega⟩
  let i₁ : Fin p := ⟨1, by omega⟩
  by_cases hu : u.val ≤ k
  · by_cases hv : v.val ≤ k
    · refine (theta_adj_iff k hk p _ _).mpr
        ⟨i₀, cyclePosition k hk u, cyclePosition k hk v, ?_, ?_, ?_⟩
      · rw [SimpleGraph.pathGraph_adj]
        simp only [cyclePosition, hu, hv, ↓reduceDIte, Fin.val_mk]
        omega
      · simp [cycleMap, cycleThread, hu, i₀]
      · simp [cycleMap, cycleThread, hv, i₀]
    · have hupos : cyclePosition k hk u = ⟨k, by omega⟩ := by
        apply Fin.ext
        simp only [cyclePosition, hu, ↓reduceDIte, Fin.val_mk]
        omega
      refine (theta_adj_iff k hk p _ _).mpr
        ⟨i₁, cyclePosition k hk u, cyclePosition k hk v, ?_, ?_, ?_⟩
      · rw [SimpleGraph.pathGraph_adj]
        simp only [cyclePosition, hu, hv, ↓reduceDIte, Fin.val_mk]
        have hvlt := v.isLt
        omega
      · simpa only [cycleMap, cycleThread, hu, ↓reduceIte, hupos, i₀, i₁] using
          (thread_last_eq k hk p i₁ i₀)
      · simp [cycleMap, cycleThread, hv, i₁]
  · have hv : ¬ v.val ≤ k := by omega
    refine (theta_adj_iff k hk p _ _).mpr
      ⟨i₁, cyclePosition k hk u, cyclePosition k hk v, ?_, ?_, ?_⟩
    · rw [SimpleGraph.pathGraph_adj]
      simp only [cyclePosition, hu, hv, ↓reduceDIte, Fin.val_mk]
      have hvlt := v.isLt
      omega
    · simp [cycleMap, cycleThread, hu, i₁]
    · simp [cycleMap, cycleThread, hv, i₁]

/-- The wraparound cycle edge joins the first vertex of thread 2 to its
first internal vertex. -/
theorem cycleMap_adj_of_wrap (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (u v : Fin (2*k)) (hu0 : u.val = 0) (hvlast : v.val+1 = 2*k) :
    (theta k hk p).Adj (cycleMap k hk p hp u) (cycleMap k hk p hp v) := by
  let i₀ : Fin p := ⟨0, by omega⟩
  let i₁ : Fin p := ⟨1, by omega⟩
  have hu : u.val ≤ k := by omega
  have hv : ¬ v.val ≤ k := by omega
  have hupos : cyclePosition k hk u = ⟨0, by omega⟩ := by
    apply Fin.ext
    simp only [cyclePosition, hu, ↓reduceDIte, Fin.val_mk]
    exact hu0
  refine (theta_adj_iff k hk p _ _).mpr
    ⟨i₁, cyclePosition k hk u, cyclePosition k hk v, ?_, ?_, ?_⟩
  · rw [SimpleGraph.pathGraph_adj]
    simp only [cyclePosition, hu, hv, ↓reduceDIte, Fin.val_mk]
    omega
  · simpa only [cycleMap, cycleThread, hu, ↓reduceIte, hupos, i₀, i₁] using
      (thread_first_eq k hk p i₁ i₀)
  · simp [cycleMap, cycleThread, hv, i₁]

/-- Every cycle edge maps to an actual edge in the union of the two threads. -/
theorem cycleMap_adj (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (u v : Fin (2*k)) (h : (SimpleGraph.cycleGraph (2*k)).Adj u v) :
    (theta k hk p).Adj (cycleMap k hk p hp u) (cycleMap k hk p hp v) := by
  rcases cycle_adj_nat (by omega : 2 ≤ 2*k) u v h with h | h | h | h
  · exact cycleMap_adj_of_succ k hk p hp u v h
  · exact (cycleMap_adj_of_succ k hk p hp v u h).symm
  · exact cycleMap_adj_of_wrap k hk p hp u v h.1 h.2
  · exact (cycleMap_adj_of_wrap k hk p hp v u h.1 h.2).symm

/-- For every length and every `p ≥ 2`, the theta graph contains the
ordinary even cycle `C_{2k}`. -/
noncomputable def cycleCopy (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p) :
    (SimpleGraph.cycleGraph (2*k)).Copy (theta k hk p) where
  toHom := ⟨cycleMap k hk p hp, by
    intro u v h
    exact cycleMap_adj k hk p hp u v h⟩
  injective' := cycleMap_injective k hk p hp

theorem cycle_contained_theta (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p) :
    (SimpleGraph.cycleGraph (2*k)).IsContained (theta k hk p) := ⟨cycleCopy k hk p hp⟩

theorem cycle_contained_thetaFin (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p) :
    (SimpleGraph.cycleGraph (2*k)).IsContained (thetaFin k hk p) :=
  (cycle_contained_theta k hk p hp).trans ⟨(thetaFinIso k hk p).toCopy⟩

/-- The cycle lower bound is monotone in the forbidden graph. -/
theorem cycle_extremal_le_theta (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2*k)) ≤
      SimpleGraph.extremalNumber n (thetaFin k hk p) :=
  (cycle_contained_thetaFin k hk p hp).extremalNumber_le

/-- Any eventual lower bound for the `2k`-cycle immediately gives the same
lower bound for every theta graph with at least two paths. -/
theorem theta_lower_from_cycle (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (hcycle : (fun n : ℕ => (n : ℝ)^(1+1/(k : ℝ))) =O[atTop]
      (fun n : ℕ => (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2*k)) : ℝ))) :
    (fun n : ℕ => (n : ℝ)^(1+1/(k : ℝ))) =O[atTop]
      (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ)) := by
  apply hcycle.trans
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [] with n
  have hm : (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2*k)) : ℝ) ≤
      (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ) := by
    exact_mod_cast cycle_extremal_le_theta k hk p hp n
  have h₁ : (0 : ℝ) ≤ SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2*k)) := Nat.cast_nonneg _
  have h₂ : (0 : ℝ) ≤ SimpleGraph.extremalNumber n (thetaFin k hk p) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂, one_mul] using hm

end E571ThetaFamily
