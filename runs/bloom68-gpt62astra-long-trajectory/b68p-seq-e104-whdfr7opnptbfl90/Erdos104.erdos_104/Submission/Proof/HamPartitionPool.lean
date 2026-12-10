import Submission.Proof.HamPartitionStages

/-! # Finite-pool readout

Pool labels, rather than coordinate values, identify occurrences. Repeated
points keep their full multiplicity; weights need only be nonnegative on
the specified pool. The wall and all open bins account for exactly the input
mass. The bound on occupied bins is not a bound on connected components.
-/
namespace HamPartition
noncomputable section
open MvPolynomial
open scoped Classical
variable {I : Type*} {d n D scale : ℕ}

def leafPool (P : Finset I) (x : I → V d) (f : Fin n → Poly d) (b : Bin n) : Finset I :=
  P.filter fun i => x i ∈ leaf f b

def wallPool (P : Finset I) (x : I → V d) (f : Fin n → Poly d) : Finset I :=
  P.filter fun i => eval (x i) (wall f) = 0

def occupied (P : Finset I) (x : I → V d) (f : Fin n → Poly d) : Finset (Bin n) :=
  Finset.univ.filter fun b => (leafPool P x f b).Nonempty

theorem occupied_le (P : Finset I) (x : I → V d) (f : Fin n → Poly d) :
    (occupied P x f).card ≤ 2^n := by simpa [Bin] using (occupied P x f).card_le_univ

theorem pool_assignment (P : Finset I) (x : I → V d) (f : Fin n → Poly d) {i : I} (hi : i ∈ P) :
    i ∉ wallPool P x f ↔ ∃! b, i ∈ leafPool P x f b := by
  simpa [wallPool, leafPool, hi] using off_wall_iff_existsUnique f (x i)

/-- Accounting identity even for signed weights. -/
theorem pool_mass_exact (P : Finset I) (x : I → V d) (w : I → ℝ) (f : Fin n → Poly d) :
    (∑ i ∈ wallPool P x f, w i) + (∑ b, ∑ i ∈ leafPool P x f b, w i) = ∑ i ∈ P, w i := by
  simp only [wallPool, leafPool, Finset.sum_filter]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Bin n))) (t := P), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : eval (x i) (wall f) = 0 <;> simp [mem_leaf_iff, he]

/-- Checkable certificate with the *actual product polynomial* and strict-leaf mass bound. -/
structure IsPartition (P : Finset I) (x : I → V d) (w : I → ℝ) (f : Fin n → Poly d)
    (D scale : ℕ) : Prop where
  nonzero : wall f ≠ 0
  degree : (wall f).totalDegree ≤ D
  cap : ∀ b, (∑ i ∈ leafPool P x f b, w i) ≤ (∑ i ∈ P, w i) / (scale:ℝ)

private theorem mass_on_pool (P : Finset I) (x : I → V d) (w : I → ℝ) (f : Fin n → Poly d) (b : Bin n) :
    binMass (fun i : P => x i) (fun i : P => w i) f b = ∑ i ∈ leafPool P x f b, w i := by
  rw [leafPool, Finset.sum_filter]
  exact (Finset.sum_subtype P (fun _ => Iff.rfl) (fun i => if x i ∈ leaf f b then w i else 0)).symm

theorem Stage.toPool {P : Finset I} {x : I → V d} {w : I → ℝ}
    (S : Stage (fun i : P => x i) (fun i : P => w i) n D) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hs : 0 < scale) (hle : scale ≤ 2^n) : IsPartition P x w S.factor D scale := by
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun j _ => S.nz j), (totalDegree_finsetProd ..).trans S.deg, ?_⟩
  intro b
  have hc := S.cap b
  rw [mass_on_pool, ← Finset.sum_subtype P (fun _ => Iff.rfl) w] at hc
  have hm : 0 ≤ ∑ i ∈ leafPool P x S.factor b, w i :=
    Finset.sum_nonneg (fun i hi => hw i (Finset.mem_filter.mp hi).1)
  apply (le_div_iff₀ (Nat.cast_pos.mpr hs)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle : (scale:ℝ) ≤ (2:ℝ)^n) hm).trans hc

/-- An actual connected region in the complement also has mass at most the stated cap. -/
theorem IsPartition.preconnected_cap {P : Finset I} {x : I → V d} {w : I → ℝ} {f : Fin n → Poly d}
    (h : IsPartition P x w f D scale) (hw : ∀ i ∈ P, 0 ≤ w i) {s : Set (V d)} (hs : IsPreconnected s)
    (hoff : ∀ z ∈ s, eval z (wall f) ≠ 0) :
    (∑ i ∈ P.filter (fun i => x i ∈ s), w i) ≤ (∑ i ∈ P, w i) / (scale:ℝ) := by
  obtain ⟨b,hb⟩ := preconnected_subset_leaf f hs hoff
  refine (Finset.sum_le_sum_of_subset_of_nonneg (s := P.filter _) (t := leafPool P x f b) ?_ ?_).trans (h.cap b)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,hb (Finset.mem_filter.mp hi).2⟩
  · intro i hi _; exact hw i (Finset.mem_filter.mp hi).1

/-- Polynomial partition of a whole finite pool. In dimension `d`, use
`d * ⌈log₂ r⌉` factors and product degree at most `4*d²*r` to obtain strict
leaf mass `≤ N/r^d`. There is no loss when `N/r^d` is below one. -/
theorem finite_pool_partition (P : Finset I) (x : I → V d) (w : I → ℝ) (hw : ∀ i ∈ P, 0 ≤ w i)
    {r : ℕ} (hr : 0 < r) : ∃ f : Fin (steps d r) → Poly d, IsPartition P x w f (4*d^2*r) (r^d) := by
  obtain ⟨S⟩ := stages (fun i : P => x i) (fun i : P => w i) (fun i => hw _ i.property) hr
  exact ⟨S.factor, S.toPool hw (Nat.pow_pos hr) (steps_spec d r hr).1⟩

/-- Counting version: the natural-number division is floor division. -/
theorem finite_pool_count (P : Finset I) (x : I → V d) {r : ℕ} (hr : 0 < r) :
    ∃ f : Fin (steps d r) → Poly d, wall f ≠ 0 ∧ (wall f).totalDegree ≤ 4*d^2*r ∧
      (occupied P x f).card ≤ 2^steps d r ∧ ∀ b, (leafPool P x f b).card ≤ P.card / r^d := by
  obtain ⟨f,h⟩ := finite_pool_partition P x (fun _ => 1) (by simp) hr
  refine ⟨f, h.nonzero, h.degree, occupied_le .., fun b => (Nat.le_div_iff_mul_le (Nat.pow_pos hr)).mpr ?_⟩
  have hc := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pow_pos (n := d) hr) : (0:ℝ) < (r^d:ℕ))).mp (h.cap b)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  exact_mod_cast hc

end
end HamPartition
