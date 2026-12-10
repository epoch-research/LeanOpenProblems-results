import Submission.SparseHalf.SparseHalfReductions

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace SparseHalf
open Finset SparseHalfLocal
variable {V : Type*} [Fintype V]

noncomputable def mass (x : V → ℝ) : ℝ := ∑ v, x v
noncomputable def degree (G : SimpleGraph V) (x : V → ℝ) (v : V) : ℝ :=
  ∑ u, coeff G v u * x u
noncomputable def restrict (x : V → ℝ) (S : Finset V) : V → ℝ := by
  classical
  exact fun v ↦ if v ∈ S then x v else 0

lemma mass_add (x y : V → ℝ) : mass (fun v ↦ x v + y v) = mass x + mass y := by
  simp [mass, sum_add_distrib]
lemma mass_smul (x : V → ℝ) (c : ℝ) : mass (fun v ↦ c * x v) = c * mass x := by
  simp [mass, mul_sum]
lemma mass_nonneg {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : 0 ≤ mass x := sum_nonneg fun v _ ↦ hx v
lemma mass_mono {x y : V → ℝ} (h : ∀ v, x v ≤ y v) : mass x ≤ mass y :=
  sum_le_sum fun v _ ↦ h v
omit [Fintype V] in
lemma restrict_nonneg {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (S : Finset V) :
    ∀ v, 0 ≤ restrict x S v := by
  classical
  intro v
  simp only [restrict]
  split_ifs <;> simp_all
omit [Fintype V] in
lemma restrict_le {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (S : Finset V) :
    ∀ v, restrict x S v ≤ x v := by
  classical
  intro v
  simp only [restrict]
  split_ifs <;> simp_all
lemma mass_restrict (x : V → ℝ) (S : Finset V) : mass (restrict x S) = ∑ v ∈ S, x v := by
  classical
  simp [mass, restrict]
lemma degree_nonneg (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (v : V) :
    0 ≤ degree G x v := sum_nonneg fun u _ ↦ mul_nonneg (coeff_nonneg G v u) (hx u)
lemma degree_le_mass (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (v : V) :
    degree G x v ≤ mass x := by
  classical
  apply sum_le_sum
  intro u _
  by_cases h : G.Adj v u <;> simp [coeff, h, hx u]
lemma bilin_degree (G : SimpleGraph V) (x y : V → ℝ) :
    bilin G x y = ∑ v, x v * degree G y v := by
  unfold bilin degree
  simp only [mul_sum]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  ring
lemma bilin_nonneg (G : SimpleGraph V) {x y : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) : 0 ≤ bilin G x y := by
  rw [bilin_degree]
  exact sum_nonneg fun v _ ↦ mul_nonneg (hx v) (degree_nonneg G hy v)
lemma energy_nonneg (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    0 ≤ energy G x := div_nonneg (bilin_nonneg G hx hx) (by norm_num)
lemma bilin_mono (G : SimpleGraph V) {x y x' y' : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v)
    (hxx : ∀ v, x v ≤ x' v) (hyy : ∀ v, y v ≤ y' v) :
    bilin G x y ≤ bilin G x' y' := by
  unfold bilin
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hxx u) (coeff_nonneg G u v))
    (hyy v) (hy v) (mul_nonneg (coeff_nonneg G u v) ((hx u).trans (hxx u)))
lemma energy_mono (G : SimpleGraph V) {x y : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hxy : ∀ v, x v ≤ y v) : energy G x ≤ energy G y :=
  div_le_div_of_nonneg_right (bilin_mono G hx hx hxy hxy) (by norm_num)
lemma bilin_degree_le (G : SimpleGraph V) {x y : V → ℝ} {c : ℝ}
    (hy : ∀ v, 0 ≤ y v) (h : ∀ v, y v ≠ 0 → degree G x v ≤ c) :
    bilin G x y ≤ c * mass y := by
  rw [bilin_symm, bilin_degree, mass, mul_sum]
  apply sum_le_sum
  intro v _
  by_cases hz : y v = 0
  · simp [hz]
  · nlinarith [mul_le_mul_of_nonneg_left (h v hz) (hy v)]

lemma adjacent_degrees_le (G : SimpleGraph V) (hG : G.CliqueFree 3)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) {u v : V} (huv : G.Adj u v) :
    degree G x u + degree G x v ≤ mass x := by
  classical
  rw [degree, degree, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have hn : ¬ (G.Adj u z ∧ G.Adj v z) := by
    rintro ⟨huz, hvz⟩
    exact (G.isIndepSet_neighborSet_of_triangleFree hG z) huz.symm hvz.symm huv.ne huv
  by_cases hu : G.Adj u z <;> by_cases hv : G.Adj v z <;>
    simp_all [coeff]

noncomputable def neighbors (G : SimpleGraph V) (x : V → ℝ) (v : V) : V → ℝ :=
  fun u ↦ coeff G v u * x u
lemma neighbors_mass (G : SimpleGraph V) (x : V → ℝ) (v : V) :
    mass (neighbors G x v) = degree G x v := rfl
omit [Fintype V] in
lemma neighbors_nonneg (G : SimpleGraph V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (v u : V) : 0 ≤ neighbors G x v u :=
  mul_nonneg (coeff_nonneg G v u) (hx u)
omit [Fintype V] in
lemma neighbors_le (G : SimpleGraph V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (v u : V) : neighbors G x v u ≤ x u := by
  classical
  by_cases h : G.Adj v u <;> simp [neighbors, coeff, h, hx u]
lemma neighbors_energy (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (x : V → ℝ) (v : V) : energy G (neighbors G x v) = 0 := by
  apply energy_independent G (G.neighborSet v) _
    (G.isIndepSet_neighborSet_of_triangleFree hG v)
  intro u hu
  classical
  by_contra hn
  exact hu (by simp [neighbors, coeff, show ¬ G.Adj v u from hn])

/-- Weighted Mantel, proved directly using a vertex of maximum weighted degree. -/
theorem weighted_mantel (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) : energy G x ≤ (mass x)^2 / 4 := by
  classical
  by_cases hn : Nonempty V
  · obtain ⟨v, _, hv⟩ := Finset.exists_max_image (univ : Finset V) (degree G x) univ_nonempty
    let e := neighbors G x v
    let f := fun u ↦ x u - e u
    have he : ∀ u, 0 ≤ e u := neighbors_nonneg G hx v
    have hf : ∀ u, 0 ≤ f u := fun u ↦ sub_nonneg.mpr (neighbors_le G hx v u)
    have hsum : (fun u ↦ e u + f u) = x := by ext u; dsimp [f]; ring
    have hm : mass f = mass x - degree G x v := by
      simp [f, mass, sum_sub_distrib, ← neighbors_mass, e]
    have he0 : energy G e = 0 := neighbors_energy G hG x v
    have hen : energy G x ≤ bilin G x f := by
      have h1 := energy_add G e f
      rw [hsum, he0] at h1
      have h2 : bilin G x f = bilin G e f + 2 * energy G f := by
        rw [← hsum, bilin_add_left]
        unfold energy
        ring
      linarith [energy_nonneg G hf]
    have hb : bilin G x f ≤ degree G x v * mass f :=
      bilin_degree_le G hf (fun u _ ↦ hv u (mem_univ u))
    rw [hm] at hb
    nlinarith [sq_nonneg (degree G x v - mass x / 2)]
  · have : IsEmpty V := not_nonempty_iff.mp hn
    simp [energy, bilin, mass]

lemma exists_max_independent (G : SimpleGraph V) (w : V → ℝ) :
    ∃ A : Finset V, G.IsIndepSet (A : Set V) ∧
      ∀ C : Finset V, G.IsIndepSet (C : Set V) → mass (restrict w C) ≤ mass (restrict w A) := by
  classical
  let s : Finset (Finset V) := (univ : Finset V).powerset.filter (fun A ↦ G.IsIndepSet (A : Set V))
  have hs : s.Nonempty := ⟨∅, by simp [s, SimpleGraph.IsIndepSet, Set.Pairwise]⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image s (fun A ↦ mass (restrict w A)) hs
  refine ⟨A, (mem_filter.mp hA).2, ?_⟩
  intro C hC
  exact hmax C (by simp [s, hC])

end SparseHalf
