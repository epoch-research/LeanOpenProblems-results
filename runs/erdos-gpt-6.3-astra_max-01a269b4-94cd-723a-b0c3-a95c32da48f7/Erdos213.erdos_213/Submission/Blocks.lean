import FormalConjecturesUtil

/-!
# Distance blocks between two triangles

If both triples are noncollinear, the mixed differences of the squared cross
distances have nonzero determinant. In particular the cross distances cannot
be sums of a row and column function, or products of such functions.
-/

open EuclideanGeometry
namespace Erdos213

noncomputable def wedge (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)

lemma collinear_of_wedge_zero {a b c : ℝ²} (hab : a ≠ b) (h : wedge a b c = 0) :
    Collinear ℝ ({a,b,c} : Set ℝ²) := by
  have hc : ∃ r : ℝ, c = r • (b - a) + a := by
    unfold wedge at h
    by_cases h0 : b 0 - a 0 = 0
    · have h1 : b 1 - a 1 ≠ 0 := by
        intro hh
        apply hab
        ext i
        fin_cases i
        · exact (sub_eq_zero.mp h0).symm
        · exact (sub_eq_zero.mp hh).symm
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> field_simp <;> nlinarith
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> field_simp <;> nlinarith
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact hc

lemma sqdist_coord (a b : ℝ²) : dist a b ^ 2 = (a 0 - b 0)^2 + (a 1 - b 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

noncomputable def mixed (D : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  D i j - D 0 j - D i 0 + D 0 0

noncomputable def blockDet (D : Fin 3 → Fin 3 → ℝ) : ℝ :=
  mixed D 1 1 * mixed D 2 2 - mixed D 1 2 * mixed D 2 1

private lemma mix_formula (p q : Fin 3 → ℝ²) (i j : Fin 3) :
    mixed (fun i j => dist (p i) (q j) ^ 2) i j =
      -2 * ((p i 0 - p 0 0) * (q j 0 - q 0 0) + (p i 1 - p 0 1) * (q j 1 - q 0 1)) := by
  simp only [mixed, sqdist_coord]
  ring

lemma blockDet_dist_sq (p q : Fin 3 → ℝ²) :
    blockDet (fun i j => dist (p i) (q j) ^ 2) =
      4 * wedge (p 0) (p 1) (p 2) * wedge (q 0) (q 1) (q 2) := by
  simp only [blockDet, mix_formula, wedge]
  ring

private lemma wedgene {S : Set ℝ²} (h : NonTrilinear S)
    {p : Fin 3 → ℝ²} (hp : Function.Injective p) (mp : ∀ i, p i ∈ S) :
    wedge (p 0) (p 1) (p 2) ≠ 0 := by
  intro hz
  exact h (mp 0) (mp 1) (mp 2) (hp.ne (by decide)) (hp.ne (by decide)) (hp.ne (by decide))
    (collinear_of_wedge_zero (hp.ne (by decide)) hz)

lemma blockDet_ne_zero {S : Set ℝ²} (h : NonTrilinear S)
    {p q : Fin 3 → ℝ²} (hp : Function.Injective p) (mp : ∀ i, p i ∈ S)
    (hq : Function.Injective q) (mq : ∀ i, q i ∈ S) :
    blockDet (fun i j => dist (p i) (q j) ^ 2) ≠ 0 := by
  rw [blockDet_dist_sq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (wedgene h hp mp)) (wedgene h hq mq)

/-- Every pair of disjoint noncollinear triples admits a nonzero mixed
    difference for the transformed distance. -/
def Separates (f : ℝ → ℝ) : Prop :=
  ∀ d : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 < d i j) → blockDet (fun i j => d i j ^ 2) ≠ 0 →
    ∃ i j, mixed (fun i j => f (d i j)) i j ≠ 0

private lemma add_of_all_mixed_zero {d : Fin 3 → Fin 3 → ℝ}
    (hd : ∀ i j, mixed d i j = 0) : ∃ u v : Fin 3 → ℝ, ∀ i j, d i j = u i + v j := by
  refine ⟨fun i => d i 0 - d 0 0, d 0, fun i j => ?_⟩
  have e := hd i j
  unfold mixed at e
  linarith

theorem separates_dist : Separates id := by
  intro d _ h
  by_contra! hzero
  change ∀ i j, mixed d i j = 0 at hzero
  obtain ⟨u,v,hu⟩ := add_of_all_mixed_zero hzero
  have he (i j) : mixed (fun i j => d i j ^ 2) i j = 2 * (u i - u 0) * (v j - v 0) := by
    simp only [mixed, hu]
    ring
  apply h
  simp only [blockDet, he]
  ring

theorem separates_sq : Separates (fun x => x ^ 2) := by
  intro d _ h
  by_contra! hzero
  apply h
  simp only [blockDet, hzero, mul_zero, sub_self]

theorem separates_log : Separates Real.log := by
  intro d hpos h
  by_contra! hzero
  obtain ⟨u,v,hu⟩ := add_of_all_mixed_zero hzero
  have e (i j) : d i j = Real.exp (u i) * Real.exp (v j) := by
    rw [← Real.exp_add, ← hu i j, Real.exp_log (hpos i j)]
  have he (i j) : mixed (fun i j => d i j ^ 2) i j =
      (Real.exp (u i) ^ 2 - Real.exp (u 0) ^ 2) * (Real.exp (v j) ^ 2 - Real.exp (v 0) ^ 2) := by
    simp only [mixed, e]
    ring
  apply h
  simp only [blockDet, he]
  ring

end Erdos213
