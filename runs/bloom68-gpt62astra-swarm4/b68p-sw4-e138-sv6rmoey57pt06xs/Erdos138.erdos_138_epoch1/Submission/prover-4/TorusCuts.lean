import FormalConjecturesUtil

/-!
# Incidence patterns of finitely many affine cuts

A shattered family of cuts has linearly independent normals: realize the two opposite
sign labelings of any candidate dependence and pair the dependence with the difference
of the two realizing points. Sauer–Shelah then bounds the total number of patterns.
-/

namespace Torus138

variable {I : Type*} [Fintype I]

/-- All closed-halfspace incidence sets obtained by varying the point `x`. -/
noncomputable def cutCatalog (d : ℕ) (w : I → Fin d → ℝ) (b : I → ℝ) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter fun s => ∃ x : Fin d → ℝ,
    s = Finset.univ.filter fun i => b i ≤ ∑ j, w i j * x j

theorem mem_cutCatalog_iff (d : ℕ) (w : I → Fin d → ℝ) (b : I → ℝ) (s : Finset I) :
    s ∈ cutCatalog d w b ↔ ∃ x : Fin d → ℝ,
      s = Finset.univ.filter fun i => b i ≤ ∑ j, w i j * x j := by
  classical
  simp [cutCatalog]

theorem mem_cutCatalog (d : ℕ) (w : I → Fin d → ℝ) (b : I → ℝ) (x : Fin d → ℝ) :
    (Finset.univ.filter fun i => b i ≤ ∑ j, w i j * x j) ∈ cutCatalog d w b :=
  (mem_cutCatalog_iff _ _ _ _).2 ⟨x, rfl⟩

private theorem realize_cut_labels [DecidableEq I]
    {d : ℕ} {w : I → Fin d → ℝ} {b : I → ℝ} {s : Finset I}
    (hs : (cutCatalog d w b).Shatters s) (p : I → Prop) :
    ∃ x : Fin d → ℝ, ∀ i ∈ s, b i ≤ w i ⬝ᵥ x ↔ p i := by
  classical
  obtain ⟨u, hu, hsu⟩ := hs (Finset.filter_subset p s)
  obtain ⟨x, rfl⟩ := (mem_cutCatalog_iff d w b u).1 hu
  refine ⟨x, fun i hi => ?_⟩
  simpa [hi, dotProduct] using Finset.ext_iff.mp hsu i

/-- The normals indexed by any shattered set of cuts are linearly independent. -/
theorem linearIndepOn_of_cutCatalog_shatters [DecidableEq I]
    {d : ℕ} {w : I → Fin d → ℝ} {b : I → ℝ} {s : Finset I}
    (hs : (cutCatalog d w b).Shatters s) : LinearIndepOn ℝ w (s : Set I) := by
  classical
  by_contra hdep
  obtain ⟨g, hsum, i₀, hi₀, hg₀⟩ := not_linearIndepOn_finset_iff.mp hdep
  obtain ⟨x, hx⟩ := realize_cut_labels hs fun i => 0 < g i
  obtain ⟨y, hy⟩ := realize_cut_labels hs fun i => ¬ 0 < g i
  have hpos (i : I) (hi : i ∈ s) (hg : g i ≠ 0) : 0 < g i * (w i ⬝ᵥ (x - y)) := by
    rw [dotProduct_sub]
    rcases lt_or_gt_of_ne hg with hn | hp
    · apply mul_pos_of_neg_of_neg hn
      apply sub_neg.mpr
      have hxb : w i ⬝ᵥ x < b i := lt_of_not_ge fun h => (not_lt_of_ge hn.le) ((hx i hi).1 h)
      exact hxb.trans_le ((hy i hi).2 (not_lt_of_ge hn.le))
    · apply mul_pos hp
      apply sub_pos.mpr
      have hyb : w i ⬝ᵥ y < b i := lt_of_not_ge fun h => ((hy i hi).1 h) hp
      exact hyb.trans_le ((hx i hi).2 hp)
  have hnonneg (i : I) (hi : i ∈ s) : 0 ≤ g i * (w i ⬝ᵥ (x - y)) := by
    by_cases hg : g i = 0
    · simp [hg]
    · exact (hpos i hi hg).le
  have hpositive := Finset.sum_pos' hnonneg ⟨i₀, hi₀, hpos i₀ hi₀ hg₀⟩
  have hzero := congrArg (fun v : Fin d → ℝ => v ⬝ᵥ (x - y)) hsum
  exact hpositive.ne' (by simpa only [sum_dotProduct, smul_dotProduct, smul_eq_mul,
    zero_dotProduct] using hzero)

/-- The dual cut family (varying the point, not the cuts) has VC dimension at most `d`. -/
theorem vcDim_cutCatalog [DecidableEq I] (d : ℕ) (w : I → Fin d → ℝ) (b : I → ℝ) :
    (cutCatalog d w b).vcDim ≤ d := by
  apply Finset.sup_le
  intro s hs
  have hli : LinearIndependent ℝ (fun i : s => w i) :=
    linearIndepOn_of_cutCatalog_shatters (Finset.mem_shatterer.mp hs)
  simpa only [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] using hli.fintype_card_le_finrank

private theorem sum_choose_le_add_one_pow (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), n.choose j ≤ (n + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ (n + 1) ^ k + n ^ (k + 1) := Nat.add_le_add ih (Nat.choose_le_pow n (k + 1))
      _ ≤ (n + 1) ^ k + (n + 1) ^ k * n := by
        rw [pow_succ n]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right n (Nat.pow_le_pow_left (Nat.le_succ n) k)) _
      _ = (n + 1) ^ (k + 1) := by rw [pow_succ]; ring

/-- Strong form, with exponent equal to the parameter dimension. -/
theorem card_cutCatalog_le_pow_dim (d : ℕ) (w : I → Fin d → ℝ) (b : I → ℝ) :
    (cutCatalog d w b).card ≤ (Fintype.card I + 1) ^ d := by
  classical
  let A := cutCatalog d w b
  calc
    A.card ≤ A.shatterer.card := Finset.card_le_card_shatterer A
    _ ≤ ∑ j ∈ Finset.Iic A.vcDim, (Fintype.card I).choose j := Finset.card_shatterer_le_sum_vcDim
    _ ≤ (Fintype.card I + 1) ^ A.vcDim := by
      rw [← Nat.range_succ_eq_Iic]
      exact sum_choose_le_add_one_pow _ _
    _ ≤ (Fintype.card I + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos _) (vcDim_cutCatalog d w b)

theorem card_cutCatalog (d : ℕ) (w : I → Fin d → ℝ) (b : I → ℝ) :
    (cutCatalog d w b).card ≤ (Fintype.card I + 1) ^ (d + 2) :=
  (card_cutCatalog_le_pow_dim d w b).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

end Torus138
