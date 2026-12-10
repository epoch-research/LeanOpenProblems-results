import Submission.CoreCertBlocks
import Submission.CoreCertTables

/-! # Correctness of the sparse Jacobian

We verify the value of each listed coefficient and show that every endpoint
which can contribute to `jI` is listed. Repeated endpoints in a single edge
are allowed: the coefficient check uses the **sum** defining `jI`. The support
of each column has no duplicates, so we can sum over it instead of `univ`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2048
set_option Elab.async false
namespace E97Core.Cert

private def support (a : Row) := (column a).map Prod.fst

private theorem distinct : ∀ a : Row, (support a).Nodup := by decide +kernel

private theorem covers : ∀ e : Row,
    e ∈ support (ix (ei e)) ∧ (ei e ≠ 0 → e ∈ support (iy (ei e))) ∧
    e ∈ support (ix (ej e)) ∧ (ej e ≠ 0 → e ∈ support (iy (ej e))) := by
  apply byBlocks
  intro q
  fin_cases q <;> decide +kernel

private theorem values : ∀ a : Row,
    (column a).all (fun t => decide (jI t.1 a = t.2)) = true := by
  apply byBlocks
  intro q
  fin_cases q <;> decide +kernel

private theorem off_support (e a : Row) (hn : e ∉ support a) : jI e a = 0 := by
  obtain ⟨hix, hiy, hjx, hjy⟩ := covers e
  have h₁ : a ≠ ix (ei e) := by rintro rfl; exact hn hix
  have h₂ : ¬(ei e ≠ 0 ∧ a = iy (ei e)) := by rintro ⟨h, rfl⟩; exact hn (hiy h)
  have h₃ : a ≠ ix (ej e) := by rintro rfl; exact hn hjx
  have h₄ : ¬(ej e ≠ 0 ∧ a = iy (ej e)) := by rintro ⟨h, rfl⟩; exact hn (hjy h)
  simp only [jI, if_neg h₁, if_neg h₂, if_neg h₃, if_neg h₄, add_zero]

theorem sum_eq_dot (b : Row → ℤ) (a : Row) :
    (∑ e : Row, b e * jI e a) = dot b (column a) := by
  calc
    _ = ∑ e ∈ (support a).toFinset, b e * jI e a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ hn
      rw [off_support e a (fun h => hn (List.mem_toFinset.mpr h)), mul_zero]
    _ = ((support a).map fun e => b e * jI e a).sum := List.sum_toFinset _ (distinct a)
    _ = _ := by
      unfold support dot
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro t ht
      change b t.1 * jI t.1 a = b t.1 * t.2
      rw [of_decide_eq_true ((List.all_eq_true.mp (values a)) t ht)]

end E97Core.Cert
