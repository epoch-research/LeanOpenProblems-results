import Submission.IntCertTables

/-! # The sparse table describes the official Jacobian on *every* matrix entry

Check actual equality at the four possible slots of each Jacobian row, and
check every proposed nonzero is in a possible slot of its own row. Outside
these slots both the Jacobian and the table are identically zero. This avoids
113569 kernel evaluations of the dense Jacobian.
-/

namespace E97Core.IntCert
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private theorem on_slots : ∀ e : Row,
    (slots e).all (fun a => decide (jI e a = value (column a) e)) = true := by decide +kernel

private theorem inside_slots : ∀ a : Row,
    (column a).all (fun t => decide (a ∈ slots t.1)) = true := by decide +kernel

theorem column_spec (e a : Row) : jI e a = value (column a) e := by
  by_cases h : a ∈ slots e
  · exact of_decide_eq_true <| List.all_eq_true.mp (on_slots e) a h
  · rw [jI_zero e a h]
    apply Eq.symm <| value_zero _ _ ?_
    intro he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact h (of_decide_eq_true (List.all_eq_true.mp (inside_slots a) p hp))

theorem sum_eq_dot (b : Row → ℤ) (a : Row) :
    (∑ e : Row, b e * jI e a) = dot b (column a) := by
  simp only [column_spec, sum_value]

end E97Core.IntCert
