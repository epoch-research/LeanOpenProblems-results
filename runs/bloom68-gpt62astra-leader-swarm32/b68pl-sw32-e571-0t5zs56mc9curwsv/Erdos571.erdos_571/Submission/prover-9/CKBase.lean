import Submission.CKExact

/-! Rooted-edge base case for the construction of rational exponents. -/

open Finset Function SimpleGraph Asymptotics Filter
open scoped Classical

namespace Erdos571.CK

/-- The one-edge template, with the left-hand vertex as root. -/
abbrev base : SimpleGraph (Unit ⊕ Unit) := ⊤

theorem base_connected : base.Connected := SimpleGraph.connected_top

def baseColor (w : Unit ⊕ Unit) : Bool := w.isRight

theorem base_proper : ∀ ⦃u v⦄, base.Adj u v → baseColor u ≠ baseColor v := by
  rintro (⟨⟩|⟨⟩) (⟨⟩|⟨⟩) h <;> simp_all [base,baseColor]

theorem base_indep : ∀ r r', ¬ base.Adj (Sum.inl r) (.inl r') := by
  rintro ⟨⟩ ⟨⟩; simp

theorem base_edges : Fintype.card base.edgeSet = 1 := by
  rw [← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  decide

lemma base_power_le (t : ℕ) : Rooted.power base (Fin t) ≤ completeBipartiteGraph Unit (Fin t × Unit) := by
  intro u v h
  obtain ⟨j, x, y, h, rfl,rfl⟩ := Rooted.power_adj.mp h
  rcases x with ⟨⟩|⟨⟩ <;> rcases y with ⟨⟩|⟨⟩ <;> simp_all [base]

/-- A vertex of degree at least `t` already hosts the `t`-power of the rooted edge. -/
lemma base_power_of_degree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} {v : V} (h : t ≤ G.degree v) : Rooted.power base (Fin t) ⊑ G := by
  classical
  apply (IsContained.of_le (base_power_le t)).trans
  apply completeBipartiteGraph_isContained_iff.mpr
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨s, hs, hs'⟩ := exists_subset_card_eq h
  refine ⟨{v},s,by simp,by simpa using hs', ?_⟩
  rintro a ha b hb
  have : a = v := by simpa using ha
  subst a
  exact (G.mem_neighborFinset v b).mp (hs hb)

theorem base_power_bound (t n : ℕ) : extremalNumber n (Rooted.power base (Fin t)) ≤ n*t := by
  classical
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G inst h
  have hd (v : Fin n) : G.degree v ≤ t := Nat.le_of_lt (lt_of_not_ge fun hv => h (base_power_of_degree hv))
  have htot := sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => hd v)
  rw [G.sum_degrees_eq_twice_card_edges, sum_const, nsmul_eq_mul, card_univ] at htot
  simp only [Nat.cast_id] at htot
  omega

theorem base_power_upper (t : ℕ) : (fun n : ℕ => (extremalNumber n (Rooted.power base (Fin t)) : ℝ))
    =O[atTop] (fun n : ℕ => (n:ℝ)^((2:ℝ) - (1:ℝ)/1)) := by
  refine IsBigO.of_bound (t:ℝ) (.of_forall fun n => ?_)
  have h := base_power_bound t n
  norm_num [Real.norm_eq_abs, Nat.abs_cast]
  simpa [mul_comm] using (show (extremalNumber n _:ℝ) ≤ (n:ℝ)*t by exact_mod_cast h)

theorem exact_base : Exact 1 1 :=
  ⟨Unit, Unit, inferInstance, inferInstance, base, baseColor, inferInstance, base_connected,
    base_proper, base_indep, Fintype.card_unit, by convert! base_edges using 1; congr 1; apply Subsingleton.elim, fun t _ => by simpa using base_power_upper t⟩

theorem exists_exact_base : ∃ b > 0, Exact b b := ⟨1, Nat.one_pos, exact_base⟩

end Erdos571.CK
