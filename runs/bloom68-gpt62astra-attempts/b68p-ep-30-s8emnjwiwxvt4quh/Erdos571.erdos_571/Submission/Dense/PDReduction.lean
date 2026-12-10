import Submission.Dense.PDInteger
import Submission.Algebraic.BCRationalParams

/-! # From sparse balanced witnesses to the exact rational statement

In density coordinates `b/a`, subtract one until `a < b < 2*a`.
Integer densities are handled directly (also when the input is unreduced).
No assumption at `β=0` or at the half endpoint is necessary. -/
namespace PP.PD
open SimpleGraph BC Filter Asymptotics
noncomputable section

/-- The base witness may have different (proportional) counts from `a,b`. -/
theorem all_counts (sparse : ∀ β : ℚ, 0 < β → β < 1/2 → BalancedExcess β)
    (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) : RootedAt ((a:ℝ)/b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases dv : a ∣ b
    · obtain ⟨k,rfl⟩ := dv
      have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
      rw [Nat.cast_mul,← div_div,div_self (Nat.cast_ne_zero.mpr ha.ne')]
      exact integer_rooted k hk
    have lt : a < b := lt_of_le_of_ne hab (fun eq => dv (eq ▸ dvd_refl _))
    by_cases strict : b < 2*a
    · let β : ℚ := 1-(a:ℚ)/b
      have hb : 0 < (b:ℚ) := Nat.cast_pos.mpr (ha.trans_le hab)
      have h₁ : (a:ℚ)/b < 1 := (div_lt_one hb).mpr (Nat.cast_lt.mpr lt)
      have h₂ : (1/2:ℚ) < (a:ℚ)/b := (lt_div_iff₀ hb).mpr (by
        have h : (b:ℚ) < 2*a := by exact_mod_cast strict
        linarith)
      simpa [BalancedExcess,β] using sparse β (by dsimp [β]; linarith) (by dsimp [β]; linarith)
    · have hsub : a ≤ b-a := by omega
      have h := (ih (b-a) (by omega) hsub).densify
      rwa [← step_defect (ha.trans_le hsub), Nat.sub_add_cancel hab] at h

/-- The stronger all-large-powers form retained by the assembly. -/
theorem all_rooted (sparse : ∀ β : ℚ, 0 < β → β < 1/2 → BalancedExcess β)
    (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) : RootedAt (2-(α:ℝ)) := by
  obtain ⟨a,b,ha,hab,eq⟩ := rational_parameters α h₁ h₂
  simpa [eq] using all_counts sparse a b ha hab

/-- Every large power of the *same* page has the claimed exponent. Neither
`T` nor the power threshold is allowed to vary with the host order. -/
theorem all_rational_powers (sparse : ∀ β : ℚ, 0 < β → β < 1/2 → BalancedExcess β)
    (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ (r a b : ℕ) (T : SimpleGraph (Vertex r a)), Witness T b ∧ (a:ℝ)/b=2-(α:ℝ) ∧
      ∃ L : ℕ, ∀ t > L, (power T t).IsBipartite ∧
        (fun n : ℕ => (extremalNumber n (power T t) : ℝ)) =Θ[atTop] (fun n => (n:ℝ)^(α:ℝ)) := by
  obtain ⟨r,a,b,T,S,hx⟩ := all_rooted sparse α h₁ h₂
  obtain ⟨L,hL⟩ := S.theta
  refine ⟨r,a,b,T,S,hx,L,fun t ht => ⟨power_bipartite S.bipartite t,?_⟩⟩
  simpa only [hx,sub_sub_cancel] using hL t ht

/-- Exact Erdős 571 target from the strict sparse BC witnesses only. -/
theorem erdos571_of_strict_sparse (sparse : ∀ β : ℚ, 0 < β → β < 1/2 → BalancedExcess β) :
    ∀ α : ℚ, 1 ≤ α → α < 2 → ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n => (n:ℝ)^(α:ℝ)) := by
  intro α h₁ h₂; simpa using (all_rooted sparse α h₁ h₂).target

/-- Version with the stated sparse range `0 < β ≤ 1/2`. Only the *upper*
half for the sparse powers is an analytic input in `BalancedExcess`. -/
theorem erdos571_of_sparse (sparse : ∀ β : ℚ, 0 < β → β ≤ 1/2 → BalancedExcess β) :
    ∀ α : ℚ, 1 ≤ α → α < 2 → ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n => (n:ℝ)^(α:ℝ)) :=
  erdos571_of_strict_sparse fun β hb hh => sparse β hb hh.le

end
end PP.PD
