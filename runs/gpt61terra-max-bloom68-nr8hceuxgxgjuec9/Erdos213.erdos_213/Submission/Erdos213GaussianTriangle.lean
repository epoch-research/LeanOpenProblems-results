import Submission.Erdos213GaussianSplit

/-! A characteristic-one triangle always uses a Gaussian split prime. -/
namespace Erdos213GaussianTriangle
open EuclideanGeometry Erdos213ParityResearch Erdos213CharacteristicGap Erdos213GaussianSplit
open scoped EuclideanGeometry

/-- Three noncollinear vertices in a characteristic-one set cannot have all
three distances free of primes congruent to one modulo four. -/
theorem no_splitfree_triangle {S : Set ℝ²} (h : DistanceIntegral S)
    (hchar : CharacteristicOne S) {a b c : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htri : ¬ Collinear ℝ ({a,b,c} : Set ℝ²))
    (hAB : GaussianSplitFree (intDist a b))
    (hAC : GaussianSplitFree (intDist a c))
    (hBC : GaussianSplitFree (intDist b c)) : False := by
  have h1 := planar_splitfree_right h hchar ha hb hc hab hac hbc htri hAB hAC
  have htri' : ¬ Collinear ℝ ({b,a,c} : Set ℝ²) := by
    simpa only [Set.insert_comm] using htri
  have hBA : GaussianSplitFree (intDist b a) := by rwa [intDist_symm b a]
  have h2 := planar_splitfree_right h hchar hb ha hc hab.symm hbc hac htri' hBA hBC
  rw [dist_comm b a] at h2
  have hpos : 0 < dist a b ^ 2 := sq_pos_of_pos (dist_pos.mpr hab)
  nlinarith

/-- Every noncollinear triangle in a characteristic-one integral-distance
set has at least one side divisible by a prime congruent to one modulo four. -/
theorem triangle_has_split_prime {S : Set ℝ²} (h : DistanceIntegral S)
    (hchar : CharacteristicOne S) {a b c : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htri : ¬ Collinear ℝ ({a,b,c} : Set ℝ²)) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧
      ((p : ℤ) ∣ intDist a b ∨ (p : ℤ) ∣ intDist a c ∨ (p : ℤ) ∣ intDist b c) := by
  classical
  by_cases hAB : GaussianSplitFree (intDist a b)
  · by_cases hAC : GaussianSplitFree (intDist a c)
    · have hBC : ¬ GaussianSplitFree (intDist b c) := by
        intro hh
        exact no_splitfree_triangle h hchar ha hb hc hab hac hbc htri hAB hAC hh
      obtain ⟨p,hp,hp4,hpd⟩ := (not_splitfree_iff _).mp hBC
      exact ⟨p,hp,hp4,Or.inr (Or.inr hpd)⟩
    · obtain ⟨p,hp,hp4,hpd⟩ := (not_splitfree_iff _).mp hAC
      exact ⟨p,hp,hp4,Or.inr (Or.inl hpd)⟩
  · obtain ⟨p,hp,hp4,hpd⟩ := (not_splitfree_iff _).mp hAB
    exact ⟨p,hp,hp4,Or.inl hpd⟩

/-- Consequently, under characteristic one, avoiding all Gaussian split
primes on every edge is incompatible with three noncollinear points. -/
theorem splitfree_all_edges_card_le_two {S : Set ℝ²} (hf : S.Finite)
    (h : DistanceIntegral S) (hchar : CharacteristicOne S) (htri : NonTrilinear S)
    (hfree : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → GaussianSplitFree (intDist a b)) :
    S.ncard ≤ 2 := by
  by_contra hn
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := (Set.two_lt_ncard_iff hf).mp (by omega)
  exact no_splitfree_triangle h hchar ha hb hc hab hac hbc
    (htri ha hb hc hab hbc hac) (hfree a ha b hb hab) (hfree a ha c hc hac) (hfree b hb c hc hbc)

#print axioms no_splitfree_triangle
#print axioms triangle_has_split_prime
#print axioms splitfree_all_edges_card_le_two
end Erdos213GaussianTriangle
