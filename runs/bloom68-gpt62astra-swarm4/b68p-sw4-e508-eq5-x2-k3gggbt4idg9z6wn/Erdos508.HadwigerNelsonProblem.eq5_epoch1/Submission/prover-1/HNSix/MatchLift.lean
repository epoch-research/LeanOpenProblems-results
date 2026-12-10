import Submission.HNSix.Angular

/-! # Cutting the angular lift at a noninterleaving test direction

The projective circumference is three chart units. On one fundamental
interval take the infimum and supremum of the primary lifts. Noninterleaving
puts every secondary lift on the complementary closed arc, including all
choices of endpoint. No connectedness or finiteness of the marked sets
is assumed.
-/
namespace HNSix.MatchGeom
open Set
noncomputable section

def project (A : Set ℝ) : Set ℝ := {t | ∃ k : ℤ, t + 3*(k:ℝ) ∈ A}
lemma mem_project {A : Set ℝ} {t : ℝ} (h : t ∈ A) : t ∈ project A := ⟨0,by simpa using h⟩

lemma project_rep (c z : ℝ) : ∃ t ∈ Ico c (c+3), ∃ k : ℤ, t+3*(k:ℝ) = z := by
  let k := ⌊(z-c)/3⌋
  have h₁ := Int.sub_floor_div_mul_nonneg (z-c) (by norm_num : (0:ℝ) < 3)
  have h₂ := Int.sub_floor_div_mul_lt (z-c) (by norm_num : (0:ℝ) < 3)
  exact ⟨z-3*(k:ℝ),⟨by dsimp [k]; linarith,by dsimp [k]; linarith⟩,k,by ring⟩

/-- Projective noninterleaving on a single cut chart implies the closed
    arc confinement expected by `Angular.separated_of_closed_lifts`. -/
theorem separated_lifts {P D : Set ℝ} (hP : P.Nonempty) (c : ℝ)
    (hn : ∀ l ∈ project P ∩ Ico c (c+3), ∀ r ∈ project P ∩ Ico c (c+3),
      ∀ m ∈ project D, l < m → m < r → False) : ∃ u a : ℝ, 0 ≤ a ∧ a ≤ 3 ∧
      (∀ z ∈ P, ∃ k : ℤ, z ∈ Icc (u+3*(k:ℝ)) (u+a+3*(k:ℝ))) ∧
      (∀ z ∈ D, ∃ k : ℤ, z ∈ Icc (u+a+3*(k:ℝ)) (u+3+3*(k:ℝ))) := by
  let S := project P ∩ Ico c (c+3)
  have hne : S.Nonempty := by
    obtain ⟨z,hz⟩ := hP
    obtain ⟨t,ht,k,hk⟩ := project_rep c z
    exact ⟨t,⟨k,hk ▸ hz⟩,ht⟩
  have hb : BddBelow S := ⟨c,fun _ h => h.2.1⟩
  have hB : BddAbove S := ⟨c+3,fun _ h => h.2.2.le⟩
  have hl : c ≤ sInf S := le_csInf hne (fun _ h => h.2.1)
  have hr : sSup S ≤ c+3 := csSup_le hne (fun _ h => h.2.2.le)
  refine ⟨sInf S,sSup S-sInf S,sub_nonneg.mpr (csInf_le_csSup hne hb hB),by linarith,?_,?_⟩
  · intro z hz
    obtain ⟨t,ht,k,hk⟩ := project_rep c z
    have hm : t ∈ S := ⟨⟨k,hk ▸ hz⟩,ht⟩
    exact ⟨k,by constructor <;> linarith [csInf_le hb hm,le_csSup hB hm]⟩
  · intro z hz
    obtain ⟨t,⟨ht,ht'⟩,k,hk⟩ := project_rep c z
    have hm : t ∈ project D := ⟨k,hk ▸ hz⟩
    by_cases h : t ≤ sInf S
    · refine ⟨k-1,?_⟩; simp only [Int.cast_sub,Int.cast_one]; constructor <;> linarith
    · have H : sSup S ≤ t := by
        by_contra! H
        obtain ⟨l,hl',hlt⟩ := exists_lt_of_csInf_lt hne (lt_of_not_ge h)
        obtain ⟨r,hr',hgt⟩ := exists_lt_of_lt_csSup hne H
        exact hn l hl' r hr' t hm hlt hgt
      exact ⟨k,by constructor <;> linarith⟩

end
end HNSix.MatchGeom
