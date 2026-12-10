import FormalConjecturesUtil

/-! # Bounding a tagged pair of distinct CRV parabolas by one representation -/

namespace Erdos66.ParabolaGate

section Field

variable {F : Type*} [Field F]

/-- The ordered pair of normalized parameters `(z,w)` for the pair of generators
`(u*z,u*z²)`, `(v*w,v*w²)` at a common vector target. -/
def On (u v s t z w : F) : Prop := u*z + v*w = s ∧ u*z^2 + v*w^2 = t

theorem common_chord (u v s t z z' w w' : F) (hu : u≠0) (hn : z≠z')
    (h : On u v s t z w) (h' : On u v s t z' w') :
    z + z' = w + w' ∧ u*(z-z') = -(v*(w-w')) := by
  have hs := h.1.trans h'.1.symm
  have ht := h.2.trans h'.2.symm
  have hd : u*(z-z')*((z+z')-(w+w')) = 0 := by
    linear_combination ht - (w+w') * hs
  exact ⟨sub_eq_zero.mp <| (mul_eq_zero.mp hd).resolve_left (mul_ne_zero hu (sub_ne_zero.mpr hn)),
    by linear_combination hs⟩

/-- More concretely the two representations are the two reflected configurations
`(m+d,m−u/v*d)` and `(m−d,m+u/v*d)`. -/
theorem exists_mid_offset (u v s t z z' w w' : F) (h2 : (2:F)≠0) (hu : u≠0) (hv : v≠0)
    (hn : z≠z') (h : On u v s t z w) (h' : On u v s t z' w') :
    ∃ m d : F, d≠0 ∧ z=m+d ∧ z'=m-d ∧ w=m-(u/v)*d ∧ w'=m+(u/v)*d := by
  obtain ⟨ha,hb⟩ := common_chord _ _ _ _ _ _ _ _ hu hn h h'
  refine ⟨(z+z')/2, (z-z')/2, div_ne_zero (sub_ne_zero.mpr hn) h2, ?_, ?_, ?_, ?_⟩
  · field_simp [h2]; ring
  · field_simp [h2]; ring
  · field_simp [h2,hv]
    linear_combination hb - v*ha
  · field_simp [h2,hv]
    linear_combination -hb - v*ha

/-- The supplied hash excludes two distinct representations with the same two hashes. -/
theorem injective_on_tags {H₁ H₂ : Type*} (hL : F→H₁) (hR : F→H₂)
    {u v : F} (h2 : (2:F)≠0) (hu : u≠0) (hv : v≠0)
    (hABBA : ∀ m d : F, d≠0 → hL (m+d) = hL (m-d) → hR (m+(u/v)*d) ≠ hR (m-(u/v)*d))
    {s t z z' w w' : F} (h : On u v s t z w) (h' : On u v s t z' w')
    (hzz : hL z=hL z') (hww : hR w=hR w') : z=z' ∧ w=w' := by
  by_cases hz : z=z'
  · refine ⟨hz, ?_⟩
    have hs := h.1.trans h'.1.symm
    rw [hz] at hs
    exact mul_left_cancel₀ hv (add_left_cancel hs)
  obtain ⟨m,d,hd,hz,hz',hw,hw'⟩ := exists_mid_offset _ _ _ _ _ _ _ _ h2 hu hv hz h h'
  exact ((hABBA m d hd (hz ▸ hz' ▸ hzz)) (hw ▸ hw' ▸ hww.symm)).elim

end Field

open Finset in
/-- Uniform one-branch bound for every tagged subset of two coefficient graphs. -/
theorem card_le_one {F H₁ H₂ : Type*} [Field F] {P : Finset (F×F)}
    (hL : F→H₁) (hR : F→H₂) {u v s t : F} {l : H₁} {r : H₂}
    (h2 : (2:F)≠0) (hu : u≠0) (hv : v≠0)
    (hABBA : ∀ m d : F, d≠0 → hL (m+d) = hL (m-d) → hR (m+(u/v)*d) ≠ hR (m-(u/v)*d))
    (h : ∀ q∈P, On u v s t q.1 q.2 ∧ hL q.1=l ∧ hR q.2=r) :
    #P ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,la,ra⟩ := h _ ha
  obtain ⟨hb,lb,rb⟩ := h _ hb
  obtain ⟨hz,hw⟩ := injective_on_tags hL hR h2 hu hv hABBA ha hb (la.trans lb.symm) (ra.trans rb.symm)
  exact Prod.ext hz hw

end Erdos66.ParabolaGate
