import Submission.BWords

/-! Passing from unscaled radial inequalities to signed caps and their plane data. -/
namespace Back97
noncomputable section

theorem site_nonempty : Nonempty Site :=
  ⟨⟨fun i => if i.val < 3 then 3 else 0, Or.inl (by decide)⟩⟩

def dot (z w : ℂ) : ℝ := (star z * w).re

private theorem dot_mulReal (a b : ℝ) (z w : ℂ) :
    dot ((a : ℂ) * z) ((b : ℂ) * w) = a * b * dot z w := by
  simp [dot, Complex.mul_re, Complex.mul_im]; ring

def capScale (s : Site) : ℝ := if numOcc s.1 = 3 then 1 else -9

private theorem pos_eq (F : Factors) (s : Site) : pos F s = (capScale s : ℂ) * prod F s.1 := by
  by_cases h : numOcc s.1 = 3 <;> simp [pos, capScale, h]

theorem pos_sep {F : Factors}
    (hsep : ∀ u v, u ≠ v → dot (prod F u) (prod F v) < dot (prod F u) (prod F u))
    (hacute : ∀ u v, 0 < dot (prod F u) (prod F v)) (s t : Site) (hne : s ≠ t) :
    dot (pos F s) (pos F t) < dot (pos F s) (pos F s) := by
  have hst := hsep s.val t.val (fun h => hne (Subtype.ext h))
  have h₁ := hacute s.val t.val
  have h₂ := hacute s.val s.val
  simp only [pos_eq, dot_mulReal, capScale]
  split_ifs <;> linarith

/-- Data for the real two-coordinate convexity and distance certificate. -/
theorem caps_cert {F : Factors} (hs : StarLaws F)
    (hsep : ∀ u v, u ≠ v → dot (prod F u) (prod F v) < dot (prod F u) (prod F u))
    (hacute : ∀ u v, 0 < dot (prod F u) (prod F v)) :
    ∃ (R : Site → ℝ) (T : Site → Finset Site),
    (∀ i j : Site, i ≠ j → (pos F i).re * (pos F j).re + (pos F i).im * (pos F j).im <
       (pos F i).re * (pos F i).re + (pos F i).im * (pos F i).im) ∧
    (∀ i, 0 < R i) ∧ (∀ i, 4 ≤ (T i).card) ∧
    ∀ i j, j ∈ T i → ((pos F i).re - (pos F j).re)^2 + ((pos F i).im - (pos F j).im)^2 = R i := by
  classical
  have hexp := pos_sep hsep hacute
  have inj : Function.Injective (pos F) := by
    intro s t he
    by_contra hn
    have hx := hexp s t hn
    rw [he] at hx
    exact lt_irrefl _ hx
  choose g r hg hdiff hnorm using wordStars hs
  let T (i : Site) := Finset.univ.image (g i)
  refine ⟨fun i => (r i)^2, T, ?_, ?_, ?_, ?_⟩
  · intro i j hn
    simpa [dot, Complex.mul_re] using hexp i j hn
  · intro i
    have hn := sub_ne_zero.mpr (fun h => hdiff i 0 (inj h.symm))
    have hpos := norm_pos_iff.mpr hn
    rw [hnorm i 0] at hpos
    positivity
  · intro i
    simp [T, Finset.card_image_of_injective _ (hg i)]
  · intro i j hj
    rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
    change _ = (r i)^2
    rw [← hnorm i k, Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]

end
end Back97
