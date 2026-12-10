import Submission.FiniteExistence

/-!
# Geometric bridges for the classical Erdős–Szekeres upper bound

A finite set admits a shear whose horizontal coordinate is injective. For an
increasing horizontal sequence, a determinant identity propagates a common
strict sign on consecutive triples to all increasing triples. The final
convexity certificate is the retained `convexIndep_of_signed_orient` theorem.
-/

open EuclideanGeometry Erdos107LowerBound Erdos107FiniteExistence

namespace Erdos107ClassicalUpperBound

noncomputable section

/-- A horizontal shear, used only to choose a direction with distinct projections. -/
def shear (t : ℝ) (p : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![p 0 + t * p 1, p 1]

@[simp] theorem shear_x (t : ℝ) (p : ℝ²) : shear t p 0 = p 0 + t * p 1 := rfl

@[simp] theorem shear_y (t : ℝ) (p : ℝ²) : shear t p 1 = p 1 := rfl

/-- The shear has determinant one, so it preserves the signed orientation. -/
@[simp] theorem orient_shear (t : ℝ) (a b c : ℝ²) :
    orient (shear t a) (shear t b) (shear t c) = orient a b c := by
  simp only [orient, shear_x, shear_y]
  ring

/-- Avoiding finitely many bad parameters gives an injective horizontal projection.
No general-position assumption is needed for this step. -/
theorem exists_injective_shear (pts : Finset ℝ²) :
    ∃ t : ℝ, Set.InjOn (fun p : ℝ² => shear t p 0) (pts : Set ℝ²) := by
  classical
  let bad := (pts ×ˢ pts).image (fun ab : ℝ² × ℝ² =>
    (ab.2 0 - ab.1 0) / (ab.1 1 - ab.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, ?_⟩
  intro a ha b hb heq
  simp only [shear_x] at heq
  by_cases hy : a 1 = b 1
  · have hx : a 0 = b 0 := by rw [hy] at heq; linarith
    ext i
    fin_cases i <;> assumption
  · have hdiv : (b 0 - a 0) / (a 1 - b 1) = t := by
      apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
      nlinarith
    exact (ht (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩,
      hdiv⟩)).elim

/-- In increasing horizontal order, two consecutive signed turns imply both
remaining signed turns on the four points. -/
theorem signed_orient_four {a b c d : ℝ²} {s : ℝ}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (habc : 0 < s * orient a b c) (hbcd : 0 < s * orient b c d) :
    0 < s * orient a b d ∧ 0 < s * orient a c d := by
  have hid₁ : (s * orient a b d) * (c 0 - b 0) =
      (d 0 - b 0) * (s * orient a b c) + (b 0 - a 0) * (s * orient b c d) := by
    unfold orient
    ring
  have hid₂ : (s * orient a c d) * (c 0 - b 0) =
      (d 0 - c 0) * (s * orient a b c) + (c 0 - a 0) * (s * orient b c d) := by
    unfold orient
    ring
  constructor
  · apply pos_of_mul_pos_left (b := c 0 - b 0) _ (sub_pos.mpr hbc).le
    rw [hid₁]
    exact add_pos (mul_pos (sub_pos.mpr (hbc.trans hcd)) habc)
      (mul_pos (sub_pos.mpr hab) hbcd)
  · apply pos_of_mul_pos_left (b := c 0 - b 0) _ (sub_pos.mpr hbc).le
    rw [hid₂]
    exact add_pos (mul_pos (sub_pos.mpr hcd) habc)
      (mul_pos (sub_pos.mpr (hab.trans hbc)) hbcd)

/-- For a horizontally increasing sequence, consecutive strict signed turns
imply the same sign on every increasing triple. -/
theorem signed_orient_of_consecutive {n : ℕ} (p : Fin n → ℝ²) (s : ℝ)
    (hx : StrictMono (fun i => p i 0))
    (hc : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
      0 < s * orient (p i) (p j) (p k)) :
    ∀ i j k : Fin n, i < j → j < k → 0 < s * orient (p i) (p j) (p k) := by
  intro i j k hij hjk
  have hall : ∀ m : ℕ, ∀ i j k : Fin n, k.val - i.val = m → i < j → j < k →
      0 < s * orient (p i) (p j) (p k) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i j k hgap hij hjk
      by_cases hjlast : j.val + 1 = k.val
      · by_cases hifirst : i.val + 1 = j.val
        · exact hc i j k hifirst.symm hjlast.symm
        · let b : Fin n := ⟨i.val + 1, by omega⟩
          have hib : i < b := by change i.val < i.val + 1; omega
          have hbj : b < j := by change i.val + 1 < j.val; omega
          have h₁ := ih (j.val - i.val) (by omega) i b j rfl hib hbj
          have h₂ := ih (k.val - b.val) (by dsimp [b]; omega) b j k rfl hbj hjk
          exact (signed_orient_four (hx hib) (hx hbj) (hx hjk) h₁ h₂).2
      · let c : Fin n := ⟨k.val - 1, by omega⟩
        have hjc : j < c := by change j.val < k.val - 1; omega
        have hck : c < k := by change k.val - 1 < k.val; omega
        have h₁ := ih (c.val - i.val) (by dsimp [c]; omega) i j c rfl hij hjc
        have h₂ := ih (k.val - j.val) (by omega) j c k rfl hjc hck
        exact (signed_orient_four (hx hij) (hx hjc) (hx hck) h₁ h₂).1
  exact hall _ i j k rfl hij hjk

/-- The determinant-one shear is used for ordering only: the convexity conclusion
is about the original points, not an abstract polygon or a transformed set. -/
theorem convexIndep_of_consecutive {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ²)
    (t s : ℝ) (hx : StrictMono (fun i => shear t (p i) 0))
    (hc : ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 →
      0 < s * orient (p i) (p j) (p k)) :
    ConvexIndep (Set.range p) := by
  apply convexIndep_of_signed_orient hn p s
  have h := signed_orient_of_consecutive (fun i => shear t (p i)) s hx
    (by simpa only [orient_shear] using hc)
  simpa only [orient_shear] using h

end

end Erdos107ClassicalUpperBound
