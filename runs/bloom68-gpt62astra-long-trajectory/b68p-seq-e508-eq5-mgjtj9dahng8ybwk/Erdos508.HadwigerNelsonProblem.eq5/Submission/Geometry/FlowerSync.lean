import Submission.Geometry.FlowerBasic

/-! # Closed-trace synchronization on adjacent binary rims

If the offset is aligned with the bar of the two centers, rotate *both*
offsets two sixths. This keeps all the binary memberships unchanged while
making the shadow transverse. Thus no exceptional angles need to be discarded.
-/

namespace Erdos508.Geometry.Flower

private theorem transverse_choice (v w : Circle) :
    (star (v : ℂ) * (w : ℂ)).im ≠ 0 ∨
      (star ((v * hex 2 : Circle) : ℂ) * (w : ℂ)).im ≠ 0 := by
  by_cases hz : (star (v : ℂ) * (w : ℂ)).im = 0
  · right
    have hr : (star (v : ℂ) * (w : ℂ)).re ≠ 0 := by
      intro hr
      exact mul_ne_zero (star_ne_zero.mpr (Circle.coe_ne_zero v)) (Circle.coe_ne_zero w)
        (Complex.ext hr hz)
    rw [Circle.coe_mul, star_mul, mul_assoc, Complex.mul_im, hz, mul_zero, zero_add,
      Complex.star_def, Complex.conj_im]
    exact mul_ne_zero (neg_ne_zero.mpr omega_im) hr
  · exact .inl hz

variable {C : Cover} {x y : ℂ} {w : Circle} {e a b : Fin 5}

/-- If the common name occurs on the second rim, the other bit occurs on
 the first rim at the same offset, in the pointwise *closed* sense. -/
private theorem common_forces_other (hs : C.Shadows) (hb : C.BinaryLaw) (bar : x + (w : ℂ) = y)
    (hea : e ≠ a) (heb : e ≠ b) (hx : C.PairAt e a x) (hy : C.PairAt e b y) (v : Circle) :
    Hit C y v e → Hit C x v a := by
  intro hye
  by_contra hna
  have clash (s : Circle) (hm : ¬ Hit C x s a) (hh : Hit C y s e)
      (htr : (star (s : ℂ) * (w : ℂ)).im ≠ 0) : False := by
    apply hs x s w e (arc_of_missing hx hm) (Circle.norm_coe w) htr
    rw [add_right_comm x, bar]
    exact hh
  rcases transverse_choice v w with ht | ht
  · exact clash v hna hye ht
  · exact clash _ ((period hb hea.symm hx.symm v).not.mp hna) ((period hb heb hy v).mp hye) ht

/-- Crossing a side of the flower exchanges the common bit with the
noncommon bit. Both equivalences hold for every offset, including switches. -/
theorem exchange (hs : C.Shadows) (hb : C.BinaryLaw) (bar : x + (w : ℂ) = y)
    (hea : e ≠ a) (heb : e ≠ b) (hx : C.PairAt e a x) (hy : C.PairAt e b y) (v : Circle) :
    (Hit C x v e ↔ Hit C y v b) ∧ (Hit C x v a ↔ Hit C y v e) := by
  have rev : y + ((-w : Circle) : ℂ) = x := by rw [← bar, Circle.coe_neg, add_neg_cancel_right]
  have f := common_forces_other hs hb rev heb hea hy hx
  have g := common_forces_other hs hb bar hea heb hx hy
  refine ⟨⟨f v, ?_⟩, ⟨?_, g v⟩⟩
  · intro h
    exact (hb.flip hea hx v).mpr (g (v*sixth) ((hb.flip heb.symm hy.symm v).mp h))
  · intro h
    exact (hb.flip heb hy v).mpr (f (v*sixth) ((hb.flip hea.symm hx.symm v).mp h))

end Erdos508.Geometry.Flower
