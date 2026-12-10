import Submission.HNCat.Wheel

/-!
# Oriented sine signs on the projective circle

Axis coordinates are sixth-turns, modulo `3`. Two interlacing B-lifts `b,d`
cannot have consistent oriented signs for both A-lifts `a,c`: their sine
product is positive at `a` and negative at `c`. This proves noninterlacing,
and hence the absence of *any* triple of distinct common closure points.
Neither a limiting word nor an orientation at a closure point is needed.
-/

set_option autoImplicit false

namespace HNCat.Wheel.C4
open Set Letter

/-- An open interval around *this lift* of a closure point contains an actual
lift from the set, since projection to the projective circle is open. -/
private theorem exists_lift_in_Ioo {U : Set Axis} {x l r : ℝ}
    (hx : project x ∈ closure U) (hI : x ∈ Ioo l r) :
    ∃ y ∈ Ioo l r, project y ∈ U := by
  have ho : IsOpen (project '' Ioo l r) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hmem : project x ∈ project '' Ioo l r := ⟨x, hI, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hU⟩ := mem_closure_iff_nhds.mp hx _ (ho.mem_nhds hmem)
  exact ⟨y, hy, hU⟩

/-- Cut between successive common axes. In the first cell choose one point from
each set, in their actual order, then complete the alternation in the other
two cells. The last cut is a period above the first cut. -/
private theorem interlaces_of_ordered_common {U V : Set Axis} (hdis : Disjoint U V)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hzx : z < x + 3)
    (hx : project x ∈ closure U ∩ closure V) (hy : project y ∈ closure U ∩ closure V)
    (hz : project z ∈ closure U ∩ closure V) : Interlaces U V := by
  have Ix : x ∈ Ioo ((z + x - 3) / 2) ((x + y) / 2) := ⟨by linarith, by linarith⟩
  have Iy : y ∈ Ioo ((x + y) / 2) ((y + z) / 2) := ⟨by linarith, by linarith⟩
  have Iz : z ∈ Ioo ((y + z) / 2) ((z + x + 3) / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨u, hu, uU⟩ := exists_lift_in_Ioo hx.1 Ix
  obtain ⟨v, hv, vV⟩ := exists_lift_in_Ioo hx.2 Ix
  have hne : u ≠ v := fun he ↦ Set.disjoint_left.mp hdis uU (he ▸ vV)
  rcases lt_or_gt_of_ne hne with huv | hvu
  · obtain ⟨s, hs, sU⟩ := exists_lift_in_Ioo hy.1 Iy
    obtain ⟨t, ht, tV⟩ := exists_lift_in_Ioo hz.2 Iz
    exact ⟨u, v, s, t, huv, hv.2.trans hs.1, hs.2.trans ht.1, by linarith [ht.2, hu.1],
      uU, vV, sU, tV⟩
  · obtain ⟨s, hs, sV⟩ := exists_lift_in_Ioo hy.2 Iy
    obtain ⟨t, ht, tU⟩ := exists_lift_in_Ioo hz.1 Iz
    apply Interlaces.symm
    exact ⟨v, u, s, t, hvu, hu.2.trans hs.1, hs.2.trans ht.1, by linarith [ht.2, hv.1],
      vV, uU, sV, tU⟩

/-- Noninterlacing of disjoint projective sets rules out three distinct
common closure points, not just the equispaced triple produced by a wheel. -/
theorem noThree_of_noInterlacing {U V : Set Axis} (hdis : Disjoint U V)
    (hni : ¬ Interlaces U V) : NoThree U V := by
  rintro ⟨f, hinj, hf⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, project x = f 0 := QuotientAddGroup.mk_surjective _
  let : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩
  let t (i : Fin 3) := AddCircle.equivIco (3 : ℝ) x (f i)
  have proj (i : Fin 3) : project (t i) = f i := AddCircle.coe_equivIco
  have first (i : Fin 3) (hi : 0 ≠ i) : x < (t i : ℝ) :=
    lt_of_le_of_ne (t i).property.1 fun h ↦
      hinj.ne hi (hx.symm.trans ((congrArg project h).trans (proj i)))
  have hne : (t 1 : ℝ) ≠ (t 2 : ℝ) := fun h ↦
    hinj.ne (by decide : (1 : Fin 3) ≠ 2) ((proj 1).symm.trans ((congrArg project h).trans (proj 2)))
  have hcommon (i : Fin 3) : project (t i) ∈ closure U ∩ closure V := (proj i) ▸ hf i
  apply hni
  rcases lt_or_gt_of_ne hne with h12 | h21
  · exact interlaces_of_ordered_common hdis (first 1 (by decide)) h12 (t 2).property.2
      (hx ▸ hf 0) (hcommon 1) (hcommon 2)
  · exact interlaces_of_ordered_common hdis (first 2 (by decide)) h21 (t 1).property.2
      (hx ▸ hf 0) (hcommon 2) (hcommon 1)

private theorem sin_pos_of_lt_of_lt_add_three {x y : ℝ} (h : y < x) (h' : x < y + 3) :
    0 < Real.sin ((x-y) * (Real.pi/3)) := by
  have hp : 0 < Real.pi/3 := by positivity
  apply Real.sin_pos_of_pos_of_lt_pi (mul_pos (sub_pos.mpr h) hp)
  calc (x-y) * (Real.pi/3) < 3 * (Real.pi/3) := mul_lt_mul_of_pos_right (by linarith) hp
       _ = Real.pi := by ring

private theorem sin_neg_of_lt_of_lt_add_three {x y : ℝ} (h : x < y) (h' : y < x + 3) :
    Real.sin ((x-y) * (Real.pi/3)) < 0 := by
  rw [show (x-y) * (Real.pi/3) = -((y-x) * (Real.pi/3)) by ring, Real.sin_neg]
  exact neg_lt_zero.mpr (sin_pos_of_lt_of_lt_add_three h h')

variable {R : Rim Letter} (e : ℝ → ℝ)
    (he : ∀ v : ℝ, (↑v : Axis) ∈ axes R B → e v = 1 ∨ e v = -1)
    (hsign : ∀ a : ℝ, (↑a : Axis) ∈ axes R A →
      ∀ v : ℝ, (↑v : Axis) ∈ axes R B → ∀ w : ℝ, (↑w : Axis) ∈ axes R B →
        0 ≤ (e v * Real.sin ((a-v)*(Real.pi/3))) * (e w * Real.sin ((a-w)*(Real.pi/3))))
include e he hsign

/-- The normalized-real sign hypothesis gives the exact last premise of
`HNCat.Wheel.C4.impossible`. No relation between signs at different lifts
of one B-axis is assumed. -/
theorem noInterlacing_of_sign : ¬ Interlaces (axes R A) (axes R B) := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, hda, ha, hb, hc, hd⟩
  have sab := sin_neg_of_lt_of_lt_add_three hab (by linarith)
  have sad := sin_neg_of_lt_of_lt_add_three (hab.trans (hbc.trans hcd)) hda
  have scb := sin_pos_of_lt_of_lt_add_three hbc (by linarith)
  have scd := sin_neg_of_lt_of_lt_add_three hcd (by linarith)
  have sa := hsign a ha b hb d hd
  have sc := hsign c hc b hb d hd
  rw [mul_mul_mul_comm] at sa sc
  have en (v : ℝ) (hv : project v ∈ axes R B) : e v ≠ 0 := by
    rcases he v hv with h | h <;> norm_num [h]
  rcases lt_or_gt_of_ne (mul_ne_zero (en b hb) (en d hd)) with h | h
  · exact sa.not_gt (mul_neg_of_neg_of_pos h (mul_pos_of_neg_of_neg sab sad))
  · exact sc.not_gt (mul_neg_of_pos_of_neg h (mul_neg_of_pos_of_neg scb scd))

/-- The same sign test rules out even an arbitrary injective common
closure triple, as needed for the closure-based C4 trace interface. -/
theorem noThree_of_sign : NoThree (axes R A) (axes R B) :=
  noThree_of_noInterlacing (disjoint_axes R) (noInterlacing_of_sign e he hsign)

end HNCat.Wheel.C4
