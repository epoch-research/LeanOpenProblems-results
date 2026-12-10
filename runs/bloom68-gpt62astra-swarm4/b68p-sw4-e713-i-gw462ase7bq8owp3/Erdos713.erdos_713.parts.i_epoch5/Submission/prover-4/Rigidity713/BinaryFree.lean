import Submission.Rigidity713.BinaryHost

/-! # The split-Fano obstruction is absent in characteristic two

Put `C` at the origin and subtract the slope of `O`. Write `(Z,Y)` for the
resulting coordinates. Off `O`, use the chart `(x,y) = (Z/Y, 1/Y)`. A pencil
through `A` on `O` is described in this chart by the level sets of `x - Z(A) y`.
The four cells of a putative copy are thus a parallelogram. In characteristic
two, if one diagonal has constant `x`, so does the other; the two different
lines `w` and `t` of the obstruction would have to be the same line.
-/

open SimpleGraph

namespace Rigidity713.Binary

variable {K : Type*} [Field K]

private def Z (C U : XY K) : K := U.1 - C.1
private def Y (C O U : XY K) : K := U.2 - C.2 - O.1 * Z C U
private def xCoord (C O U : XY K) : K := Z C U / Y C O U
private def yCoord (C O U : XY K) : K := (Y C O U)⁻¹

/-- Read the label of the `A`-line containing `U` from the chart coordinates. -/
private lemma axis_coord {C O A L U : XY K} (hc : Inc C O) (ha : Inc A O)
    (hal : Inc A L) (hul : Inc U L) (hua : U ≠ A) (hlo : L ≠ O) :
    xCoord C O U - Z C A * yCoord C O U = (L.1 - O.1)⁻¹ := by
  have hd : U.1 - A.1 ≠ 0 := sub_ne_zero.mpr fun e => hua (eq_of_fst hul hal e)
  have hm : L.1 - O.1 ≠ 0 := sub_ne_zero.mpr fun e => hlo (eq_of_fst hal.symm ha.symm e)
  have hy : Y C O U = (U.1 - A.1) * (L.1 - O.1) := by
    unfold Y Z
    linear_combination hul.snd_eq - hal.snd_eq + ha.snd_eq - hc.snd_eq
  calc
    _ = (U.1 - A.1) / Y C O U := by unfold xCoord yCoord Z; ring
    _ = _ := by rw [hy]; field_simp

/-- Two distinct pencil parameters give the additive rectangle identity. -/
private lemma rectangle_sum {a b xp xq xr xs yp yq yr ys : K} (hab : a ≠ b)
    (hi : xp - a * yp = xq - a * yq) (hj : xr - a * yr = xs - a * ys)
    (hh : xp - b * yp = xr - b * yr) (hk : xq - b * yq = xs - b * ys) :
    xp + xs = xq + xr := by
  have h : (a - b) * ((xp + xs) - (xq + xr)) = 0 := by
    linear_combination a * hh - a * hk - b * hi + b * hj
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab))

/-- There is no injective adjacency-preserving realization of `B` in the
polarity graph on a field of characteristic two. -/
theorem host_free [CharP K 2] : B.Free (host K) := by
  rintro ⟨f⟩
  let z (u : BNode) := Z (f .c) (f u)
  let x (u : BNode) := xCoord (f .c) (f .o) (f u)
  let y (u : BNode) := yCoord (f .c) (f .o) (f u)
  let m (l : BNode) := (f l).1 - (f .o).1
  have inc {u l : BNode} (h : u.flag l) : Inc (f u) (f l) :=
    (f.toHom.map_adj (show B.Adj u l from Or.inl h)).2
  have val (anchor l u : BNode)
      (h : anchor.flag .o ∧ anchor.flag l ∧ u.flag l ∧ u ≠ anchor ∧ l ≠ .o) :
      x u - z anchor * y u = (m l)⁻¹ := by
    obtain ⟨hao, hal, hul, hua, hlo⟩ := h
    exact axis_coord (inc trivial) (inc hao) (inc hal) (inc hul)
      (f.injective.ne hua) (f.injective.ne hlo)
  have hab : z .a ≠ z .b := fun e => f.injective.ne (by decide : BNode.a ≠ .b)
    (eq_of_fst (L := f .o) (inc trivial) (inc trivial) (sub_left_inj.mp e))
  have hsum := rectangle_sum hab
    ((val .a .i .p (by simp [BNode.flag])).trans (val .a .i .q (by simp [BNode.flag])).symm)
    ((val .a .j .r (by simp [BNode.flag])).trans (val .a .j .s (by simp [BNode.flag])).symm)
    ((val .b .h .p (by simp [BNode.flag])).trans (val .b .h .r (by simp [BNode.flag])).symm)
    ((val .b .k .q (by simp [BNode.flag])).trans (val .b .k .s (by simp [BNode.flag])).symm)
  have cval (l u : BNode) (h : BNode.c.flag l ∧ u.flag l ∧ u ≠ .c ∧ l ≠ .o) :
      x u = (m l)⁻¹ := by
    simpa only [z, Z, sub_self, zero_mul, sub_zero] using val .c l u ⟨trivial, h⟩
  have hps := (cval .z .p (by simp [BNode.flag])).trans (cval .z .s (by simp [BNode.flag])).symm
  have hqr : x .q = x .r := CharTwo.add_eq_zero.mp (by rw [← hsum, hps, CharTwo.add_self_eq_zero])
  have he : (m .w)⁻¹ = (m .t)⁻¹ :=
    (cval .w .q (by simp [BNode.flag])).symm.trans (hqr.trans (cval .t .r (by simp [BNode.flag])))
  exact f.injective.ne (by decide : BNode.w ≠ .t) (eq_of_fst (L := f .c)
    (inc (u := .c) (l := .w) trivial).symm (inc (u := .c) (l := .t) trivial).symm
    (sub_left_inj.mp (inv_inj.mp he)))

end Rigidity713.Binary
