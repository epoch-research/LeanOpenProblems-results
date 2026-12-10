import Submission.Encoding

/-! # The split-Fano obstruction in the biaffine polarity graph

Use line `0` as a reference. For any other line in a pencil centered on line `0`,
use the reciprocal of its slope difference from line `0` as its new coordinate.
At a corner of the quadrangle, the first coordinate of a pencil center is an
*affine-linear* function of this new line coordinate, the same function for all
three pencils through that corner. This gives the rectangle identity below.
-/

open SimpleGraph

namespace E713

/-- The loop-deleted biaffine polarity graph. -/
def biaffine (K : Type*) [Field K] : SimpleGraph (K × K) where
  Adj u v := u ≠ v ∧ u.2 + v.2 = u.1 * v.1
  symm.symm := by
    rintro u v ⟨hne, h⟩
    exact ⟨hne.symm, by rwa [add_comm, mul_comm]⟩
  loopless.irrefl := by intro u h; exact h.1 rfl

section
variable {K : Type*} [Field K]

/-- On the neighborhood of a fixed vertex, the first coordinate is injective. -/
private theorem eq_of_common_neighbor {p q l : K × K}
    (hp : (biaffine K).Adj p l) (hq : (biaffine K).Adj q l) (hx : p.1 = q.1) : p = q := by
  have he := hp.2
  rw [hx] at he
  exact Prod.ext hx (add_right_cancel (he.trans hq.2.symm))

/-- `(x₀,y₀)` is on both the reference line and `(a,b)`; `(x,y)` is on `(a,b)`.
Solving for `x₀` exhibits its affine dependence on the reciprocal slope difference. -/
private theorem pencil_coordinate {x₀ y₀ x y a₀ b₀ a b : K}
    (hp : y + b = x * a) (hc : y₀ + b = x₀ * a) (hc₀ : y₀ + b₀ = x₀ * a₀)
    (ha : a - a₀ ≠ 0) : x₀ = x + (x * a₀ - y - b₀) * (a - a₀)⁻¹ := by
  field_simp [ha]
  linear_combination hp - hc + hc₀

/-- In characteristic two, if one diagonal of a row-plus-column array is constant,
then the other diagonal is constant as well. -/
private theorem split_diagonal [CharP K 2] {r₁ r₂ c₁ c₂ t u v : K}
    (h₁₁ : t = r₁ + c₁) (h₁₂ : u = r₁ + c₂) (h₂₁ : v = r₂ + c₁) (h₂₂ : t = r₂ + c₂) :
    u = v := by
  apply CharTwo.add_eq_zero.mp
  calc
    u + v = (r₁ + c₁) + (r₂ + c₂) := by rw [h₁₂, h₂₁]; abel
    _ = t + t := by rw [← h₁₁, ← h₂₂]
    _ = 0 := CharTwo.add_self_eq_zero t

end

/-- No injective copy of the split-Fano incidence graph occurs in characteristic two. -/
theorem biaffine_free_B (K : Type*) [Field K] [CharP K 2] : B.Free (biaffine K) := by
  rintro ⟨f⟩
  let P (p : Fin 7) := f (.inl p)
  let L (j : Fin 8) := f (.inr j)
  have edge {p : Fin 7} {j : Fin 8} (h : incB p j) : (biaffine K).Adj (P p) (L j) :=
    f.toHom.map_adj (show B.Adj (.inl p) (.inr j) from h)
  have line_eq {q : Fin 7} {j k : Fin 8} (hj : incB q j) (hk : incB q k)
      (he : (L j).1 = (L k).1) : j = k :=
    Sum.inr.inj (f.injective (eq_of_common_neighbor (edge hj).symm (edge hk).symm he))
  let s (j : Fin 8) := ((L j).1 - (L 0).1)⁻¹
  let h (p : Fin 7) := (P p).1 * (L 0).1 - (P p).2 - (L 0).2
  have normalize {p q : Fin 7} {j : Fin 8} (hq : incB q 0)
      (hj : j ≠ 0 ∧ incB q j ∧ incB p j) : (P q).1 = (P p).1 + h p * s j :=
    pencil_coordinate (edge hj.2.2).2 (edge hj.2.1).2 (edge hq).2
      (sub_ne_zero.mpr (fun he ↦ hj.1 (line_eq hj.2.1 hq he)))
  -- The three normalized coordinates at a corner interpolate the center coordinates X,Y,D.
  have corner (p : Fin 7) (r c d : Fin 8) (hr : r ≠ 0 ∧ incB 0 r ∧ incB p r)
      (hc : c ≠ 0 ∧ incB 1 c ∧ incB p c) (hd : d ≠ 0 ∧ incB 2 d ∧ incB p d) :
      ((P 1).1 - (P 0).1) * s d = ((P 1).1 - (P 2).1) * s r + ((P 2).1 - (P 0).1) * s c := by
    rw [normalize (by decide : incB 0 0) hr, normalize (by decide : incB 1 0) hc,
      normalize (by decide : incB 2 0) hd]
    ring
  have split := split_diagonal
    (corner 3 1 3 5 (by decide) (by decide) (by decide))
    (corner 4 1 4 6 (by decide) (by decide) (by decide))
    (corner 5 2 3 7 (by decide) (by decide) (by decide))
    (corner 6 2 4 5 (by decide) (by decide) (by decide))
  have hyx : (P 1).1 ≠ (P 0).1 := by
    intro he
    have e := eq_of_common_neighbor (edge (by decide : incB 1 0)) (edge (by decide : incB 0 0)) he
    exact (by decide : (1 : Fin 7) ≠ 0) (Sum.inl.inj (f.injective e))
  have hs : s 6 = s 7 := mul_left_cancel₀ (sub_ne_zero.mpr hyx) split
  have he : (L 6).1 = (L 7).1 := by simpa [s] using hs
  exact (by decide : (6 : Fin 8) ≠ 7) (line_eq (by decide : incB 2 6) (by decide : incB 2 7) he)

#print axioms biaffine_free_B

end E713
