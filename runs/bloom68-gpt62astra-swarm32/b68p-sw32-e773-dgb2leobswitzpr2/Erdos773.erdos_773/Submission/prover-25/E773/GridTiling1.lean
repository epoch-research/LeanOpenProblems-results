import FormalConjecturesUtil

/-!
# Horizontal representatives for a primitive Gaussian lattice

For `b = (r,s)` of norm `d`, the linear form `r*x + s*y` takes the value `d*u`
on `gm b (u,v)`. On translating by `(q*j,0)` it therefore detects `j` modulo
`d`, since both `r` and `q` are units modulo `d`.
-/

namespace E773.Grid1

/-- Gaussian multiplication in integer coordinates. -/
def gm (b w : ℤ × ℤ) : ℤ × ℤ :=
  (b.1 * w.1 - b.2 * w.2, b.2 * w.1 + b.1 * w.2)

/-- Squared norm of the lattice generator. -/
def dn (b : ℤ × ℤ) : ℤ := b.1 ^ 2 + b.2 ^ 2

variable (b : ℤ × ℤ) (q : ℤ)

/-- The `j`-th horizontal translate of the lattice parametrized by `gm b`. -/
def tilingMap (p : Fin (dn b).toNat × (ℤ × ℤ)) : ℤ × ℤ :=
  ((gm b p.2).1 + q * (p.1.val : ℤ), (gm b p.2).2)

/-- Compute the coset index by multiplying the detecting form by the Bézout
inverse of `b.1 * q`, then taking the least nonnegative residue. -/
def tilingIndex (hd : 0 < dn b) (z : ℤ × ℤ) : Fin (dn b).toNat :=
  let k := (b.1 * q).gcdA (dn b) * (b.1 * z.1 + b.2 * z.2)
  ⟨(k % dn b).toNat, (Int.toNat_lt_toNat hd).2 (Int.emod_lt_of_pos k hd)⟩

/-- Remove the horizontal shift, multiply by the conjugate, and divide by the norm. -/
def tilingInv (hd : 0 < dn b) (z : ℤ × ℤ) : Fin (dn b).toNat × (ℤ × ℤ) :=
  let j := tilingIndex b q hd z
  let x := z.1 - q * (j.val : ℤ)
  (j, ((b.1 * x + b.2 * z.2) / dn b, (b.1 * z.2 - b.2 * x) / dn b))

private theorem inv_modEq_iff {a d j t : ℤ} (h : IsCoprime a d) :
    j ≡ a.gcdA d * t [ZMOD d] ↔ a * j ≡ t [ZMOD d] := by
  have hi : a * a.gcdA d ≡ 1 [ZMOD d] := by
    apply Int.modEq_iff_add_fac.2
    exact ⟨a.gcdB d, by simpa [Int.isCoprime_iff_gcd_eq_one.mp h] using Int.gcd_eq_gcd_ab a d⟩
  constructor
  · intro e
    exact (e.mul_left a).trans (by simpa [← mul_assoc] using hi.mul_right t)
  · intro e
    calc
      j ≡ (a * a.gcdA d) * j [ZMOD d] := by simpa using hi.symm.mul_right j
      _ = a.gcdA d * (a * j) := by ring
      _ ≡ _ [ZMOD d] := e.mul_left _

private theorem gm_eq_iff {b w z : ℤ × ℤ} (hd : 0 < dn b) :
    gm b w = z ↔ dn b * w.1 = b.1 * z.1 + b.2 * z.2 ∧
      dn b * w.2 = b.1 * z.2 - b.2 * z.1 := by
  constructor
  · rintro rfl
    constructor <;> dsimp [gm, dn] <;> ring
  · rintro ⟨hu, hv⟩
    apply Prod.ext <;> apply mul_left_cancel₀ hd.ne' <;> dsimp [gm, dn] at *
    · linear_combination b.1 * hu - b.2 * hv
    · linear_combination b.2 * hu + b.1 * hv

variable (hb : IsCoprime b.1 b.2) (hd : 0 < dn b) (hq : IsCoprime q (dn b))
include hb hd hq

/-- Characterization of the unique index by a single linear congruence. -/
theorem tilingIndex_eq_iff (z : ℤ × ℤ) (j : Fin (dn b).toNat) :
    tilingIndex b q hd z = j ↔ (b.1 * q) * (j.val : ℤ) ≡ b.1 * z.1 + b.2 * z.2 [ZMOD dn b] := by
  have hr : IsCoprime b.1 (dn b) := (Int.isCoprime_of_sq_sum hb.symm).symm
  have hj : (j.val : ℤ) < dn b := by have := j.isLt; omega
  rw [← inv_modEq_iff (hr.mul_left hq), Int.ModEq,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hj, Fin.ext_iff, ← Int.ofNat_inj]
  simp only [tilingIndex, Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne'), eq_comm]

theorem tilingInv_leftInverse : Function.LeftInverse (tilingInv b q hd) (tilingMap b q) := by
  rintro ⟨j, w⟩
  have hj : tilingIndex b q hd (tilingMap b q (j, w)) = j := by
    apply (tilingIndex_eq_iff b q hb hd hq _ j).2
    exact Int.modEq_iff_add_fac.2 ⟨w.1, by dsimp [tilingMap, gm, dn]; ring⟩
  obtain ⟨hu, hv⟩ := (gm_eq_iff (b := b) (w := w) hd).1 rfl
  dsimp only [tilingInv]
  rw [hj]
  simp [tilingMap, ← hu, ← hv, hd.ne']

theorem tilingInv_rightInverse : Function.RightInverse (tilingInv b q hd) (tilingMap b q) := by
  intro z
  let j := tilingIndex b q hd z
  let t : ℤ × ℤ := (z.1 - q * (j.val : ℤ), z.2)
  have hx : dn b ∣ b.1 * t.1 + b.2 * t.2 := by
    have hj := ((tilingIndex_eq_iff b q hb hd hq z j).1 rfl).dvd
    convert! hj using 1
    dsimp [t]
    ring
  have hy : dn b ∣ b.1 * t.2 - b.2 * t.1 := by
    apply (Int.isCoprime_of_sq_sum hb.symm).dvd_of_dvd_mul_left
    rw [show b.1 * (b.1 * t.2 - b.2 * t.1) =
      dn b * t.2 - b.2 * (b.1 * t.1 + b.2 * t.2) by dsimp [dn]; ring]
    exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_right hx _)
  have hw : gm b (tilingInv b q hd z).2 = t :=
    (gm_eq_iff hd).2 ⟨Int.mul_ediv_cancel' hx, Int.mul_ediv_cancel' hy⟩
  change ((gm b _).1 + q * (j.val : ℤ), (gm b _).2) = z
  rw [hw]
  simp [t]

/-- Exact reindexing by a horizontal coset index and a lattice parameter. -/
@[simps apply symm_apply]
def tilingEquiv : (Fin (dn b).toNat × (ℤ × ℤ)) ≃ (ℤ × ℤ) where
  toFun := tilingMap b q
  invFun := tilingInv b q hd
  left_inv := tilingInv_leftInverse b q hb hd hq
  right_inv := tilingInv_rightInverse b q hb hd hq

theorem tilingMap_injective : Function.Injective (tilingMap b q) :=
  (tilingEquiv b q hb hd hq).injective

theorem tilingMap_surjective : Function.Surjective (tilingMap b q) :=
  (tilingEquiv b q hb hd hq).surjective

theorem tilingMap_bijective : Function.Bijective (tilingMap b q) :=
  (tilingEquiv b q hb hd hq).bijective

end E773.Grid1
