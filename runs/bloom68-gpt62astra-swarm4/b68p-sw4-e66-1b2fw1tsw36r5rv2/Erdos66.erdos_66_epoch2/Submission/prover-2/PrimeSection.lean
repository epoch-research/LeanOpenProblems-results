import FormalConjecturesUtil

/-!
# Short sections closed under integral midpoints

In an integral basis we order points first by squared Euclidean norm and then by
lexicographic order on coordinates. The change in this key under a fixed
translation is affine in the starting point. Thus a midpoint of two fiber
minima is again a fiber minimum, including in the case of ties.

For `prime_short_midpoint_section`, a collision of two digit vectors supplies a
nonzero short kernel element in the order. Its products with the basis vectors
form a nonsingular integral matrix. Flooring rational column coefficients gives
a compact representative in each fiber, hence a height bound for the minimizing
section. Only nonsingularity, not a determinant lower bound, is used.
-/

namespace PrimeColor

section Additive

variable {M G : Type*} [AddCommGroup M] [AddCommGroup G] {d : ℕ}
variable (b : Module.Basis (Fin d) ℤ M)

/-- Squared Euclidean norm in integral coordinates. -/
noncomputable def sectionSqNorm (x : M) : ℤ := ∑ i, (b.equivFun x i) ^ 2

private noncomputable def sectionKey (x : M) : Lex (ℤ × Lex (Fin d → ℤ)) :=
  toLex (sectionSqNorm b x, toLex (b.equivFun x))

private theorem sectionKey_injective : Function.Injective (sectionKey b) := fun _ _ h ↦
  b.equivFun.injective (congrArg (fun z : Lex (ℤ × Lex (Fin d → ℤ)) ↦ ofLex (ofLex z).2) h)

private theorem coord_sq_le_sectionSqNorm (x : M) (i : Fin d) :
    (b.equivFun x i) ^ 2 ≤ sectionSqNorm b x :=
  Finset.single_le_sum (f := fun j ↦ (b.equivFun x j) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

private theorem sectionSqNorm_sublevel_finite (q : ℤ) :
    {x | sectionSqNorm b x ≤ q}.Finite := by
  let lo : Fin d → ℤ := fun _ ↦ -q
  let hi : Fin d → ℤ := fun _ ↦ q
  apply ((Set.finite_Icc lo hi).preimage b.equivFun.injective.injOn).subset
  intro x hx
  have h (i : Fin d) : |b.equivFun x i| ≤ q := by
    rw [← Int.natCast_natAbs]
    exact (Int.natAbs_le_self_sq _).trans ((coord_sq_le_sectionSqNorm b x i).trans hx)
  exact ⟨fun i ↦ (abs_le.mp (h i)).1, fun i ↦ (abs_le.mp (h i)).2⟩

private theorem exists_sectionKey_min (f : M →+ G) (hf : Function.Surjective f) (v : G) :
    ∃ x, f x = v ∧ ∀ y, f y = v → sectionKey b x ≤ sectionKey b y := by
  obtain ⟨a, ha⟩ := hf v
  let s : Set M := {x | f x = v ∧ sectionSqNorm b x ≤ sectionSqNorm b a}
  have hs : s.Finite := (sectionSqNorm_sublevel_finite b _).subset fun _ hx ↦ hx.2
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image s (sectionKey b) hs ⟨a, ha, le_rfl⟩
  refine ⟨x, hx.1, fun y hy ↦ ?_⟩
  by_cases h : sectionSqNorm b y ≤ sectionSqNorm b a
  · exact hmin y ⟨hy, h⟩
  · exact Prod.Lex.toLex_le_toLex.mpr (.inl (lt_of_le_of_lt hx.2 (lt_of_not_ge h)))

/-- The key differences at the endpoints sum to twice the difference at the midpoint. -/
private theorem sectionKey_diff_midpoint (x y t k : M) (h : x + y = 2 • t) :
    (sectionKey b (x + k) - sectionKey b x) + (sectionKey b (y + k) - sectionKey b y) =
      (sectionKey b (t + k) - sectionKey b t) + (sectionKey b (t + k) - sectionKey b t) := by
  apply ofLex.injective
  apply Prod.ext
  · change (sectionSqNorm b (x + k) - sectionSqNorm b x) +
        (sectionSqNorm b (y + k) - sectionSqNorm b y) =
      (sectionSqNorm b (t + k) - sectionSqNorm b t) + (sectionSqNorm b (t + k) - sectionSqNorm b t)
    simp only [sectionSqNorm, map_add, Pi.add_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi := congrArg (fun z ↦ b.equivFun z i) h
    simp only [two_nsmul, map_add, Pi.add_apply] at hi
    linear_combination 2 * b.equivFun k i * hi
  · change (b.equivFun (x + k) - b.equivFun x) + (b.equivFun (y + k) - b.equivFun y) =
      (b.equivFun (t + k) - b.equivFun t) + (b.equivFun (t + k) - b.equivFun t)
    simp

/-- Any surjection from a finite free additive group has a shortest-point section
whose image is closed under all integral midpoints. The minimality statement
allows separate estimates on the size, using *any* representatives. -/
theorem exists_shortest_midpoint_section (f : M →+ G) (hf : Function.Surjective f) :
    ∃ r : G → M, (∀ v, f (r v) = v) ∧
      (∀ v x, f x = v → sectionSqNorm b (r v) ≤ sectionSqNorm b x) ∧
      ∀ v w t, r v + r w = 2 • t → t = r (f t) := by
  choose r hr hm using exists_sectionKey_min b f hf
  refine ⟨r, hr, fun v x hx ↦ (Prod.Lex.toLex_le_toLex'.mp (hm v x hx)).1, ?_⟩
  intro v w t ht
  let k := r (f t) - t
  have hk : f k = 0 := by simp [k, hr]
  have hmin (u : G) := hm u (r u + k) (by simp [hr, hk])
  have hpos := add_nonneg (sub_nonneg.mpr (hmin v)) (sub_nonneg.mpr (hmin w))
  rw [sectionKey_diff_midpoint b _ _ _ k ht] at hpos
  have htk : t + k = r (f t) := by simp [k]
  rw [htk] at hpos
  apply sectionKey_injective b
  apply le_antisymm _ (hm (f t) t rfl)
  by_contra! hn
  exact (not_lt_of_ge hpos) (add_neg (sub_neg.mpr hn) (sub_neg.mpr hn))

/-- A shortest point has height at most `d * B` if any point competing with it
has all coordinates of absolute value at most `B`. -/
private theorem section_height_le_of_box {x y : M} {B : ℕ}
    (hxy : sectionSqNorm b x ≤ sectionSqNorm b y)
    (hy : ∀ i, (b.repr y i).natAbs ≤ B) :
    (∑ i, (b.repr x i).natAbs) ≤ d * B := by
  have hcast (z : M) : ((∑ i, (b.repr z i).natAbs ^ 2 : ℕ) : ℤ) = sectionSqNorm b z := by
    simp only [Nat.cast_sum, Nat.cast_pow, Int.natAbs_pow_two, sectionSqNorm,
      Module.Basis.equivFun_apply]
  rw [← hcast x, ← hcast y] at hxy
  have hq : (∑ i, (b.repr x i).natAbs ^ 2) ≤ ∑ i, (b.repr y i).natAbs ^ 2 := by
    exact_mod_cast hxy
  apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  calc
    _ ≤ d * ∑ i, (b.repr x i).natAbs ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i ↦ (b.repr x i).natAbs))
    _ ≤ d * ∑ i, (b.repr y i).natAbs ^ 2 := Nat.mul_le_mul_left _ hq
    _ ≤ d * ∑ _i : Fin d, B ^ 2 := Nat.mul_le_mul_left _
      (Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (hy i) _)
    _ = (d * B) ^ 2 := by simp [sq, mul_left_comm, mul_comm]

/-- Compact representatives in a box yield a comparably short midpoint section. -/
theorem exists_short_midpoint_section_of_box (f : M →+ G) {B : ℕ}
    (hbox : ∀ v, ∃ x, f x = v ∧ ∀ i, (b.repr x i).natAbs ≤ B) :
    ∃ r : G → M, (∀ v, f (r v) = v) ∧
      (∀ v, (∑ i, (b.repr (r v) i).natAbs) ≤ d * B) ∧
      ∀ v w t, r v + r w = 2 • t → t = r (f t) := by
  obtain ⟨r, hr, hm, ht⟩ := exists_shortest_midpoint_section b f fun v ↦
    (hbox v).imp fun _ h ↦ h.1
  refine ⟨r, hr, fun v ↦ ?_, ht⟩
  obtain ⟨x, hx, hB⟩ := hbox v
  exact section_height_le_of_box b (hm v x hx) hB

end Additive

section Rounding

variable {d : ℕ}

/-- Floor the unique rational column coefficients of `x`. The integral
remainder has coordinate bounds given by the absolute row sums of `A`;
there is no factor depending on the determinant or on the index. -/
theorem exists_sub_mulVec_le_row_sum (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0)
    (x : Fin d → ℤ) : ∃ z : Fin d → ℤ,
      ∀ i, (x i - A.mulVec z i).natAbs ≤ ∑ j, (A i j).natAbs := by
  let R : Matrix (Fin d) (Fin d) ℚ := A.map fun n ↦ (n : ℚ)
  let xq : Fin d → ℚ := fun i ↦ (x i : ℚ)
  let a := R⁻¹.mulVec xq
  let z : Fin d → ℤ := fun j ↦ ⌊a j⌋
  have hdet : IsUnit R.det := by
    apply isUnit_iff_ne_zero.mpr
    change (A.map fun n ↦ (n : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hA
  have hsolve : R.mulVec a = xq := by
    rw [show a = R⁻¹.mulVec xq from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv R hdet, Matrix.one_mulVec]
  refine ⟨z, fun i ↦ ?_⟩
  have hx : ∑ j, (A i j : ℚ) * a j = (x i : ℚ) := congrFun hsolve i
  have hid : ((x i - A.mulVec z i : ℤ) : ℚ) = ∑ j, (A i j : ℚ) * Int.fract (a j) := by
    rw [Int.cast_sub, Matrix.mulVec_apply_eq_sum, Int.cast_sum]
    simp only [Int.cast_mul, ← hx, ← Finset.sum_sub_distrib, Int.fract, mul_sub, z]
  have hh : |((x i - A.mulVec z i : ℤ) : ℚ)| ≤ ∑ j, |(A i j : ℚ)| := by
    rw [hid]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (a j))]
    exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le
  have habs (n : ℤ) : (n.natAbs : ℚ) = |(n : ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact (Nat.cast_le (α := ℚ)).mp (by simpa only [Nat.cast_sum, habs] using hh)

variable {M G : Type*} [AddCommGroup M] [AddCommGroup G]
variable (b : Module.Basis (Fin d) ℤ M)

/-- Coordinate matrix of a proposed family of kernel columns. -/
noncomputable def sectionColumnMatrix (c : Fin d → M) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j ↦ b.equivFun (c j) i

/-- A full-rank family of kernel vectors with entries bounded by `L` gives
representatives with every coordinate bounded by `d * L`. The family need not
be a basis of the entire kernel. -/
theorem compact_rep_of_kernel_columns (f : M →+ G) (c : Fin d → M)
    (hc : ∀ j, f (c j) = 0) (hdet : (sectionColumnMatrix b c).det ≠ 0)
    {L : ℕ} (hL : ∀ i j, (b.repr (c j) i).natAbs ≤ L) (x : M) :
    ∃ y, f y = f x ∧ ∀ i, (b.repr y i).natAbs ≤ d * L := by
  let A := sectionColumnMatrix b c
  obtain ⟨z, hz⟩ := exists_sub_mulVec_le_row_sum A hdet (b.equivFun x)
  let y := x - ∑ j, z j • c j
  refine ⟨y, by simp [y, hc], fun i ↦ ?_⟩
  have hy : b.equivFun y i = b.equivFun x i - A.mulVec z i := by
    simp [y, A, sectionColumnMatrix, Matrix.mulVec_apply_eq_sum, Finset.sum_apply,
      zsmul_eq_mul, mul_comm]
  change (b.equivFun y i).natAbs ≤ _
  rw [hy]
  refine (hz i).trans ?_
  calc
    (∑ j, (A i j).natAbs) ≤ ∑ _j : Fin d, L := Finset.sum_le_sum fun j _ ↦ hL i j
    _ = d * L := by simp

/-- Determinant-free *size bound* for the shortest midpoint section from
any full-rank family of short kernel columns. -/
theorem exists_short_midpoint_section_of_kernel_columns (f : M →+ G)
    (hf : Function.Surjective f) (c : Fin d → M) (hc : ∀ j, f (c j) = 0)
    (hdet : (sectionColumnMatrix b c).det ≠ 0) {L : ℕ}
    (hL : ∀ i j, (b.repr (c j) i).natAbs ≤ L) :
    ∃ r : G → M, (∀ v, f (r v) = v) ∧
      (∀ v, (∑ i, (b.repr (r v) i).natAbs) ≤ d * (d * L)) ∧
      ∀ v w t, r v + r w = 2 • t → t = r (f t) := by
  apply exists_short_midpoint_section_of_box
  intro v
  obtain ⟨x, rfl⟩ := hf v
  exact compact_rep_of_kernel_columns b f c hc hdet hL x

end Rounding

section Pigeonhole

variable {M G : Type*} [AddCommGroup M] [AddCommGroup G] [Fintype G] {d : ℕ}
variable (b : Module.Basis (Fin d) ℤ M)

/-- If the digit cube has more points than the target, its differences
contain a nonzero kernel point with coordinates in `[-W, W]`. -/
theorem exists_nonzero_kernel_in_box (f : M →+ G) {W : ℕ}
    (hcard : Fintype.card G < (W + 1) ^ d) :
    ∃ u : M, u ≠ 0 ∧ f u = 0 ∧ ∀ i, (b.repr u i).natAbs ≤ W := by
  let lift (a : Fin d → Fin (W + 1)) := b.equivFun.symm fun i ↦ ((a i).val : ℤ)
  have hcoord (a : Fin d → Fin (W + 1)) : b.equivFun (lift a) = fun i ↦ ((a i).val : ℤ) :=
    b.equivFun.apply_symm_apply _
  have hinj : Function.Injective lift := by
    intro a a' heq
    have h := congrArg b.equivFun heq
    rw [hcoord, hcoord] at h
    funext i
    apply Fin.ext
    exact_mod_cast congrFun h i
  obtain ⟨a, a', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a ↦ f (lift a))
    (by simpa only [Fintype.card_fun, Fintype.card_fin] using hcard)
  refine ⟨lift a - lift a', sub_ne_zero.mpr (hinj.ne hne), ?_, fun i ↦ ?_⟩
  · simpa [map_sub] using sub_eq_zero.mpr heq
  change (b.equivFun (lift a - lift a') i).natAbs ≤ W
  rw [map_sub, Pi.sub_apply, hcoord, hcoord]
  apply (Nat.cast_le (α := ℤ)).mp
  rw [Int.natCast_natAbs, abs_le]
  dsimp only
  have := (a i).isLt
  have := (a' i).isLt
  omega

end Pigeonhole

section Order

variable {O : Type*} [CommRing O] {d : ℕ} (b : Module.Basis (Fin d) ℤ O)

/-- The largest absolute structure constant of multiplication in the basis. -/
private noncomputable def sectionMulMax : ℕ := Finset.univ.sup fun t : Fin d × Fin d × Fin d ↦
  (Algebra.leftMulMatrix b (b t.1) t.2.1 t.2.2).natAbs

/-- An explicit positive constant, depending only on the multiplication table in `b`. -/
noncomputable def shortSectionConstant : ℕ := d ^ 3 * sectionMulMax b + 1

private theorem section_mul_column_le {u : O} {W : ℕ} (hu : ∀ i, (b.repr u i).natAbs ≤ W)
    (i j : Fin d) : (b.repr (u * b j) i).natAbs ≤ d * (sectionMulMax b * W) := by
  rw [mul_comm u (b j), ← congrFun (Algebra.leftMulMatrix_mulVec_repr b (b j) u) i]
  change (∑ k, Algebra.leftMulMatrix b (b j) i k * b.repr u k).natAbs ≤ _
  calc
    _ ≤ ∑ k, (Algebra.leftMulMatrix b (b j) i k * b.repr u k).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _k : Fin d, sectionMulMax b * W := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Int.natAbs_mul]
      refine Nat.mul_le_mul ?_ (hu k)
      unfold sectionMulMax
      exact Finset.le_sup_of_le (Finset.mem_univ (j, i, k)) le_rfl
    _ = _ := by simp

variable [IsDomain O]

/-- For a surjection from an order onto a finite ring the size of the digit cube
alone gives a short midpoint section. The nonzero kernel point `u` supplies the
full-rank family `u * b j` because multiplication by `u` is injective. -/
theorem short_midpoint_section_of_finite_quotient {R : Type*} [CommRing R] [Fintype R]
    (f : O →+* R) (hf : Function.Surjective f) {W : ℕ}
    (hcard : Fintype.card R < (W + 1) ^ d) :
    ∃ r : R → O, (∀ v, f (r v) = v) ∧
      (∀ v, (∑ i, (b.repr (r v) i).natAbs) ≤ shortSectionConstant b * W) ∧
      ∀ v w t, r v + r w = 2 • t → t = r (f t) := by
  obtain ⟨u, hne, hu0, hu⟩ := exists_nonzero_kernel_in_box b f.toAddMonoidHom hcard
  change f u = 0 at hu0
  let c (j : Fin d) := u * b j
  have hc (j : Fin d) : f.toAddMonoidHom (c j) = 0 := by
    change f (u * b j) = 0
    rw [map_mul, hu0, zero_mul]
  have hmat : sectionColumnMatrix b c = Algebra.leftMulMatrix b u := by
    ext i j
    exact (Algebra.leftMulMatrix_eq_repr_mul b u i j).symm
  have hdet : (sectionColumnMatrix b c).det ≠ 0 := by
    have : Module.Free ℤ O := Module.Free.of_basis b
    have : Module.Finite ℤ O := Module.Finite.of_basis b
    rw [hmat, Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix]
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
      (LinearMap.ker_eq_bot_of_injective (mul_right_injective₀ hne))
  obtain ⟨r, hr, hshort, hmid⟩ := exists_short_midpoint_section_of_kernel_columns b
    f.toAddMonoidHom hf c hc hdet (section_mul_column_le b hu)
  refine ⟨r, hr, fun v ↦ (hshort v).trans ?_, hmid⟩
  calc
    d * (d * (d * (sectionMulMax b * W))) = (d ^ 3 * sectionMulMax b) * W := by ring
    _ ≤ shortSectionConstant b * W := Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- Direct `ZMod` specialization. Primality is not needed for this bound. -/
theorem zmod_short_midpoint_section {p : ℕ} [NeZero p] (f : O →+* ZMod p) {W : ℕ}
    (hcard : p < (W + 1) ^ d) :
    ∃ r : ZMod p → O, (∀ v, f (r v) = v) ∧
      (∀ v, (∑ i, (b.repr (r v) i).natAbs) ≤ shortSectionConstant b * W) ∧
      ∀ v w t, r v + r w = 2 • t → t = r (f t) :=
  short_midpoint_section_of_finite_quotient b f (ZMod.ringHom_surjective f)
    (by simpa only [ZMod.card] using hcard)

/-- A single positive basis-dependent constant works for all primes, maps and
widths. The section is short in the requested sum-of-absolute-coordinates height
and closed under every midpoint which exists in the order. -/
theorem prime_short_midpoint_section (_hd : 0 < d) :
    ∃ C : ℕ, 0 < C ∧ ∀ p : ℕ, p.Prime → ∀ (f : O →+* ZMod p) (W : ℕ),
      1 ≤ W → p < (W + 1) ^ d →
      ∃ r : ZMod p → O, (∀ v, f (r v) = v) ∧
        (∀ v, (∑ i : Fin d, (b.repr (r v) i).natAbs) ≤ C * W) ∧
        ∀ v w t, r v + r w = 2 • t → t = r (f t) := by
  refine ⟨shortSectionConstant b, Nat.succ_pos _, ?_⟩
  intro p hp f W _hW hcard
  have : NeZero p := ⟨hp.ne_zero⟩
  exact zmod_short_midpoint_section b f hcard

end Order

end PrimeColor

#print axioms PrimeColor.exists_shortest_midpoint_section
#print axioms PrimeColor.exists_short_midpoint_section_of_kernel_columns
#print axioms PrimeColor.short_midpoint_section_of_finite_quotient
#print axioms PrimeColor.prime_short_midpoint_section
