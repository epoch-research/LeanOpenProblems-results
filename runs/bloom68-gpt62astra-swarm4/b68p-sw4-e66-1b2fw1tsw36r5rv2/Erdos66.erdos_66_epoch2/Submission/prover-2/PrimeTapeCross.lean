import Submission.PrimeColorAPI

/-!
# Lifting tape crosses from a residue ring

One constant for the basis and the finite coefficient set controls every column
of a cross difference. The kernel estimate first kills the weighted sum in `O`;
then signed-digit uniqueness kills its columns, coordinate by coordinate.
-/

namespace PrimeColor

variable {O : Type*} [CommRing O] {d : ℕ}

/-- Twice the worst one-sided height bound for a product of a coefficient in `S`
with a column of coordinate size one, plus one for unconditional positivity. -/
noncomputable def tapeCrossK (b : Module.Basis (Fin d) ℤ O) (S : Finset O) : ℕ :=
  2 * S.sup (fun a ↦ d * (basisMulMax b * coordHeight b a) * d) + 1

theorem tapeCrossK_pos (b : Module.Basis (Fin d) ℤ O) (S : Finset O) :
    0 < tapeCrossK b S := Nat.succ_pos _

variable {b : Module.Basis (Fin d) ℤ O} {V : Type*} {r : V → O} {e M T : ℕ}

private theorem height_sub_le (b : Module.Basis (Fin d) ℤ O) (x y : O) :
    coordHeight b (x - y) ≤ coordHeight b x + coordHeight b y := by
  unfold coordHeight
  rw [map_sub, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ Int.natAbs_sub_le (b.repr x k) (b.repr y k)

private theorem tape_diff_height_le (t : Tape b r e M T) {x y : V}
    (h : t.bucket x = t.bucket y) (l : Fin e) :
    coordHeight b (t.digit x l - t.digit y l) ≤ d * T := by
  unfold coordHeight
  rw [map_sub]
  calc
    _ ≤ ∑ _k : Fin d, T := Finset.sum_le_sum fun k _ ↦ (t.close h l k).le
    _ = _ := by simp

/-- The height cost of a cross in one column is uniform over both multipliers
in `S` and over all pairs of endpoints with matching coarse observations. -/
theorem tape_cross_column_height_le (t : Tape b r e M T) (S : Finset O)
    {i j : O} (hi : i ∈ S) (hj : j ∈ S) {x x' y y' : V}
    (hx : t.bucket x = t.bucket x') (hy : t.bucket y = t.bucket y') (l : Fin e) :
    coordHeight b (j * (t.digit x l - t.digit x' l) - i * (t.digit y l - t.digit y' l)) ≤
      tapeCrossK b S * T := by
  let cost (a : O) := d * (basisMulMax b * coordHeight b a) * d
  let A := S.sup cost
  have side (a : O) (ha : a ∈ S) {u w : V} (h : t.bucket u = t.bucket w) :
      coordHeight b (a * (t.digit u l - t.digit w l)) ≤ A * T := by
    calc
      _ ≤ d * (basisMulMax b * coordHeight b a) * coordHeight b (t.digit u l - t.digit w l) :=
        coordHeight_mul_le b _ _
      _ ≤ d * (basisMulMax b * coordHeight b a) * (d * T) :=
        Nat.mul_le_mul_left _ (tape_diff_height_le t h l)
      _ ≤ A * T := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right T (Finset.le_sup (f := cost) ha)
  calc
    _ ≤ _ + _ := height_sub_le b _ _
    _ ≤ A * T + A * T := Nat.add_le_add (side j hj hx) (side i hi hy)
    _ ≤ tapeCrossK b S * T := by
      rw [← two_mul, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right T (Nat.le_succ _)

/-- Sum the coordinate triangle inequalities, interchanging the two finite sums
so that each `M^l` is paid just once against the height of its own column. -/
private theorem height_radix_sum_le (b : Module.Basis (Fin d) ℤ O) {B : ℕ}
    (hM : 0 < M) (z : Fin e → O) (hz : ∀ l, coordHeight b (z l) ≤ B) :
    coordHeight b (∑ l, (M : ℤ) ^ l.val • z l) ≤ e * M ^ (e - 1) * B := by
  calc
    _ = ∑ k, (∑ l, (M : ℤ) ^ l.val * b.equivFun (z l) k).natAbs := by
      change (∑ k, (b.equivFun _ k).natAbs) = _
      simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    _ ≤ ∑ k, ∑ l, ((M : ℤ) ^ l.val * b.equivFun (z l) k).natAbs :=
      Finset.sum_le_sum fun _ _ ↦ Int.natAbs_sum_le _ _
    _ = ∑ l, M ^ l.val * coordHeight b (z l) := by
      rw [Finset.sum_comm]
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, coordHeight, Finset.mul_sum]
      rfl
    _ ≤ ∑ _l : Fin e, M ^ (e - 1) * B := Finset.sum_le_sum fun l _ ↦
      Nat.mul_le_mul (Nat.pow_le_pow_right hM (Nat.le_sub_one_of_lt l.isLt)) (hz l)
    _ = _ := by simp [Nat.mul_assoc]

/-- `recover` uses one common offset; taking a difference removes it before
multiplication by either coefficient. -/
private theorem tape_cross_sum (t : Tape b r e M T) (i j : O) (x x' y y' : V) :
    (∑ l : Fin e, (M : ℤ) ^ l.val •
      (j * (t.digit x l - t.digit x' l) - i * (t.digit y l - t.digit y' l))) =
      j * (r x - r x') - i * (r y - r y') := by
  simp only [smul_sub, ← mul_smul_comm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← t.recover, add_sub_add_right_eq_sub]

/-- Lift modular crosses on `U ⊆ S` to exact crosses in every column. The only
prime/domain input needed here is the local kernel estimate `hC`: given the
uniform estimate of `prime_kernel_bound b`, specialize it to `p`, its primality
proof and `π`. The numerical arguments can be `sz.noCarry` and `sz.noKernel`. -/
theorem tape_crosses {p C : ℕ} (π : O →+* ZMod p) {r : ZMod p → O}
    (hr : ∀ a, π (r a) = a) (t : Tape b r e M T) (S U : Finset O) (hUS : U ⊆ S)
    (v w : O → ZMod p) (hb : ∀ i ∈ U, t.bucket (v i) = t.bucket (w i))
    (hc : ∀ i ∈ U, ∀ j ∈ U, π j * (v i - w i) = π i * (v j - w j))
    (hC : ∀ x : O, π x = 0 → x ≠ 0 → p ≤ C * coordHeight b x ^ d)
    (hnoCarry : tapeCrossK b S * T < M)
    (hnoKernel : C * (e * M ^ (e - 1) * tapeCrossK b S * T) ^ d < p) :
    ∀ i ∈ U, ∀ j ∈ U, ∀ l, j * (t.digit (v i) l - t.digit (w i) l) =
      i * (t.digit (v j) l - t.digit (w j) l) := by
  intro i hi j hj
  let z (l : Fin e) := j * (t.digit (v i) l - t.digit (w i) l) -
    i * (t.digit (v j) l - t.digit (w j) l)
  let X := j * (r (v i) - r (w i)) - i * (r (v j) - r (w j))
  have hcol (l : Fin e) : coordHeight b (z l) ≤ tapeCrossK b S * T :=
    tape_cross_column_height_le t S (hUS hi) (hUS hj) (hb i hi) (hb j hj) l
  have hsum : (∑ l, (M : ℤ) ^ l.val • z l) = X := tape_cross_sum t i j _ _ _ _
  have hker : π X = 0 := by simpa only [X, map_sub, map_mul, hr, sub_eq_zero] using hc i hi j hj
  have hzero : X = 0 := by
    by_contra hx
    have hH : coordHeight b X ≤ e * M ^ (e - 1) * tapeCrossK b S * T := by
      rw [← hsum]
      simpa only [Nat.mul_assoc] using height_radix_sum_le b (Nat.zero_lt_of_lt hnoCarry) z hcol
    exact hnoKernel.not_ge ((hC X hker hx).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hH d)))
  have hsmall (l : Fin e) (k : Fin d) : |b.equivFun (z l) k| < (M : ℤ) := by
    have hk : (b.equivFun (z l) k).natAbs ≤ coordHeight b (z l) :=
      Finset.single_le_sum (f := fun a ↦ (b.repr (z l) a).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (hk.trans (hcol l)).trans_lt hnoCarry
  have hz : (fun l ↦ b.equivFun (z l)) = 0 :=
    PrimeColorDigits.eq_zero_of_digitSum_eq_zero_coordwise hsmall (by
      simpa only [map_sum, map_smul, map_zero] using congrArg b.equivFun (hsum.trans hzero))
  intro l
  apply sub_eq_zero.mp
  change z l = 0
  apply b.equivFun.injective
  simpa only [map_zero, Pi.zero_apply] using congrFun hz l

/-- In a domain a single positive `C` from `prime_kernel_bound` works for every
prime and every tape, with the two inequalities supplied by the `Sizes` API. -/
theorem exists_tape_crosses_of_sizes [IsDomain O] (b : Module.Basis (Fin d) ℤ O) (S : Finset O) :
    ∃ C : ℕ, 0 < C ∧ ∀ {p q M T W e R Q : ℕ}, p.Prime →
      Sizes p q M T W e d (tapeCrossK b S) C R Q →
      ∀ (π : O →+* ZMod p) {r : ZMod p → O}, (∀ a, π (r a) = a) →
      ∀ (t : Tape b r e M T) (U : Finset O), U ⊆ S → ∀ v w : O → ZMod p,
        (∀ i ∈ U, t.bucket (v i) = t.bucket (w i)) →
        (∀ i ∈ U, ∀ j ∈ U, π j * (v i - w i) = π i * (v j - w j)) →
        ∀ i ∈ U, ∀ j ∈ U, ∀ l, j * (t.digit (v i) l - t.digit (w i) l) =
          i * (t.digit (v j) l - t.digit (w j) l) := by
  obtain ⟨C, hpos, hC⟩ := prime_kernel_bound b
  refine ⟨C, hpos, ?_⟩
  intro p q M T W e R Q hp sz π r hr t U hUS v w hb hc
  exact tape_crosses π hr t S U hUS v w hb hc (hC p hp π) sz.noCarry sz.noKernel

end PrimeColor
