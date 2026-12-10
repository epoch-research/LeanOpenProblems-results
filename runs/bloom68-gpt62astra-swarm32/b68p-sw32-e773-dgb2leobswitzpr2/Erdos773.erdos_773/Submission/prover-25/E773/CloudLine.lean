import Submission.E773.Defs

/-! # Resolving a thick multiple of a line on the unit additive circle

Lifting to `ℝ` separates the error into an integer (whose residue modulo `Q`
specifies the torsion branch) and a small real remainder. Discretizing only
that remainder gives a cover by polynomially many thin lines. We count the
time projections in this cover, not the numbers of points on the lines.
-/

namespace E773

noncomputable section

/-- For a fixed lift `b` of the intercept, `u` selects a `Q`-torsion branch
and `j` specifies the residual bin of width `1/d` before division by `Q`. -/
private def cloudIntercept {Q : ℕ} [NeZero Q] (b d : ℝ) (u : ZMod Q) (j : ℤ) : T :=
  (((b + j / d) / Q : ℝ) : T) + ZMod.toAddCircle u

private lemma cloudPointCover {Q M : ℕ} [NeZero Q] {d : ℝ} (hd : 0 < d)
    (a b : ℝ) (n : ℤ) (y : T)
    (h : ‖(Q : ℤ) • y - n • (a : T) - (b : T)‖ * d ≤ M) :
    ∃ (u : ZMod Q) (j : ℤ), j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ∧
      ‖y - (n • ((a / Q : ℝ) : T) + cloudIntercept b d u j)‖ ≤ 1 / d := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  let t : ℝ := Q * x - n * a - b
  let m : ℤ := round t
  let s : ℝ := (t - m) * d
  have hs : |s| ≤ (M : ℝ) := by
    change ‖((((Q : ℤ) • x - n • a - b) : ℝ) : T)‖ * d ≤ M at h
    simpa only [s, m, t, abs_mul, abs_of_pos hd, zsmul_eq_mul, Int.cast_natCast,
      UnitAddCircle.norm_eq] using h
  refine ⟨(m : ZMod Q), ⌊s⌋, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · apply Int.le_floor.mpr
    simpa only [Int.cast_neg, Int.cast_natCast] using (abs_le.mp hs).1
  · apply Int.floor_le_iff.mpr
    simp only [Int.cast_natCast]
    linarith [(abs_le.mp hs).2]
  · have hq : 0 < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
    have hq1 : (1 : ℝ) ≤ Q := by exact_mod_cast (NeZero.one_le : 1 ≤ Q)
    have hfrac : |s - (⌊s⌋ : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one s]
    rw [cloudIntercept, ZMod.toAddCircle_intCast]
    change ‖((x - (n • (a / Q) + ((b + ↑⌊s⌋ / d) / Q + (m : ℝ) / Q)) : ℝ) : T)‖ ≤ 1 / d
    have hdiff : x - (n • (a / Q) + ((b + ↑⌊s⌋ / d) / Q + (m : ℝ) / Q)) =
        (s - ↑⌊s⌋) / (d * Q) := by
      rw [zsmul_eq_mul]
      dsimp only [s, t]
      field_simp [hd.ne', hq.ne']
      ring
    rw [hdiff]
    calc
      _ ≤ ‖(s - ↑⌊s⌋) / (d * Q)‖ := QuotientAddGroup.norm_mk_le_norm
      _ ≤ 1 / (d * Q) := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hd hq)]
        exact div_le_div_of_nonneg_right hfrac (mul_pos hd hq).le
      _ ≤ 1 / d := one_div_le_one_div_of_le hd (le_mul_of_one_le_right hd.le hq1)

/-- In a finite cover of the cloud at least one piece carries the required
fraction of the distinct times, even if the pieces' projections overlap. -/
private lemma exists_large_time_piece {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {S : Finset Plane} (piece : ι → Finset Plane)
    (hc : ∀ z ∈ S, ∃ i ∈ I, z ∈ piece i) :
    ∃ i ∈ I, timeCard S ≤ I.card * timeCard (piece i) := by
  classical
  obtain ⟨i, hi, hm⟩ := I.exists_max_image (fun j => timeCard (piece j)) hI
  refine ⟨i, hi, ?_⟩
  have hp : S.image Prod.fst ⊆ I.biUnion (fun j => (piece j).image Prod.fst) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, hzj⟩ := hc z hz
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image_of_mem _ hzj⟩
  exact (Finset.card_le_card hp).trans (Finset.card_biUnion_le_card_mul I _ _ hm)

/-- A thick line condition on the `Q`-multiple of the frequency yields a thin
ordinary line on a subcloud retaining at least a polynomial fraction of the times. -/
theorem cloudLine {S : Finset Plane} {N P K Q : ℕ}
    (hN : 0 < N) (hK : 2 ≤ K) (hQ : 1 ≤ Q) (hQK : Q ≤ K) (hNP : N ≤ P)
    (hS : N ≤ K * timeCard S) {α β : T}
    (hline : ∀ z ∈ S, ‖(Q : ℤ) • z.2 - z.1 • α - β‖ ≤ (K : ℝ) / P) :
    ∃ (slope intercept : T) (S' : Finset Plane), S' ⊆ S ∧
      N ≤ K ^ 12 * timeCard S' ∧
      ∀ z ∈ S', ‖z.2 - (z.1 • slope + intercept)‖ ≤ 1 / (100 * (K : ℝ) * N) := by
  classical
  let : NeZero Q := ⟨by omega⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective α
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective β
  let d : ℝ := 100 * (K : ℝ) * N
  let M : ℕ := 100 * K ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  let I := (Finset.univ : Finset (ZMod Q)) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let slope : T := ((a / Q : ℝ) : T)
  let B (i : ZMod Q × ℤ) := cloudIntercept b d i.1 i.2
  let piece (i : ZMod Q × ℤ) := S.filter fun z => ‖z.2 - (z.1 • slope + B i)‖ ≤ 1 / d
  have hI : I.Nonempty := ⟨(0, 0), by simp [I]⟩
  have hc : ∀ z ∈ S, ∃ i ∈ I, z ∈ piece i := by
    intro z hz
    have hP : 0 < (P : ℝ) := by exact_mod_cast lt_of_lt_of_le hN hNP
    have hNP' : (N : ℝ) ≤ P := by exact_mod_cast hNP
    have h : ‖(Q : ℤ) • z.2 - z.1 • (a : T) - (b : T)‖ * d ≤ M := calc
      _ ≤ ((K : ℝ) / P) * (100 * K * P) := by
        dsimp [d]
        gcongr
        exact hline z hz
      _ = (M : ℝ) := by dsimp [M]; push_cast; field_simp
    obtain ⟨u, j, hj, herr⟩ := cloudPointCover hd a b z.1 z.2 h
    exact ⟨(u, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, hj⟩,
      Finset.mem_filter.mpr ⟨hz, herr⟩⟩
  obtain ⟨i, _, hi⟩ := exists_large_time_piece hI piece hc
  have hcard : I.card = Q * (2 * M + 1) := by
    simp only [I, Finset.card_product, Finset.card_univ, ZMod.card, Int.card_Icc]
    congr 1
    omega
  have hbins : 2 * M + 1 ≤ 201 * K ^ 2 := by
    have : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ (by omega)
    dsimp [M]
    omega
  have h201 : 201 ≤ K ^ 8 := (by decide : 201 ≤ 2 ^ 8).trans (Nat.pow_le_pow_left hK 8)
  have hcoeff : K * I.card ≤ K ^ 12 := calc
    K * I.card = K * (Q * (2 * M + 1)) := by rw [hcard]
    _ ≤ K * (K * (201 * K ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hQK hbins)
    _ = 201 * K ^ 4 := by ring
    _ ≤ K ^ 8 * K ^ 4 := Nat.mul_le_mul_right _ h201
    _ = K ^ 12 := by ring
  refine ⟨slope, B i, piece i, Finset.filter_subset .., ?_, ?_⟩
  · calc
      N ≤ K * timeCard S := hS
      _ ≤ K * (I.card * timeCard (piece i)) := Nat.mul_le_mul_left K hi
      _ = K * I.card * timeCard (piece i) := (Nat.mul_assoc ..).symm
      _ ≤ K ^ 12 * timeCard (piece i) := Nat.mul_le_mul_right _ hcoeff
  · intro z hz
    exact (Finset.mem_filter.mp hz).2

end
end E773
