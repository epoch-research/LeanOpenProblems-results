import Submission.Realization.Algebra

/-!
The cofactor estimates and progression choice use continuity and limits only.
The binary block has length `k+1`; its scale is `2^(k+1)` and the pencil
parameter is the next multiple of `D` after `2^k+H`.
-/

open Matrix Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false

namespace Erdos1Counterexample

variable {m : ℕ}

/-- Rounded positive multiples of the fixed cyclicity determinant. -/
def realizationParameter (D H k : ℕ) : ℕ := D * ((2 ^ k + H) / D + 1)

theorem realizationParameter_dvd (D H k : ℕ) : D ∣ realizationParameter D H k := by
  exact dvd_mul_right _ _

theorem realizationParameter_lower {D : ℕ} (hD : 0 < D) (H k : ℕ) :
    2 ^ k + H < realizationParameter D H k := Nat.lt_mul_div_succ _ hD

theorem realizationParameter_upper (D H k : ℕ) :
    realizationParameter D H k ≤ 2 ^ k + H + D := by
  dsimp [realizationParameter]
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

theorem realizationParameter_pos {D : ℕ} (hD : 0 < D) (H k : ℕ) :
    0 < realizationParameter D H k := by
  exact lt_of_le_of_lt (Nat.zero_le _) (realizationParameter_lower hD H k)

theorem realizationParameter_tendsto {D : ℕ} (hD : 0 < D) (H : ℕ) :
    Tendsto (realizationParameter D H) atTop atTop := by
  apply tendsto_atTop_mono (fun k => le_of_lt (lt_of_le_of_lt
    (Nat.le_add_right (2 ^ k) H) (realizationParameter_lower hD H k)))
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)

/-- The rounding error is bounded independently of the binary block length. -/
theorem realizationParameter_ratio {D : ℕ} (hD : 0 < D) (H : ℕ) :
    Tendsto (fun k => (realizationParameter D H k : ℝ) / (2 : ℝ) ^ k)
      atTop (nhds 1) := by
  have hp : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hupper : Tendsto (fun k : ℕ => 1 + ((H : ℝ) + D) / (2 : ℝ) ^ k)
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (hp.const_div_atTop ((H : ℝ) + D))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro k
    rw [le_div_iff₀ (pow_pos (by norm_num) _), one_mul]
    have := realizationParameter_lower hD H k
    have hnat : 2 ^ k ≤ realizationParameter D H k := by omega
    have hr : ((2 ^ k : ℕ) : ℝ) ≤ (realizationParameter D H k : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hr
  · intro k
    rw [div_le_iff₀ (pow_pos (by norm_num) _)]
    have h := realizationParameter_upper D H k
    have hreal : (realizationParameter D H k : ℝ) ≤ (2 : ℝ) ^ k + H + D := by
      exact_mod_cast h
    have hnz : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    nlinarith

/-- In terms of the full binary scale, the rounded parameter tends to one half. -/
theorem realizationParameter_half_ratio {D : ℕ} (hD : 0 < D) (H : ℕ) :
    Tendsto (fun k => (realizationParameter D H k : ℝ) / (2 : ℝ) ^ (k + 1))
      atTop (nhds (1 / 2 : ℝ)) := by
  simpa only [pow_succ, div_mul_eq_div_div] using
    (realizationParameter_ratio hD H).div_const 2

/-- Casting the integer pencil commutes with its defining operations. -/
theorem real_pencil (B : Matrix (Fin m) (Fin m) ℤ) (t : ℤ) :
    (Int.castRingHom ℝ).mapMatrix (1 + t • B) =
      1 + (t : ℝ) • B.map (Int.castRingHom ℝ) := by
  ext i j
  change (((1 : Matrix (Fin m) (Fin m) ℤ) i j + t * B i j : ℤ) : ℝ) =
    (1 : Matrix (Fin m) (Fin m) ℝ) i j + (t : ℝ) * (B i j : ℝ)
  simp [Matrix.one_apply]

/-- The rescaled pencil equals `B+sI` exactly, for `s=1/t`. -/
theorem real_pencil_scale (B : Matrix (Fin m) (Fin m) ℝ) {t : ℝ} (ht : t ≠ 0) :
    1 + t • B = t • (B + t⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, add_comm]

/-- The continuous normalized cofactor expression. -/
def doubledCofactorExpression (B : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    Fin m ⊕ Unit → ℝ :=
  Sum.elim (fun i => 2 * ((B + s • (1 : Matrix (Fin m) (Fin m) ℝ)).adjugate *ᵥ
    (B *ᵥ (fun _ => 1))) i) (fun _ => (B + s • (1 : Matrix (Fin m) (Fin m) ℝ)).det)

/-- The normalized doubled cofactors are the continuous expressions at `s=1/t`. -/
theorem doubledNormal_normalized (hm : 0 < m)
    (B : Matrix (Fin m) (Fin m) ℤ) {t : ℤ} (ht : t ≠ 0) :
    (fun j => (doubledNormal B t j : ℝ) / (t : ℝ) ^ m) =
      doubledCofactorExpression (B.map (Int.castRingHom ℝ)) (t : ℝ)⁻¹ := by
  let f := Int.castRingHom ℝ
  let C := 1 + t • B
  let E := B.map f + (t : ℝ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hC : f.mapMatrix C = (t : ℝ) • E := by
    rw [real_pencil, real_pencil_scale _ htR]
  have hdet : (C.det : ℝ) = (t : ℝ) ^ m * E.det := by
    change f C.det = _
    rw [RingHom.map_det, hC, Matrix.det_smul, Fintype.card_fin]
  have hAdj : C.adjugate.map f = (t : ℝ) ^ (m - 1) • E.adjugate := by
    change f.mapMatrix C.adjugate = _
    rw [RingHom.map_adjugate, hC, adjugate_smul, Fintype.card_fin]
  have hB : (fun i => f ((B *ᵥ (fun _ => 1)) i)) = B.map f *ᵥ (fun _ => 1) := by
    funext i
    rw [RingHom.map_mulVec]
    simp [Function.comp_def, f]
  have hfirst (i : Fin m) :
      (doubledNormal B t (Sum.inl i) : ℝ) =
        (t : ℝ) ^ m * (2 * (E.adjugate *ᵥ (B.map f *ᵥ (fun _ => 1))) i) := by
    change f ((2 * t) * (C.adjugate *ᵥ (B *ᵥ (fun _ => 1))) i) = _
    rw [map_mul, map_mul, map_ofNat, RingHom.map_mulVec]
    change 2 * (t : ℝ) * (C.adjugate.map f *ᵥ
      (fun i => f ((B *ᵥ (fun _ => 1)) i))) i = _
    rw [hB, hAdj, smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hp : (t : ℝ) * (t : ℝ) ^ (m - 1) = (t : ℝ) ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    rw [← hp]
    ring
  funext j
  cases j with
  | inl i =>
    rw [hfirst, mul_div_cancel_left₀ _ (pow_ne_zero _ htR)]
    rfl
  | inr j =>
    change (C.det : ℝ) / (t : ℝ) ^ m = _
    rw [hdet, mul_div_cancel_left₀ _ (pow_ne_zero _ htR)]
    rfl

/-- The normalized integer cofactors converge along any positive sequence tending to infinity. -/
theorem doubledNormal_limit (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℤ)
    (t : ℕ → ℕ) (ht : ∀ k, 0 < t k) (hinf : Tendsto t atTop atTop)
    (j : Fin m ⊕ Unit) :
    Tendsto (fun k => (doubledNormal B (t k) j : ℝ) / (t k : ℝ) ^ m)
      atTop (nhds (Sum.elim (fun _ => 2 * (B.det : ℝ)) (fun _ => (B.det : ℝ)) j)) := by
  let Br := B.map (Int.castRingHom ℝ)
  have hdet : Br.det = (B.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) B).symm
  have hs : Tendsto (fun k => (t k : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hinf)
  have hc : Tendsto (fun s => doubledCofactorExpression Br s j) (nhds 0)
      (nhds (Sum.elim (fun _ => 2 * (B.det : ℝ)) (fun _ => (B.det : ℝ)) j)) := by
    cases j with
    | inl i =>
      simpa [doubledCofactorExpression, hdet] using
        ((normalized_cofactor_limit Br).fst_nhds.apply_nhds i).const_mul 2
    | inr j =>
      simpa [doubledCofactorExpression, hdet] using (normalized_cofactor_limit Br).snd_nhds
  apply (hc.comp hs).congr'
  filter_upwards [] with k
  have htk : (t k : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (ht k))
  simpa only [Int.cast_natCast, Function.comp_apply, Br] using
    (congrFun (doubledNormal_normalized hm B htk) j).symm

/-- Positivity and the coarse factor-three upper bound are eventual consequences of continuity. -/
theorem eventually_doubledNormal_bounds (hm : 0 < m)
    (B : Matrix (Fin m) (Fin m) ℤ) (hdet : 0 < B.det)
    (t : ℕ → ℕ) (ht : ∀ k, 0 < t k) (hinf : Tendsto t atTop atTop) :
    ∀ᶠ k in atTop, ∀ j, 0 < doubledNormal B (t k) j ∧
      doubledNormal B (t k) j ≤ 3 * B.det * (t k : ℤ) ^ m := by
  apply eventually_all.mpr
  intro j
  have hd : (0 : ℝ) < B.det := by exact_mod_cast hdet
  have hlead : 0 < Sum.elim (fun _ : Fin m => 2 * (B.det : ℝ))
        (fun _ : Unit => (B.det : ℝ)) j ∧
      Sum.elim (fun _ : Fin m => 2 * (B.det : ℝ))
        (fun _ : Unit => (B.det : ℝ)) j < 3 * (B.det : ℝ) := by
    cases j <;> dsimp <;> constructor <;> nlinarith
  have hl := doubledNormal_limit hm B t ht hinf j
  filter_upwards [hl.eventually_const_lt hlead.1, hl.eventually_lt_const hlead.2]
    with k hpos hbound
  have htR : (0 : ℝ) < (t k : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (ht k)) _
  have hp : (0 : ℝ) < doubledNormal B (t k) j := by
    have := (lt_div_iff₀ htR).mp hpos
    simpa using this
  have hb : (doubledNormal B (t k) j : ℝ) ≤ 3 * (B.det : ℝ) * (t k : ℝ) ^ m :=
    le_of_lt ((div_lt_iff₀ htR).mp hbound)
  constructor
  · exact_mod_cast hp
  · exact_mod_cast hb

/-- A natural upper bound for all the binary multiples in a block of length `k+1`. -/
def realizationBound (d m D H k : ℕ) : ℕ :=
  3 * d * realizationParameter D H k ^ m * 2 ^ k

theorem realizationBound_ratio (d m D H k : ℕ) :
    (realizationBound d m D H k : ℝ) / (2 : ℝ) ^ ((m + 1) * (k + 1)) =
      (3 * (d : ℝ) / (2 : ℝ) ^ (m + 1)) *
        ((realizationParameter D H k : ℝ) / (2 : ℝ) ^ k) ^ m := by
  simp only [realizationBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (2 : ℝ) ^ ((m + 1) * (k + 1)) =
      (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ k) ^ (m + 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hp, pow_succ ((2 : ℝ) ^ k), div_pow]
  field_simp

/-- The coarse upper bound has a limit strictly smaller than the desired factor two. -/
theorem realizationBound_limit (d m : ℕ) {D : ℕ} (hD : 0 < D) (H : ℕ) :
    Tendsto (fun k => (realizationBound d m D H k : ℝ) /
      (2 : ℝ) ^ ((m + 1) * (k + 1))) atTop
      (nhds (3 * (d : ℝ) / (2 : ℝ) ^ (m + 1))) := by
  simp_rw [realizationBound_ratio]
  simpa using tendsto_const_nhds.mul ((realizationParameter_ratio hD H).pow m)

end Erdos1Counterexample
