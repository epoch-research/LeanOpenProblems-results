import Submission.PumpDet
/-! Arbitrarily small normalized determinants by iterating odd-cycle pumps. -/
namespace Pivot
open Equiv Finset Matrix Filter
open scoped Topology

abbrev PumpPredicate := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Matrix ι ι ℚ → ι → Prop

private structure Stage (P : PumpPredicate) (s : ℚ) (δ : ℝ) where
  ι : Type
  [fi : Fintype ι]
  [de : DecidableEq ι]
  A : Matrix ι ι ℚ
  g : ι
  prop : P ι A g
  col : ∀ j, ∑ i, A i j = s
  dpos : 0 < A.det
  small : (A.det : ℝ) < 1 + δ

private theorem pump_sizes (c δ : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) (hd : 0 < δ) :
    ∃ m : ℕ, 2 ≤ m ∧ Odd m ∧ ∃ η : ℝ, 0 < η ∧ (1 + η) ^ m * (1 + c ^ m) < 1 + δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd hc1
  let m := 2*n+3
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hom : Odd m := ⟨n+1, by dsimp [m]; omega⟩
  have hcm : c^m < δ := (pow_le_pow_of_le_one hc0 hc1.le (show n ≤ m by dsimp [m]; omega)).trans_lt hn
  have H : ∀ᶠ η : ℝ in 𝓝 0, (1+η)^m*(1+c^m)<1+δ := by
    apply (show ContinuousAt (fun η : ℝ => (1+η)^m*(1+c^m)) 0 by fun_prop).eventually_lt
      (show ContinuousAt (fun _ : ℝ => 1+δ) 0 by fun_prop)
    simpa using hcm
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp H
  have hmemb : (ε/2) ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε / 2)]
    linarith
  exact ⟨m,hm,hom,ε/2,by positivity,he hmemb⟩

private theorem stages (P : PumpPredicate) (base : P (Fin 1) 1 0)
    (step : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) [NeZero m], 2 ≤ m → Odd m →
      ∀ (A : Matrix ι ι ℚ) (g : ι), P ι A g → P (Fin m × ι) (pump m A g) (0,g))
    (k : ℕ) : ∀ δ : ℝ, 0 < δ → Nonempty (Stage P (1+(k:ℚ)/2) δ) := by
  induction k with
  | zero =>
    intro δ hδ
    exact ⟨{ι := Fin 1, A := 1, g := 0, prop := base, col := by simp, dpos := by simp,
            small := by simpa using hδ}⟩
  | succ k ih =>
    intro δ hδ
    let s : ℚ := 1+(k:ℚ)/2
    let c : ℚ := 1/(2*s)
    have hspos : 0 < s := by dsimp [s]; positivity
    have hcpos : 0 < c := by dsimp [c]; positivity
    have hclt : c < 1 := by dsimp [c]; rw [div_lt_one (by positivity)]; dsimp [s]; linarith [Nat.cast_nonneg (α:=ℚ) k]
    obtain ⟨m,hm,ho,η,hη,hbound⟩ := pump_sizes (c : ℝ) δ (by exact_mod_cast hcpos.le) (by exact_mod_cast hclt) hδ
    letI : NeZero m := ⟨by omega⟩
    obtain ⟨T⟩ := ih η hη
    letI := T.fi
    letI := T.de
    have hD := det_pump hspos.ne' m hm ho T.A T.g T.col
    have hdpos : 0 < T.A.det := T.dpos
    have hfpos : 0 < (1+c^m) := by positivity
    refine ⟨{ι := Fin m × T.ι, A := pump m T.A T.g, g := (0,T.g),
             prop := step T.ι m hm ho T.A T.g T.prop, col := ?_, dpos := ?_, small := ?_}⟩
    · intro j
      rw [pump_colSum m _ _ T.col j]; push_cast; ring
    · rw [hD]; exact mul_pos (pow_pos hdpos _) hfpos
    · rw [hD, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_one, Rat.cast_pow]
      have hdreal : (0:ℝ) < T.A.det := by exact_mod_cast hdpos
      have hpow := pow_le_pow_left₀ hdreal.le T.small.le m
      have hcR : (0:ℝ) < (1+(c:ℝ)^m) := by exact_mod_cast hfpos
      exact (mul_le_mul_of_nonneg_right hpow hcR.le).trans_lt hbound

theorem exists_matrix_of_pump (P : PumpPredicate) (base : P (Fin 1) 1 0)
    (step : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) [NeZero m], 2 ≤ m → Odd m →
      ∀ (A : Matrix ι ι ℚ) (g : ι), P ι A g → P (Fin m × ι) (pump m A g) (0,g))
    (cube : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) (g : ι),
      P ι A g → ∀ z : ι → ℤ, (∀ i, |(A.mulVec (fun j => (z j : ℚ))) i| < 1) → z=0)
    (e : ℝ) (he : 0 < e) :
    ∃ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (s : ℚ),
      (0<s ∧ 0<A.det ∧ (A.det:ℝ)/(s:ℝ)<e) ∧ (∀ j, ∑ i, A i j = s) ∧
      (∀ z : Fin (n+1) → ℤ, (∀ i, |(A.mulVec (fun j => (z j : ℚ))) i|<1) → z=0) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/e)
  obtain ⟨T⟩ := stages P base step k 1 zero_lt_one
  letI := T.fi
  letI := T.de
  have hcard : 0 < Fintype.card T.ι := Fintype.card_pos_iff.mpr ⟨T.g⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  let f : Fin (n+1) ≃ T.ι := (Fintype.equivFinOfCardEq hn).symm
  let A := T.A.submatrix f f
  refine ⟨n, A, 1+(k:ℚ)/2, ⟨by positivity, ?_, ?_⟩, ?_, ?_⟩
  · exact (Matrix.det_submatrix_equiv_self f T.A).symm ▸ T.dpos
  · rw [show A.det = T.A.det from Matrix.det_submatrix_equiv_self f T.A]
    simp only [Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
    apply (div_lt_iff₀ (by positivity)).mpr
    have h4 := (div_lt_iff₀ he).mp hk
    linarith [T.small]
  · intro j
    exact (f.sum_comp (fun i => T.A i (f j))).trans (T.col (f j))
  · intro z hz
    have hz' : (fun j : T.ι => z (f.symm j)) = 0 := by
      apply cube T.ι T.A T.g T.prop
      intro i
      have hi := hz (f.symm i)
      rw [show A = T.A.submatrix f f from rfl, Matrix.submatrix_mulVec_equiv] at hi
      simpa [Function.comp_def] using hi
    funext j
    simpa using congrFun hz' (f j)

end Pivot
