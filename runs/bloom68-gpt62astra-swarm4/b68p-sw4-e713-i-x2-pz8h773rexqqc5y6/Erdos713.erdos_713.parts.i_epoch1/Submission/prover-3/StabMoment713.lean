import Submission.StabDefs713

/-! # Concentration of the degree and the reciprocal cap moment

The sum of `a/R` over oriented edges is at most the number of oriented edges,
by reversal.  The tangent deficit for `t ↦ 1 / √t` then controls the squared
cap error.  The reciprocal moment bounds the sum of the squared row sums of
these weights; centering those row sums at `D` gives the remaining estimates.
-/
open Finset SimpleGraph
open scoped Classical

namespace Erdos713.Stab

variable {V : Type*} [Fintype V]

private noncomputable def mTot (G : SimpleGraph V) (f : V → V → ℝ) : ℝ :=
  ∑ v, ∑ x ∈ N G v, f v x

private lemma mConst (G : SimpleGraph V) (c : ℝ) :
    mTot G (fun _ _ => c) = flags G * c := by
  classical
  simp [mTot, flags, d, Finset.sum_mul]

private lemma mAdd (G : SimpleGraph V) (f g : V → V → ℝ) :
    mTot G (fun v x => f v x + g v x) = mTot G f + mTot G g := by
  simp [mTot, Finset.sum_add_distrib]

private lemma mSub (G : SimpleGraph V) (f g : V → V → ℝ) :
    mTot G (fun v x => f v x - g v x) = mTot G f - mTot G g := by
  simp [mTot, Finset.sum_sub_distrib]

private lemma mScale (G : SimpleGraph V) (c : ℝ) (f : V → V → ℝ) :
    mTot G (fun v x => c * f v x) = c * mTot G f := by
  simp [mTot, Finset.mul_sum]

private lemma mLe (G : SimpleGraph V) {f g : V → V → ℝ}
    (h : ∀ v x, x ∈ N G v → f v x ≤ g v x) : mTot G f ≤ mTot G g :=
  sum_le_sum fun v _ => sum_le_sum (h v)

private lemma mSwap (G : SimpleGraph V) (f : V → V → ℝ) :
    mTot G (fun v x => f x v) = mTot G f := by
  classical
  simp only [mTot, N, SimpleGraph.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun v _ => sum_congr rfl (fun x _ => ?_))
  rw [G.adj_comm x v]

private noncomputable def mRatio (G : SimpleGraph V) (L : V → Finset V) (R : ℝ)
    (v x : V) : ℝ := a G L v x / R
private noncomputable def mWeight (G : SimpleGraph V) (L : V → Finset V) (R : ℝ)
    (v x : V) : ℝ := 1 / Real.sqrt (mRatio G L R v x)
private noncomputable def mRow (G : SimpleGraph V) (L : V → Finset V) (R : ℝ)
    (v : V) : ℝ := ∑ x ∈ N G v, mWeight G L R v x

private lemma mRatioTotal (G : SimpleGraph V) (L : V → Finset V) {R : ℝ} (hR : 0 < R)
    (hcap : ∀ v x, G.Adj v x → a G L v x + a G L x v ≤ 2*R) :
    mTot G (mRatio G L R) ≤ flags G := by
  have h := mLe G (f := fun v x => mRatio G L R v x + mRatio G L R x v)
      (g := fun _ _ => 2) (fun v x hx => by
        unfold mRatio
        rw [← add_div, div_le_iff₀ hR]
        exact hcap v x ((G.mem_neighborFinset v x).1 hx))
  rw [mAdd, mSwap G (mRatio G L R), mConst] at h
  linarith only [h]

/-- Quantitative tangent inequality, in denominator-free form after setting `u = √t`. -/
private lemma mTangent {t : ℝ} (ht : 0 < t) (ht' : t ≤ 2) :
    (t-1)^2 ≤ 18*(1/Real.sqrt t - 1) + 9*(t-1) := by
  let u := Real.sqrt t
  have hu : 0 < u := Real.sqrt_pos.2 ht
  have hu2 : u^2 = t := Real.sq_sqrt ht.le
  have hb : u ≤ 2 := by nlinarith only [hu2, ht', sq_nonneg (u-2)]
  have hquad : (u+1)^2 ≤ 9 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hb) (show 0 ≤ u+4 by linarith only [hu])]
  have hrel : (t-1)^2 = (u-1)^2*(u+1)^2 := by rw [← hu2]; ring
  have hiden : 18*(1/u-1) + 9*(t-1) = 9*(u-1)^2 + (18/u)*(u-1)^2 := by
    rw [← hu2]
    field_simp [hu.ne']
    ring
  change (t-1)^2 ≤ 18*(1/u-1)+9*(t-1)
  rw [hrel, hiden]
  nlinarith only [mul_le_mul_of_nonneg_left hquad (sq_nonneg (u-1)),
    mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 18) hu.le) (sq_nonneg (u-1))]

private lemma mPoint (G : SimpleGraph V) (L : V → Finset V) {R : ℝ} (hR : 0 < R)
    (hself : ∀ v, v ∈ L v)
    (hcap : ∀ v x, G.Adj v x → a G L v x + a G L x v ≤ 2*R)
    (v x : V) (hx : x ∈ N G v) :
    (mRatio G L R v x - 1)^2 ≤ 18*(mWeight G L R v x - 1) + 9*(mRatio G L R v x - 1) := by
  have hadj := (G.mem_neighborFinset v x).1 hx
  have ha : 0 < a G L v x := Nat.cast_pos.mpr (card_pos.mpr
    ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset x v).2 hadj.symm, hself v⟩⟩)
  apply mTangent (div_pos ha hR)
  apply (div_le_iff₀ hR).2
  linarith only [hcap v x hadj, (Nat.cast_nonneg _ : 0 ≤ a G L x v)]

private lemma mFlagBounds (G : SimpleGraph V) (L : V → Finset V) {R : ℝ} (hR : 0 < R)
    (hself : ∀ v, v ∈ L v)
    (hcap : ∀ v x, G.Adj v x → a G L v x + a G L x v ≤ 2*R) :
    mTot G (fun v x => (mRatio G L R v x - 1)^2) ≤
        18*(mTot G (mWeight G L R) - flags G) ∧
    mTot G (fun v x => |mWeight G L R v x - 1|) ≤
        mTot G (mWeight G L R) - flags G + capDev G L R := by
  have hp := mPoint G L hR hself hcap
  constructor
  · have h := mLe G hp
    simp only [mAdd, mScale, mSub, mConst, mul_one] at h
    linarith only [h, mRatioTotal G L hR hcap]
  · have h := mLe G (f := fun v x => |mWeight G L R v x - 1|)
        (g := fun v x => (mWeight G L R v x - 1) + |mRatio G L R v x - 1|)
        (fun v x hx => by
          apply abs_le.2
          have hh := hp v x hx
          constructor
          · linarith only [hh, sq_nonneg (mRatio G L R v x-1), le_abs_self (mRatio G L R v x-1)]
          · linarith only [abs_nonneg (mRatio G L R v x-1)])
    rw [mAdd, mSub, mConst, mul_one] at h
    exact h

/-- Per-row Cauchy--Schwarz recovers precisely the given reciprocal cap moment. -/
private lemma mEnergy (G : SimpleGraph V) (L : V → Finset V) {R : ℝ} (hR : 0 < R) :
    (∑ v, (mRow G L R v)^2) ≤ R * Q G L := by
  have hw (v x : V) : (mWeight G L R v x)^2 = R * (1 / a G L v x) := by
    unfold mWeight mRatio
    rw [div_pow, one_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hR.le), div_div_eq_mul_div]
    ring
  unfold Q
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  calc
    _ ≤ d G v * ∑ x ∈ N G v, (mWeight G L R v x)^2 := sq_sum_le_card_mul_sum_sq
    _ = d G v * (R * ∑ x ∈ N G v, 1 / a G L v x) := by simp only [hw, mul_sum]
    _ = _ := by ring

private lemma mDegTriangle (G : SimpleGraph V) (L : V → Finset V) (R D : ℝ) :
    (∑ v, |d G v - D|) ≤ mTot G (fun v x => |mWeight G L R v x - 1|) +
      ∑ v, |mRow G L R v - D| := by
  unfold mTot
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v _
  have heq : (∑ x ∈ N G v, (mWeight G L R v x - 1)) = mRow G L R v - d G v := by
    simp [mRow, d, sum_sub_distrib]
  have h := abs_sum_le_sum_abs (fun x => mWeight G L R v x - 1) (N G v)
  rw [heq, abs_sub_comm (mRow G L R v) (d G v)] at h
  exact (abs_sub_le (d G v) (mRow G L R v) D).trans (add_le_add h le_rfl)

private lemma mYoung (k x : ℝ) : 2*k*|x| ≤ x^2+k^2 := by
  nlinarith only [sq_nonneg (|x|-k), sq_abs x]

private lemma mYoungFlags (G : SimpleGraph V) (L : V → Finset V) (R k : ℝ) :
    2*k*capDev G L R ≤ mTot G (fun v x => (mRatio G L R v x - 1)^2) + flags G*k^2 := by
  have h := mLe G (f := fun v x => 2*k*|mRatio G L R v x - 1|)
      (g := fun v x => (mRatio G L R v x - 1)^2 + k^2)
      (fun v x _ => mYoung k (mRatio G L R v x - 1))
  rw [mScale, mAdd, mConst] at h
  exact h

private lemma mYoungRows (f : V → ℝ) (k : ℝ) :
    2*k*(∑ v, |f v|) ≤ (∑ v, (f v)^2) + nr V*k^2 := by
  calc
    _ = ∑ v, 2*k*|f v| := mul_sum ..
    _ ≤ ∑ v, ((f v)^2+k^2) := sum_le_sum fun v _ => mYoung k (f v)
    _ = _ := by simp [sum_add_distrib, nr]

private lemma mCenter (f : V → ℝ) (D : ℝ) :
    (∑ v, (f v-D)^2) = (∑ v, (f v)^2) - 2*D*(∑ v, f v) + (nr V * D)*D := by
  calc
    _ = ∑ v, ((f v)^2 - 2*D*f v + D^2) := by
      apply sum_congr rfl; intro v _; ring
    _ = _ := by simp [sum_add_distrib, sum_sub_distrib, ← mul_sum, nr, sq, mul_assoc]

/-- Near saturation of the flag and reciprocal-cap bounds forces both degree and cap
concentration, and also a matching lower bound on the reciprocal moment. -/
theorem moments {ε : ℝ} (hε : 0 < ε) : ∃ ζ : ℝ, 0 < ζ ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (L : V → Finset V) {R D : ℝ},
    0 < nr V → 1 ≤ R → 0 < D → D^2 = R * nr V → (∀ v, v∈L v) →
    (∀ v x, G.Adj v x → a G L v x + a G L x v ≤ 2*R) →
    (1-ζ)*nr V*D ≤ flags G → Q G L ≤ (1+ζ)*(nr V)^2 →
    (∑ v, |d G v - D|) ≤ ε*nr V*D ∧ capDev G L R ≤ ε*nr V*D ∧ (1-ε)*(nr V)^2 ≤ Q G L := by
  let η : ℝ := min (ε/32) 1
  have hη : 0 < η := lt_min (div_pos hε (by norm_num)) zero_lt_one
  have hη1 : η ≤ 1 := min_le_right ..
  have hη2 : η^2 ≤ η := by nlinarith only [mul_nonneg hη.le (sub_nonneg.2 hη1)]
  have hηε : 32*η ≤ ε := by
    have h : η ≤ ε/32 := min_le_left ..
    linarith only [h]
  refine ⟨η^2, pow_pos hη 2, ?_⟩
  intro V _ G L R D hn hR1 hD hD2 hself hcap hflags hQ
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let P := nr V * D
  let S := mRow G L R
  let T := mTot G (mWeight G L R)
  let Y := ∑ v, (S v)^2
  let W := ∑ v, (S v-D)^2
  let A := mTot G (fun v x => (mRatio G L R v x - 1)^2)
  have hP : 0 < P := mul_pos hn hD
  have hPD : R*(nr V)^2 = P*D := by
    calc R*(nr V)^2 = nr V*(R*nr V) := by ring
         _ = P*D := by rw [← hD2]; dsimp only [P]; ring
  have hf : (1-η^2)*P ≤ flags G := by simpa only [P, mul_assoc] using hflags
  obtain ⟨hA, hWeights⟩ := mFlagBounds G L hR hself hcap
  change A ≤ 18*(T-flags G) at hA
  change mTot G (fun v x => |mWeight G L R v x - 1|) ≤ T-flags G + capDev G L R at hWeights
  have hA0 : 0 ≤ A := sum_nonneg fun v _ => sum_nonneg fun x _ => sq_nonneg _
  have hFT : flags G ≤ T := by linarith only [hA, hA0]
  have hY : Y ≤ R*Q G L := mEnergy G L hR
  have hYhi : Y ≤ (1+η^2)*P*D := by
    calc Y ≤ R*((1+η^2)*(nr V)^2) := hY.trans (mul_le_mul_of_nonneg_left hQ hR.le)
         _ = (1+η^2)*(R*(nr V)^2) := by ring
         _ = _ := by rw [hPD]; ring
  have hW0 : 0 ≤ W := sum_nonneg fun v _ => sq_nonneg _
  have hcenter : W = Y - 2*D*T + P*D := mCenter S D
  -- Both summands on the left are nonnegative: the squared row error, and
  -- the excess of the total weight over the number of oriented edges.
  have hbudget : W + 2*D*(T-flags G) ≤ 3*η^2*P*D := by
    nlinarith only [hcenter, hYhi, mul_le_mul_of_nonneg_left hf hD.le]
  have hvar : W ≤ 3*η^2*P*D := by
    nlinarith only [hbudget, mul_nonneg hD.le (sub_nonneg.2 hFT)]
  have hgap : T-flags G ≤ 2*η^2*P := by
    apply le_of_mul_le_mul_right _ hD
    nlinarith only [hbudget, hW0, mul_nonneg (mul_nonneg (sq_nonneg η) hP.le) hD.le]
  have hFhi : flags G ≤ 2*P := by
    refine hFT.trans (le_of_mul_le_mul_right ?_ hD)
    have hPD0 := mul_nonneg hP.le hD.le
    nlinarith only [hcenter, hW0, hYhi, hPD0, mul_le_mul_of_nonneg_right (hη2.trans hη1) hPD0]
  have hCaps : capDev G L R ≤ 19*η*P := by
    have hy := mYoungFlags G L R η
    change 2*η*capDev G L R ≤ A + flags G*η^2 at hy
    apply le_of_mul_le_mul_left _ hη
    nlinarith only [hy, hA, hgap, mul_le_mul_of_nonneg_right hFhi (sq_nonneg η)]
  have hRows : (∑ v, |S v-D|) ≤ 2*η*P := by
    have hy := mYoungRows (fun v => S v-D) (η*D)
    change 2*(η*D)*(∑ v, |S v-D|) ≤ W + nr V*(η*D)^2 at hy
    have heq : nr V*(η*D)^2 = η^2*P*D := by dsimp only [P]; ring
    rw [heq] at hy
    apply le_of_mul_le_mul_left _ (mul_pos hη hD)
    nlinarith only [hy, hvar]
  have hDegrees : (∑ v, |d G v-D|) ≤ 23*η*P := by
    have htri := mDegTriangle G L R D
    change (∑ v, |d G v-D|) ≤ mTot G (fun v x => |mWeight G L R v x - 1|) +
      ∑ v, |S v-D| at htri
    nlinarith only [htri, hWeights, hgap, hCaps, hRows, mul_le_mul_of_nonneg_right hη2 hP.le]
  have hQlo : (1-2*η^2)*(nr V)^2 ≤ Q G L := by
    apply le_of_mul_le_mul_left _ hR
    calc R*((1-2*η^2)*(nr V)^2) = (1-2*η^2)*(P*D) := by rw [← hPD]; ring
         _ ≤ Y := by nlinarith only [hcenter, hW0, mul_le_mul_of_nonneg_left (hf.trans hFT) hD.le]
         _ ≤ _ := hY
  refine ⟨hDegrees.trans ?_, hCaps.trans ?_, le_trans ?_ hQlo⟩
  · have h : 23*η ≤ ε := by linarith only [hη, hηε]
    simpa only [P, mul_assoc] using mul_le_mul_of_nonneg_right h hP.le
  · have h : 19*η ≤ ε := by linarith only [hη, hηε]
    simpa only [P, mul_assoc] using mul_le_mul_of_nonneg_right h hP.le
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [hη2, hη, hηε]

end Erdos713.Stab
