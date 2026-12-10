import Submission.ChartSec
import Submission.TagPositive
import Submission.TagFibers

/-! # Each staggered quadratic signature occurs at most twice in an arithmetic progression. -/

namespace E138

open scoped BigOperators

/-- Along three integer samples on one common affine line, the congruence of the squared
norms implies a divisibility independent of the intercept and with no unit assumptions. -/
private theorem curvature_dvd {κ : Type*} [Fintype κ] {h j q : ℤ} {X Y Z : κ → ℤ}
    (hline : ∀ i, h * (Z i - X i) = j * (Y i - X i))
    (hcY : q ∣ (∑ i, (Y i)^2) - (∑ i, (X i)^2))
    (hcZ : q ∣ (∑ i, (Z i)^2) - (∑ i, (X i)^2)) :
    q ∣ j*(j-h) * (∑ i, (Y i - X i)^2) := by
  have hi (i : κ) : h^2 * ((Z i)^2 - (X i)^2) - (j*h) * ((Y i)^2 - (X i)^2) =
      j*(j-h)*(Y i-X i)^2 := by
    linear_combination (h*(Z i+X i)+j*(Y i-X i))*(hline i)
  have H := dvd_sub (dvd_mul_of_dvd_right hcZ (h^2)) (dvd_mul_of_dvd_right hcY (j*h))
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib] at H
  simpa only [Finset.mul_sum, ← hi] using H

/-- Abstract contradiction for a hypothetical triple collision, replacing a separate field
interpolation for each modulus. This permits a *fixed* number of pairwise coprime prime powers. -/
private theorem triple_impossible {κ ι : Type*} [Fintype κ] [Fintype ι]
    (q : ι → ℕ) (hcop : Pairwise fun i j => (q i).Coprime (q j))
    {h j : ℤ} (hj : h < j) (hh : 0 < h) (V : κ → ℤ) (hV : 0 < ∑ i, (V i)^2)
    (X Y Z : ι → κ → ℤ) (hYX : ∀ p i, Y p i - X p i = V i)
    (hline : ∀ p i, h*(Z p i-X p i) = j*(Y p i - X p i))
    (hbound : j*(j-h)*(∑ i, (V i)^2) < ((∏ p, q p : ℕ) : ℤ))
    (heqY : ∀ p, (q p : ℤ) ∣ (∑ i, (Y p i)^2) - (∑ i, (X p i)^2))
    (heqZ : ∀ p, (q p : ℤ) ∣ (∑ i, (Z p i)^2) - (∑ i, (X p i)^2)) : False := by
  have hdvd (p : ι) : (q p : ℤ) ∣ j*(j-h)*(∑ i, (V i)^2) := by
    simpa only [hYX] using curvature_dvd (hline p) (heqY p) (heqZ p)
  have H := Fintype.prod_dvd_of_coprime (s := fun p => (q p : ℤ))
    (fun i l h => Nat.Coprime.isCoprime (hcop h)) hdvd
  exact (not_le_of_gt hbound) (by
    simpa only [Nat.cast_prod] using
      (Int.le_of_dvd (mul_pos (mul_pos (lt_trans hh hj) (sub_pos.mpr hj)) hV) H))


private lemma chart_gap {m K R n i : ℕ} (hm : 0 < m) (hR : 1 < R) (j : Fin m) :
    -(2*(R : ℤ)) ≤ dig m K R n i j.val ∧ dig m K R n i j.val ≤ 2*(R : ℤ) := by
  let x : ℝ := (K : ℝ) * n / (R : ℝ)^(i+1)
  let u : ℝ := (j.val : ℝ) / m
  have hR' : 1 < (R : ℝ) := by exact_mod_cast hR
  have hR0 : 0 < (R : ℝ) := lt_trans (by norm_num) hR'
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := by
    apply (div_le_iff₀ hm').2
    simp
  have hx : (K : ℝ)*n/(R : ℝ)^i = R*x := by
    dsimp [x]; field_simp [hR0.ne']; ring
  have h0 : chart m K R n i j = ⌊(R : ℝ)*x+u⌋ := by simp [chart, hx, u]
  have h1 : chart m K R n (i+1) j = ⌊x+u⌋ := rfl
  rw [dig,h0,h1]
  have L := Int.floor_le ((R : ℝ)*x+u)
  have U := Int.lt_floor_add_one ((R : ℝ)*x+u)
  have L' := mul_le_mul_of_nonneg_left (Int.floor_le (x+u)) hR0.le
  have U' := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (x+u)).le hR0.le
  have ru₀ := mul_nonneg hR0.le hu₀
  have ru₁ := mul_le_mul_of_nonneg_left hu₁ hR0.le
  constructor
  · exact_mod_cast (show -(2*(R:ℝ)) ≤ (⌊(R:ℝ)*x+u⌋ : ℤ) - (R:ℝ)*(⌊x+u⌋ : ℤ) by linarith)
  · exact_mod_cast (show ((⌊(R:ℝ)*x+u⌋ : ℤ) : ℝ) - (R:ℝ)*(⌊x+u⌋ : ℤ) ≤ 2*(R:ℝ) by linarith)

theorem digit_energy_diff_le {B m K R n n' : ℕ} (hm : 0 < m) (hR : 1 < R) (j : Fin m) :
    ∑ i : Fin B, (dig m K R n' i j.val - dig m K R n i j.val)^2 ≤ (16*B*R^2 : ℕ) := by
  have H (i : Fin B) : (dig m K R n' i j - dig m K R n i j)^2 ≤ (16*(R : ℤ)^2) := by
    rcases chart_gap (K:=K) (n:=n) (i:=i) hm hR j with ⟨h1,h2⟩
    rcases chart_gap (K:=K) (n:=n') (i:=i) hm hR j with ⟨h3,h4⟩
    have hA : 0 ≤ 4* (R:ℤ) - (dig m K R n' i j - dig m K R n i j) := by linarith
    have hB : 0 ≤ 4* (R:ℤ) + (dig m K R n' i j - dig m K R n i j) := by linarith
    nlinarith [mul_nonneg hA hB]
  calc
    _ ≤ ∑ _i : Fin B, (16*(R:ℤ)^2) := Finset.sum_le_sum fun i _ => H i
    _ = _ := by simp; ring

/-- Global multiplicity bound for the joint primary and quadratic signatures. -/
theorem tag_le_two {B m k K R N a d : ℕ} (q : Fin m → ℕ)
    (hk : 2 ≤ k) (hm : 0 < m) (_hB : 0 < B) (hK : 0 < K) (hR : 1 < R)
    (hcop : Pairwise fun j l => (q j).Coprime (q l))
    (hprod : 16*B*R^2*k^4 < ∏ j, q j) (hN : K*N < R^B) (hd : 0 < d)
    (hend : a+(k-1)*d ≤ N) :
    ∀ x, (Finset.univ.filter (fun t : Fin k => tag B m k K R q (a+t.val*d)=x)).card ≤ 2 := by
  apply fibers_le_two_of_no_triple
  intro s t u hst htu hst' hsu'
  let X (j : Fin m) (i : Fin B) := dig m K R (a+s.val*d) i.val j.val
  let Y (j : Fin m) (i : Fin B) := dig m K R (a+t.val*d) i.val j.val
  let Z (j : Fin m) (i : Fin B) := dig m K R (a+u.val*d) i.val j.val
  let j0 : Fin m := ⟨0,hm⟩
  let V (i : Fin B) := Y j0 i-X j0 i
  let h : ℤ := (t.val : ℤ)-s.val
  let l : ℤ := (u.val : ℤ)-s.val
  have hst₀ : s.val < t.val := hst
  have htu₀ : t.val < u.val := htu
  have hh : 0 < h := by dsimp [h]; omega
  have hl : h < l := by dsimp [h,l]; omega
  have hY : ∀ j i, Y j i-X j i = V i := fun j i => dig_diff_agree (congrArg Prod.fst hst') i j j0
  have hsec : ∀ j i, h*(Z j i-X j i) = l*(Y j i-X j i) := fun j i =>
    (dig_secant s t u (congrArg Prod.fst hst') (congrArg Prod.fst hsu') i j).symm
  have hlt : a+s.val*d < a+t.val*d := by gcongr
  have htend : a+t.val*d ≤ a+(k-1)*d := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (show t.val ≤ k-1 by omega)) _
  have htN : K*(a+t.val*d) < R^B := lt_of_le_of_lt (Nat.mul_le_mul_left K (htend.trans hend)) hN
  obtain ⟨i, hi⟩ := exists_dig_ne hm hK hR hlt htN j0
  have hV : 0 < ∑ i, (V i)^2 := by
    apply Finset.sum_pos' (fun i _ => sq_nonneg _)
    exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi.symm)⟩
  have hbound₀ : ∑ i, (V i)^2 ≤ (16*B*R^2 : ℕ) := digit_energy_diff_le hm hR j0
  have hl₀ : l ≤ (k:ℤ) := by dsimp [l]; have := u.isLt; omega
  have hl₁ : l-h ≤ (k:ℤ) := by linarith
  have hbound : l*(l-h)*(∑ i, (V i)^2) < ((∏ j, q j : ℕ):ℤ) := by
    have hk₀ : 2 ≤ (k:ℤ) := by exact_mod_cast hk
    calc
      _ ≤ (k:ℤ)*(k:ℤ)*((16*B*R^2 : ℕ) : ℤ) := by gcongr
      _ = ((16*B*R^2 * k^2 : ℕ) : ℤ) := by push_cast; ring
      _ ≤ ((16*B*R^2 * k^4 : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_le_mul_left (16*B*R^2) (Nat.pow_le_pow_right (show 0 < k by omega) (by decide : 2 ≤ 4)))
      _ < _ := by exact_mod_cast hprod
  apply triple_impossible q hcop hl hh V hV X Y Z hY hsec hbound
  · intro j
    exact Int.ModEq.dvd (congrFun (congrArg Prod.snd hst') j)
  · intro j
    exact Int.ModEq.dvd (congrFun (congrArg Prod.snd hsu') j)

end E138
