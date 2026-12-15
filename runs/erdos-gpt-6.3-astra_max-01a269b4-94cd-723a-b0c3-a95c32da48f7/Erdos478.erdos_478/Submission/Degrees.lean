import Submission.Leading

/-!
# Degree bounds on the scaled ratio equations
-/
namespace Erdos478
noncomputable section

namespace Act
variable {K α ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {R : K → α → Prop} {e : K → α → ι → K} {v : K → α → K} {d h i k N : ℕ}

private lemma one (n : ℕ) : Act R e (fun _ _ => 1) n := (const _).mono (Nat.zero_le _)

private lemma zero (n : ℕ) : Act R e (fun _ _ => 0) n := (const _).mono (Nat.zero_le _)

lemma out (hh : 0 < h) (hd : h ≤ d) (hi : i ≤ N) (hk : k ≤ N) (hv : Act R e v (d*d)) :
    Act R e (fun t x => Erdos478.out d h i k t (v t x)) (2 * (N*(d*d))) := by
  have hdd : d ≤ d*d := Nat.le_mul_of_pos_left d (hh.trans_le hd)
  exact ((rise i (one _) ((power h).mono (hd.trans hdd))).mul
    (rise k hv ((power d).mono hdd))).mono (by
      rw [two_mul]; exact Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_right _ hk))

lemma normCoeff (hh : 0 < h) (hd : h ≤ d) (hN : d ≤ N)
    (hi : i ≤ N) (hk : k ≤ N) (hv : Act R e v (d*d)) :
    Act R e (fun t x => Erdos478.normCoeff d h i k t (v t x)) (5 * (N*(d*d)*d)) := by
  let B := N*(d*d)
  have hd' := hh.trans_le hd
  have hdd : d ≤ d*d := Nat.le_mul_of_pos_left d hd'
  have hb : d*d ≤ B := Nat.le_mul_of_pos_left _ (hd'.trans_le hN)
  have hb' : B ≤ B*d := Nat.le_mul_of_pos_right _ hd'
  have h₁ : Act R e (fun t _ => t^h) (d*d) := (power h).mono (hd.trans hdd)
  have h₂ : Act R e (fun t _ => t^d) (d*d) := (power d).mono hdd
  have h₃ : Act R e (fun t _ => t^(d-h)) (d*d) :=
    (power _).mono ((Nat.sub_le _ _).trans hdd)
  have hB {n : ℕ} (hn : n ≤ N) : n*(d*d) ≤ B := Nat.mul_le_mul_right _ hn
  have hu : Act R e (fun t x => Erdos478.out d h i k t (v t x)) (2*B) := out hh hd hi hk hv
  have ho : Act R e (fun t x => outDiff d h i k t (v t x)) (2*B) := by
    rw [two_mul]
    exact (((dr i 0 (one _) h₁).mono (hB hi)).mul ((rise k hv h₂).mono (hB hk))).add
      ((h₃.mono hb).mul ((dr k 0 hv h₂).mono (hB hk)))
  have hr : Act R e (fun t x => rootDiff d h i t (v t x)) (2*B) := by
    rw [two_mul]
    exact ((dr d (i:K) (one _) h₁).mono ((hB hN).trans (Nat.le_add_right _ _))).sub
      ((h₃.mono hb).mul ((dr h 0 hv h₂).mono (hB (hd.trans hN))))
  have hq : Act R e (fun t x => Erdos478.dq k ((v t x)^h) 1 0) (B*d) := by
    refine (dq k (hv.pow h) (one _) (zero _)).mono ?_
    exact (Nat.mul_le_mul hk (Nat.mul_le_mul_right (d*d) hd)).trans (by unfold B; nlinarith)
  have hp : Act R e (fun t x => Erdos478.dq h (Erdos478.out d h i k t (v t x)) ((v t x)^k) 0)
      (2*(B*d)) := by
    refine (dq h hu ((hv.pow k).mono ((hB hk).trans (by omega))) (zero _)).mono ?_
    exact (Nat.mul_le_mul_right _ hd).trans (by nlinarith)
  have hz : Act R e (fun t x => outputCoeff d h i k t (v t x)) (5*(B*d)) :=
    ((hr.mul hq).mono (by omega)).add ((ho.mul hp).mono (by omega))
  have hc : Act R e (fun t x => correction d h i t (v t x)) (5*(B*d)) := by
    unfold correction
    by_cases he : d = h
    · simp only [if_pos he]
      exact (dq h hv ((one _).add (const_mul (i:K) h₁)) h₁).mono
        ((hB (hd.trans hN)).trans (by omega))
    · simp only [if_neg he]; exact zero _
  exact (((const _).mono (Nat.zero_le _)).sub (const_mul _ hz)).add (const_mul _ hc)

end Act

variable {K : Type*} [Field K] {ζ : K} {d h i k j l N : ℕ}

lemma pole_le (hh : 0 < h) (hd : h ≤ d) (hi : i ≤ N) (hk : k ≤ N) :
    pole d h i k ≤ 2 * (N*(d*d)) := by
  have hdd : d ≤ d*d := Nat.le_mul_of_pos_left d (hh.trans_le hd)
  rw [pole, Nat.mul_comm h, Nat.mul_comm d k, two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul hi (hd.trans hdd)) (Nat.mul_le_mul hk hdd)

/-- The two invariants which can agree identically for two sets of parameters. -/
def related (ζ : K) (d h : ℕ) (a b : ℕ × ℕ) : Prop :=
  pole d h a.1 a.2 = pole d h b.1 b.2 ∧
    ∃ r : Fin h × Fin h,
      normCoeff d h a.1 a.2 0 (branch ζ r).1 = normCoeff d h b.1 b.2 0 (branch ζ r).2

/-- Compare the orders at infinity, then the normalized first order terms. -/
def test (d h i k j l : ℕ) (t : K) (x : K × K) : K :=
  if pole d h i k = pole d h j l then
    normCoeff d h i k t x.1 - normCoeff d h j l t x.2
  else
    t^(pole d h j l - pole d h i k) * out d h i k t x.1 -
    t^(pole d h i k - pole d h j l) * out d h j l t x.2

lemma test_act (hh : 0 < h) (hd : h ≤ d) (hN : d ≤ N) (hi : i ≤ N) (hk : k ≤ N)
    (hj : j ≤ N) (hl : l ≤ N) :
    Act (fibres (K := K) d h i j) (vec d h) (test d h i k j l) (5 * (N*(d*d)*d)) := by
  have hv := act_left (K := K) hh hd i j
  have hw := act_right (K := K) hh hd i j
  unfold test
  by_cases hs : pole d h i k = pole d h j l
  · simp only [if_pos hs]
    exact (Act.normCoeff hh hd hN hi hk hv).sub (Act.normCoeff hh hd hN hj hl hw)
  · simp only [if_neg hs]
    have hi' := pole_le hh hd hi hk
    have hj' := pole_le hh hd hj hl
    have : N*(d*d) ≤ N*(d*d)*d := Nat.le_mul_of_pos_right _ (hh.trans_le hd)
    exact (((Act.power _).mul (Act.out hh hd hi hk hv)).mono (by omega)).sub
      (((Act.power _).mul (Act.out hh hd hj hl hw)).mono (by omega))

lemma test_ne (hz : IsPrimitiveRoot ζ h) (hh : 0 < h) (hd : h ≤ d)
    (hn : ¬related ζ d h (i,k) (j,l)) (r : Fin h × Fin h) :
    test d h i k j l 0 (branch ζ r) ≠ 0 := by
  unfold test
  split
  · next hs => exact sub_ne_zero.mpr (fun e => hn ⟨hs, r, e⟩)
  · next hs =>
      have hv : (branch ζ r).1 ≠ 0 := branch_ne_zero hh (branch_pow hz r.1)
      have hw : (branch ζ r).2 ≠ 0 := branch_ne_zero hh (branch_pow hz r.2)
      rcases lt_or_gt_of_ne hs with he|he
      · simp [zero_pow (Nat.sub_pos_of_lt he).ne', Nat.sub_eq_zero_of_le he.le,
          out_zero hh hd, pow_ne_zero l hw]
      · simp [zero_pow (Nat.sub_pos_of_lt he).ne', Nat.sub_eq_zero_of_le he.le,
          out_zero hh hd, pow_ne_zero k hv]

lemma test_zero {t v w z : K} (hd : h ≤ d) (ht : t ≠ 0)
    (hf : fibre d h i t v) (hf' : fibre d h j t w)
    (hne : d = h → v ≠ 1 + (i:K)*t^h) (hne' : d = h → w ≠ 1 + (j:K)*t^h)
    (hu : out d h i k t v = t^(pole d h i k) * z)
    (hu' : out d h j l t w = t^(pole d h j l) * z) : test d h i k j l t (v,w) = 0 := by
  unfold test
  split
  · next hs =>
      rw [hs, ← hu'] at hu
      exact sub_eq_zero.mpr (normCoeff_eq hd ht hf hf' hne hne' hs hu)
  · simp only [hu, hu', ← mul_assoc, ← pow_add]
    have he : (pole d h j l - pole d h i k) + pole d h i k =
        (pole d h i k - pole d h j l) + pole d h j l := by omega
    rw [he, sub_self]

end
end Erdos478
