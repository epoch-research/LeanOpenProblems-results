import Submission.R970.EulerBridge2
namespace Erdos970.EulerBridge
open EulerLoss Rosser
noncomputable section

def elem : List ℕ → ℕ → ℝ
  | [], 0 => 1
  | [], _+1 => 0
  | _ :: _, 0 => 1
  | p :: ps, r+1 => elem ps (r+1) + recip p * elem ps r

lemma elem_zero (ps : List ℕ) : elem ps 0 = 1 := by cases ps <;> rfl
lemma elem_nonneg (ps : List ℕ) (r : ℕ) : 0 ≤ elem ps r := by
  induction ps generalizing r with
  | nil => cases r <;> simp [elem]
  | cons p ps ih => cases r with
    | zero => norm_num [elem]
    | succ r => exact add_nonneg (ih _) (mul_nonneg (by simp [recip]) (ih _))

lemma v_bounds (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) : 0 < v ps ∧ v ps ≤ 1 := by
  induction ps with
  | nil => norm_num [v]
  | cons p ps ih =>
    have h := ih fun q hq => hp q (.tail _ hq)
    have h₀ := one_sub_recip_pos p (hp p (.head _))
    refine ⟨mul_pos h₀ h.1,?_⟩
    simp only [v]; calc
      _ ≤ 1 * v ps := mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) h.1.le
      _ ≤ _ := by simpa using h.2

lemma raw_nonneg (T : Cutoff) (ps : List ℕ) (d : ℕ) (b : Bool) (hp : ∀ p ∈ ps, p.Prime) : 0 ≤ raw T ps d b := by
  induction ps generalizing d b with
  | nil => cases b <;> simp [raw,v,loss]
  | cons p ps ih =>
    have ht := fun q hq => hp q (.tail _ hq)
    have h := fun d' b' => ih d' b' ht
    have hg : 0 ≤ recip p := by simp [recip]
    cases b with
    | false => rw [raw_lo _ _ _ _ (hp p (.head _))]; exact add_nonneg (h ..) (mul_nonneg hg (h ..))
    | true => rw [raw_hi _ _ _ _ (hp p (.head _))]; split_ifs <;> apply add_nonneg (h ..) (mul_nonneg hg _)
              · exact h ..
              · exact (v_bounds ps ht).1.le

private lemma parity_step (s : ℕ) : (!decide (s%2=1)) = decide ((s+1)%2=1) := by
  by_cases h : s%2=1
  · simp [h,show (s+1)%2=0 by omega]
  · simp [h,show (s+1)%2=1 by omega]

private theorem depthCut_raw_aux (R : ℕ) (T : Cutoff) (ps : List ℕ) (d : ℕ) (b : Bool)
    (hR : R%2=1) (hn : ps.Nodup) (hd : d ≠ 0) (hP : ∀ p ∈ ps, p.Prime ∧ ¬p ∣ d)
    (hlen : d.primeFactors.card ≤ R) (hb : b = decide (d.primeFactors.card%2=1)) :
    raw (depthCut R T) ps d b ≤ raw T ps d b + elem ps (R + 1 - d.primeFactors.card) := by
  induction ps generalizing d b with
  | nil => cases b <;> simp [raw,v,loss,elem_nonneg]
  | cons p ps ih =>
    have hp := hP p (.head _)
    have ht := fun q hq => hP q (.tail _ hq)
    have ht' := tailFacts hn hp.1 ht
    have hpr := fun q hq => (ht q hq).1
    have hnd := (List.nodup_cons.mp hn).2
    have h₀ := ih d b hnd hd ht hlen hb
    have hc := depth_mul_prime hp.1 hd hp.2
    have hg : 0 ≤ recip p := by simp [recip]
    by_cases sat : d.primeFactors.card = R
    · have heqb : b = true := by simp [hb,sat,hR]
      simp only [heqb,sat,Nat.add_sub_cancel_left] at h₀ ⊢
      rw [raw_hi _ _ _ _ hp.1,raw_hi _ _ _ _ hp.1]
      simp only [depthCut,sat,lt_self_iff_false,decide_false,Bool.false_and,Bool.false_eq_true,↓reduceIte,elem,elem_zero]
      have hv := (v_bounds ps hpr).2
      have hnT := raw_nonneg T ps (d*p) false hpr
      have hv' := (v_bounds ps hpr).1.le
      split_ifs <;> nlinarith [mul_nonneg hg hnT,mul_nonneg hg (sub_nonneg.mpr hv)]
    · have hl : d.primeFactors.card < R := by omega
      have h₁ := ih (d*p) (!b) hnd (Nat.mul_ne_zero hd hp.1.ne_zero) ht' (by omega)
        (by simpa [hb,hc] using parity_step d.primeFactors.card)
      rw [hc] at h₁
      have heq : R+1 - d.primeFactors.card = (R+1-(d.primeFactors.card+1))+1 := by omega
      rw [heq] at h₀ ⊢
      cases b with
      | false =>
        simp only [Bool.not_false] at h₁
        rw [raw_lo _ _ _ _ hp.1,raw_lo _ _ _ _ hp.1,elem]
        nlinarith [mul_le_mul_of_nonneg_left h₁ hg]
      | true =>
        simp only [Bool.not_true] at h₁
        rw [raw_hi _ _ _ _ hp.1,raw_hi _ _ _ _ hp.1,elem]
        simp only [depthCut,hl,decide_true,Bool.true_and]
        split_ifs <;> nlinarith [mul_le_mul_of_nonneg_left h₁ hg,mul_nonneg hg (elem_nonneg ps (R+1-(d.primeFactors.card+1)))]

theorem depthCut_raw_le (R : ℕ) (T : Cutoff) (ps : List ℕ) (hR : R%2=1)
    (hn : ps.Nodup) (hP : ∀ p ∈ ps, p.Prime) :
    raw (depthCut R T) ps 1 false ≤ raw T ps 1 false + elem ps (R+1) := by
  simpa using depthCut_raw_aux R T ps 1 false hR hn one_ne_zero
    (fun p hm => ⟨hP p hm,(hP p hm).not_dvd_one⟩) (by simp) (by simp)

def tot : List ℕ → ℝ
  | [] => 0
  | p::ps => recip p + tot ps
lemma tot_nonneg (ps : List ℕ) : 0 ≤ tot ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact add_nonneg (by simp [recip]) ih

private lemma power_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x^(n+1)+(n+1:ℕ)*y*x^n ≤ (y+x)^(n+1) := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hy hx)
    push_cast at h ⊢
    rw [pow_succ (y+x) (n+1)]
    apply le_trans _ h
    rw [pow_succ x (n+1), pow_succ x n]
    nlinarith only [mul_nonneg (mul_nonneg (by positivity : 0≤(n:ℝ)+1) (sq_nonneg y)) (pow_nonneg hx n)]

theorem elem_le_tot_pow_div (ps : List ℕ) (r : ℕ) : elem ps r ≤ (tot ps)^r / r.factorial := by
  have h (qs : List ℕ) (n : ℕ) : (n.factorial:ℝ) * elem qs n ≤ (tot qs)^n := by
    induction qs generalizing n with
    | nil => cases n <;> simp [elem,tot]
    | cons p qs ih =>
      obtain _ | n := n
      · simp [elem]
      · have hg : 0 ≤ recip p := by simp [recip]
        have h₁ := ih (n+1)
        have h₂ := mul_le_mul_of_nonneg_left (ih n) (show 0≤((n+1:ℕ):ℝ)*recip p by positivity)
        have ht := power_tangent (tot_nonneg qs) hg n
        rw [Nat.factorial_succ] at h₁ ⊢
        simp only [elem,tot]; push_cast at h₁ h₂ ⊢
        apply le_trans _ ht
        push_cast
        linarith
  exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using h ps r)

end
end Erdos970.EulerBridge
