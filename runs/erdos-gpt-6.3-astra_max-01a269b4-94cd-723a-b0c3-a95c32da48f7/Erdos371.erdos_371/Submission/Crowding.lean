import Submission.PairSplit
import Submission.BandEstimates

/-!
# Logarithmic spreading

We add auxiliary primes in bands whose log endpoints have ratio `t²`.
Two conditionally independent auxiliary divisors pick up a different factor in
a band except with probability `≤ 1/t³`. The contribution when they differ is
`O(1/u²)` in a band with upper log endpoint `u²`, uniformly in the log ratio
produced by all the other primes. The strict inequality between the exponents
2 and 3 makes the resulting recursion summable, with a power saving for the
probability of never differing.
-/

noncomputable section
namespace ET.Pad
open Finset Real

lemma close_nonneg (x : ℝ) : 0 ≤ close x := by unfold close; split <;> simp

private lemma band_union {s y u : ℝ} (hs : 0 ≤ s) (h : s ≤ y) (hy : y ≤ u) :
    band s y ∪ band y u = band s u := by
  have hsy : exp (s^2) ≤ exp (y^2) := by gcongr
  have hyu : exp (y^2) ≤ exp (u^2) := by have := hs.trans h; gcongr
  ext p
  simp only [band, mem_union, mem_primes (exp_pos _).le]
  constructor
  · rintro (⟨⟨h₁,h₂⟩, hp⟩ | ⟨⟨h₁,h₂⟩, hp⟩)
    · exact ⟨⟨h₁, h₂.trans hyu⟩, hp⟩
    · exact ⟨⟨hsy.trans_lt h₁, h₂⟩, hp⟩
  · rintro ⟨⟨h₁,h₂⟩, hp⟩
    exact (le_or_gt (p:ℝ) (exp (y^2))).imp (fun h ↦ ⟨⟨h₁,h⟩,hp⟩) (fun h ↦ ⟨⟨h,h₂⟩,hp⟩)

private lemma band_disjoint {Q : Finset ℕ} {s y u : ℝ} (hs : 0 ≤ s) (h : s ≤ y)
    (hQ : ∀ p ∈ Q, (p:ℝ) ≤ exp (s^2)) : Disjoint (Q ∪ band s y) (band y u) := by
  refine disjoint_left.mpr fun p hp hq ↦ ?_
  have hsy : exp (s^2) ≤ exp (y^2) := by gcongr
  have hu : (p:ℝ) ≤ exp (y^2) := (mem_union.mp hp).elim
    (fun ha ↦ (hQ p ha).trans hsy) (fun ha ↦ ((mem_primes (exp_pos _).le).mp ha).1.2)
  exact hu.not_gt ((mem_primes (exp_pos _).le).mp hq).1.1

private lemma recur_ineq {s t u C : ℝ} (ht : 2 ≤ t) (hu : 0 < u) (hC : 0 < C) :
    1/t^3 * (2*C / (u/t)^2 + (t*s/(u/t))^3) + C/u^2 ≤
      2*C / u^2 + (t*s/u)^3 := by
  have ht0 : 0 < t := by linarith
  have h : 2*C/(u^2*t) ≤ C/u^2 := by
    field_simp
    exact ht
  calc
    _ = 2*C/(u^2*t) + (t*s/u)^3 + C/u^2 := by field_simp
    _ ≤ _ := by rw [mul_div_assoc 2 C (u^2)]; linarith only [h]

/-- The lower part `Q` of the auxiliary set can be arbitrary, as long as
it has safe primes and is disjoint from the expanding band. -/
lemma pair_bound {t C : ℝ} (ht : 2 ≤ t) (hC : 0 < C)
    (h : ∀ u : ℝ, 100 ≤ u/t → agree (band (u/t) u) ≤ 1/t^3 ∧
      ∀ x : ℝ, scatter (band (u/t) u) close x ≤ C/u^2)
    {Q : Finset ℕ} (hQ : Safe Q) {s : ℝ} (hs : 100 ≤ s)
    (hQ' : ∀ p ∈ Q, (p:ℝ) ≤ exp (s^2)) (n : ℕ) {u : ℝ} (hu : s ≤ u) (hn : u < n) :
    pair (Q ∪ band s u) close ≤ 2*C/u^2 + (t*s/u)^3 := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 ≤ s := by linarith
  have safe (w : ℝ) : Safe (Q ∪ band s w) := fun p hp ↦
    (mem_union.mp hp).elim (hQ p) (BE.band_safe hs p)
  induction n generalizing u with
  | zero => norm_num at hn; linarith
  | succ n ih =>
    have hu0 : 0 < u := by linarith
    rcases le_total (u/t) s with hstop|hcont
    · have h1 : 1 ≤ t*s/u := (one_le_div hu0).mpr ((div_le_iff₀' ht0).mp hstop)
      calc
        _ ≤ pair (Q ∪ band s u) (fun _ ↦ 1) :=
          pair_mono (safe u) fun x ↦ by unfold close; split <;> norm_num
        _ = 1 := pair_const (safe u) _
        _ ≤ _ := (one_le_pow₀ h1).trans (le_add_of_nonneg_left (by positivity))
    have hdec : u/t + 1 ≤ u := by
      have h₂ := mul_le_mul_of_nonneg_left ht (hs0.trans hcont)
      rw [div_mul_cancel₀ _ ht0.ne'] at h₂
      linarith
    have hnext : u/t < (n:ℝ) := by rw [Nat.cast_succ] at hn; linarith
    have hih := ih hcont hnext
    have hband := h u (hs.trans hcont)
    have hsp := pair_split (U := band (u/t) u) (safe (u/t)) (BE.band_safe (hs.trans hcont))
      (band_disjoint hs0 hcont hQ') close close_nonneg
    rw [union_assoc, band_union hs0 hcont (by linarith)] at hsp
    refine hsp.trans (le_trans (add_le_add ?_ ?_) (recur_ineq (s := s) ht hu0 hC))
    · exact mul_le_mul hband.1 hih (pair_nonneg (safe _) close_nonneg) (by positivity)
    · exact (pair_mono (safe u) hband.2).trans_eq (pair_const (safe u) _)

/-- The expected conditional mass in a logarithmic window around the chosen
auxiliary divisor is inversely proportional (as an upper bound) to the log scale. -/
theorem mean_crowd : ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 100 ≤ v →
    mean (pool v) (crowd (pool v)) ≤ C/v^12 := by
  obtain ⟨t,C,ht,hC,h⟩ := band_estimates
  refine ⟨2*C+t^3, by positivity, ?_⟩
  intro v hv
  have hv1 : 1 ≤ v := by linarith
  have hv2 : 100 ≤ v^2 := hv.trans (le_self_pow₀ hv1 (by decide))
  obtain ⟨n, hn⟩ := exists_nat_gt (v^6)
  have hsmall : ∀ p ∈ small v, (p:ℝ) ≤ exp ((v^2)^2) := by
    intro p hp
    refine le_trans ((mem_primes (by have := A_pos; positivity)).mp hp).1.2 (exp_le_exp.mpr ?_)
    rw [← pow_mul]
    exact le_self_pow₀ hv1 (by decide)
  have e : pool v = small v ∪ band (v^2) (v^6) := by
    simp only [pool, large, band, ← pow_mul, show 2*2=4 by decide, show 6*2=12 by decide]
  change pair (pool v) close ≤ _
  rw [e]
  refine (pair_bound ht hC h (small_safe v) hv2 hsmall n
    (pow_le_pow_right₀ hv1 (by decide : 2 ≤ 6)) hn).trans_eq ?_
  field_simp

end ET.Pad
