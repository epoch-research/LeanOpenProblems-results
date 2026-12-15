import Submission.Moment

/-!
# Selecting a pilot distribution by a complete bipartite tilt

Drawing the row tuple with weight proportional to the `d`-th moment of its
common neighbourhood and then drawing `d` columns from that neighbourhood
weights the column tuple by the `t`-th power of its common row probability.
This allows control of the common neighbourhood and every one-entry deletion
with the same choice of the row tuple.
-/

noncomputable section
namespace Erdos181.Law
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Neither the total fraction nor any of its one-coordinate ratios is too small. -/
def sound (μ : Law X) (R : X → Y → Prop) (α θ : ℝ) {d : ℕ} (z : Fin d → Y) :=
  α ≤ rowFrac μ R z univ ∧
  ∀ i, θ * rowFrac μ R z (univ.erase i) ≤ rowFrac μ R z univ

lemma mass_bound {μ : Law X} (d : ℕ) (hd : 0 < d) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 0 ≤ r) (h : r ^ d ≤ μ.E (fun x ↦ f x ^ d)) :
    r * μ.E (fun x ↦ f x ^ (d - 1)) ≤ 2 * μ.E (fun x ↦ f x ^ d) := by
  calc
    _ = μ.E (fun x ↦ r * f x ^ (d - 1)) := (E_mul' _ _ _).symm
    _ ≤ μ.E (fun x ↦ r^d + f x^d) := by
      refine E_le fun x ↦ ?_
      have hx := hf x
      rcases le_total r (f x) with he | he
      · apply le_add_of_nonneg_of_le (by positivity)
        exact (mul_le_mul_of_nonneg_right he (pow_nonneg hx _)).trans_eq (by
          rw [← pow_succ', Nat.sub_add_cancel hd])
      · apply le_add_of_le_of_nonneg _ (by positivity)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx he (d-1)) hr).trans_eq (by
          rw [← pow_succ', Nat.sub_add_cancel hd])
    _ ≤ _ := by rw [E_add, E_const]; linarith

lemma moment_lower (μ : Law X) (ν : Law Y) (R : X → Y → Prop) (p : ℝ)
    (hp : 0 ≤ p) (hdens : p ≤ ν.E (fun y ↦ μ.P (fun x ↦ R x y))) (t d : ℕ) :
    (p ^ t) ^ d ≤ (μ.iid t).E (fun a ↦ (ν.P (accepts R a)) ^ d) := by
  have ha : p^t ≤ (μ.iid t).E (fun a ↦ ν.P (accepts R a)) := by
    rw [avg_neighbourhood]
    exact (pow_le_pow_left₀ hp hdens t).trans (jensen_pow _ _ _ fun _ ↦ P_nonneg _ _)
  exact (pow_le_pow_left₀ (by positivity) ha d).trans (jensen_pow _ _ _ fun _ ↦ P_nonneg _ _)

set_option maxHeartbeats 600000 in
lemma tilted_error (μ : Law X) (ν : Law Y) (R : X → Y → Prop)
    (t d : ℕ) (p α θ ε : ℝ) (hd : 0 < d) (hp : 0 < p)
    (hα : 0 ≤ α) (hθ : 0 ≤ θ) (hε : 0 < ε)
    (hdens : p ≤ ν.E (fun y ↦ μ.P (fun x ↦ R x y)))
    (htot : α^t ≤ ε / 4 * (p ^ t) ^ d) (hdel : d * θ^t * 2 ≤ ε / 4 * p^t) :
    (μ.iid t).E (fun a ↦ (ν.P (accepts R a))^d *
      ((ν.restrict (accepts R a)).iid d).P (fun z ↦ ¬sound μ R α θ z)) ≤
      ε / 2 * (μ.iid t).E (fun a ↦ (ν.P (accepts R a))^d) := by
  let H := (μ.iid t).E (fun a ↦ (ν.P (accepts R a))^d)
  let J := (μ.iid t).E (fun a ↦ (ν.P (accepts R a))^(d-1))
  have hH : (p^t)^d ≤ H := moment_lower μ ν R p hp.le hdens t d
  have hJ : p^t * J ≤ 2*H := mass_bound d hd _ (fun _ ↦ P_nonneg _ _) (by positivity) hH
  have hJ' : 0 ≤ J := E_nonneg fun _ ↦ pow_nonneg (P_nonneg _ _) _
  let r := fun (z : Fin d → Y) (i : Fin d) ↦ rowFrac μ R z (univ.erase i)
  have hr z i : 0 ≤ r z i := P_nonneg _ _
  have hpt (z : Fin d → Y) : (rowFrac μ R z univ)^t * ind (¬sound μ R α θ z) ≤
      α^t + θ^t * ∑ i, r z i ^ t := by
    have hz : 0 ≤ rowFrac μ R z univ := P_nonneg _ _
    have hs := sum_nonneg (s := univ) fun i _ ↦ pow_nonneg (hr z i) t
    by_cases he : sound μ R α θ z
    · rw [ind_of_false (not_not.mpr he), mul_zero]; positivity
    rw [ind_of_true he, mul_one]
    unfold sound at he
    push Not at he
    by_cases ha : α ≤ rowFrac μ R z univ
    · obtain ⟨i,hi⟩ := he ha
      refine le_add_of_nonneg_of_le (by positivity) ((pow_le_pow_left₀ hz hi.le t).trans ?_)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun j ↦ r z j ^ t) (fun j _ ↦ pow_nonneg (hr z j) _) (mem_univ i))
        (by positivity)
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hz (le_of_not_ge ha) t) (mul_nonneg (pow_nonneg hθ _) hs)
  have havg (i : Fin d) : (ν.iid d).E (fun z ↦ r z i ^ t) = J := by
    unfold r
    rw [moment, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  refine (tilt μ ν R t d (fun z ↦ ind (¬sound μ R α θ z))).symm.le.trans ?_
  refine (E_le hpt).trans ?_
  rw [E_add, E_const, E_mul', E_sum _ _ (fun i z ↦ r z i ^ t)]
  simp only [havg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h₁ : α ^ t ≤ ε / 4 * H :=
    htot.trans (mul_le_mul_of_nonneg_left hH (by positivity))
  have h₂ : θ ^ t * (d * J) ≤ ε / 4 * H := by
    have h₃ := mul_le_mul_of_nonneg_right hdel hJ'
    have h₄ := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ ε/4)
    linarith only [h₃, h₄]
  change _ ≤ ε / 2 * H
  linarith only [h₁,h₂]

/-- There is a distribution of the columns that is diffuse and gives low
failure probability under independent sampling. -/
theorem good_prior (μ : Law X) (ν : Law Y) (R : X → Y → Prop)
    (t d : ℕ) (p α θ ε s : ℝ) (hd : 0 < d) (hp : 0 < p)
    (hα : 0 ≤ α) (hθ : 0 ≤ θ) (hε : 0 < ε) (hs : 0 ≤ s)
    (hdens : p ≤ ν.E (fun y ↦ μ.P (fun x ↦ R x y)))
    (htot : α^t ≤ ε / 4 * (p ^ t) ^ d) (hdel : d * θ^t * 2 ≤ ε / 4 * p^t)
    (hsize : s ^ d ≤ (p ^ t) ^ d / 4) :
    ∃ π : Law Y, (∀ y, s * π.mass y ≤ ν.mass y) ∧
       (π.iid d).P (fun z ↦ ¬sound μ R α θ z) ≤ ε := by
  by_contra! h
  let Q (a : Fin t → X) := (ν.restrict (accepts R a)).iid d
  let test (z : Fin d → Y) := ¬sound μ R α θ z
  let b (a : Fin t → X) := ν.P (accepts R a)
  have hx (a : Fin t → X) : ε * b a ^ d ≤
      b a ^ d * (Q a).P test + ε * s ^ d := by
    have hn : 0 ≤ b a := P_nonneg _ _
    rcases le_total s (b a) with ha | ha
    · have ht : ε < (Q a).P test := h _ (restrict_upper ha)
      rw [mul_comm ε]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ht.le (by positivity))
        (by positivity)
    · exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (P_nonneg _ _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn ha _) hε.le)
  have h₁ := E_le (μ := μ.iid t) hx
  rw [E_mul', E_add, E_const] at h₁
  have hh : (p ^ t)^d ≤ (μ.iid t).E (fun a ↦ b a ^ d) :=
    moment_lower _ _ R p hp.le hdens _ _
  have h₂ : (μ.iid t).E (fun a ↦ b a ^ d * (Q a).P test) ≤
      ε / 2 * (μ.iid t).E (fun a ↦ b a ^ d) :=
    tilted_error _ _ R t d p α θ ε hd hp hα hθ hε hdens htot hdel
  have h₃ := mul_le_mul_of_nonneg_left hh hε.le
  have h₄ := mul_le_mul_of_nonneg_left hsize hε.le
  have h₅ : 0 < ε * (p ^ t) ^ d := by positivity
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Erdos181.Law
