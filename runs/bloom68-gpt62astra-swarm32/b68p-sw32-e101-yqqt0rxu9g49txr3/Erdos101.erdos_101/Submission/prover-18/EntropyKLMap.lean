import Submission.EntropySplit

/-!
# Finite relative entropy under a statistic

This file uses the real-valued `Law.kl` from `EntropySplit`. Every information
comparison explicitly assumes the required support domination. `kl_map_le`
is finite data processing; `half_mass_of_kl_small_event` transfers a small
reference probability for a Boolean test into a dimension-free bound on its
actual probability.
-/

namespace Erdos101.EntropySplit.Law

noncomputable section
open Finset
open scoped Classical BigOperators

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem mass_le_one (p : Law α) (a : α) : p a ≤ 1 := by
  rw [← p.sum_mass]; exact single_le_sum (fun i _ => p.nonneg i) (mem_univ a)

theorem expect_const (p : Law α) (c : ℝ) : p.expect (fun _ => c) = c := by
  simp [expect, ← sum_mul]

theorem expect_le_of_support (p : Law α) {f g : α → ℝ} (h : ∀ a, 0 < p a → f a ≤ g a) :
    p.expect f ≤ p.expect g := by
  apply sum_le_sum; intro i _
  rcases (p.nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  · exact mul_le_mul_of_nonneg_left (h i hi) hi.le

theorem expect_congr_of_support (p : Law α) {f g : α → ℝ} (h : ∀ a, 0 < p a → f a = g a) :
    p.expect f = p.expect g :=
  le_antisymm (p.expect_le_of_support fun a ha => (h a ha).le)
    (p.expect_le_of_support fun a ha => (h a ha).ge)

theorem map_map_apply (p : Law α) (f : α → β) (g : β → γ) (c : γ) :
    (p.map f).map g c = p.map (fun a => g (f a)) c := calc
  _ = ((p.map f).map g).expect (fun d => if d = c then 1 else 0) := (expect_indicator ..).symm
  _ = p.expect (fun a => if g (f a) = c then 1 else 0) := by rw [expect_map, expect_map]
  _ = (p.map (fun a => g (f a))).expect (fun d => if d = c then 1 else 0) := by rw [expect_map]
  _ = _ := expect_indicator ..

theorem map_pos_iff (p : Law α) (f : α → β) (b : β) :
    0 < p.map f b ↔ ∃ a, f a = b ∧ 0 < p a := by
  constructor
  · intro h
    rw [map_apply, sum_pos_iff_of_nonneg (fun i _ => ite_nonneg (p.nonneg i) le_rfl)] at h
    obtain ⟨a, _, ha⟩ := h
    split at ha
    · next hab => exact ⟨a, hab, ha⟩
    · exact False.elim ((lt_irrefl _) ha)
  · rintro ⟨a, rfl, ha⟩; exact ha.trans_le (p.mass_le_map f a)

theorem map_support (p q : Law α) (f : α → β) (hs : ∀ a, 0 < p a → 0 < q a) :
    ∀ b, 0 < p.map f b → 0 < q.map f b := by
  intro b hb
  obtain ⟨a, rfl, ha⟩ := (p.map_pos_iff f b).mp hb
  exact (hs a ha).trans_le (q.mass_le_map f a)

theorem kl_eq_expect_logSub (p q : Law α) :
    p.kl q = p.expect (fun a => Real.log (p a) - Real.log (q a)) := p.kl_eq_sum q

/-- Finite data processing for KL, including zero atoms. The comparison law on
`α` used in the proof has the `p`-weights of the fibers and the `q`-weights
within each fiber. -/
theorem kl_map_le (p q : Law α) (f : α → β) (hs : ∀ a, 0 < p a → 0 < q a) :
    (p.map f).kl (q.map f) ≤ p.kl q := by
  let P := p.map f
  let Q := q.map f
  have hPQ : ∀ b, 0 < P b → 0 < Q b := p.map_support q f hs
  let w (b : β) := P b / Q b
  have hw : q.expect (fun a => w (f a)) = 1 := calc
    _ = Q.expect w := (q.expect_map f w).symm
    _ = ∑ b, P b := by
      apply sum_congr rfl; intro b _
      change Q b * (P b / Q b) = P b
      rcases (P.nonneg b).eq_or_lt with h | h
      · simp [← h]
      · field_simp [(hPQ b h).ne']
    _ = 1 := P.total
  let r : Law α := ⟨fun a => q a * w (f a),
    fun a => mul_nonneg (q.nonneg a) (div_nonneg (P.nonneg _) (Q.nonneg _)), hw⟩
  have hP (a : α) (ha : 0 < p a) : 0 < P (f a) := ha.trans_le (p.mass_le_map f a)
  have hr : ∀ a, 0 < p a → 0 < r a := fun a ha =>
    mul_pos (hs a ha) (div_pos (hP a ha) (hPQ _ (hP a ha)))
  have he : p.kl r = p.kl q - P.kl Q := calc
    _ = p.expect (fun a => Real.log (p a) - Real.log (r a)) := kl_eq_expect_logSub ..
    _ = p.expect (fun a => (Real.log (p a) - Real.log (q a)) -
        (Real.log (P (f a)) - Real.log (Q (f a)))) := by
      apply p.expect_congr_of_support; intro a ha
      change _ - Real.log (q a * (P (f a) / Q (f a))) = _
      have hp := hP a ha
      have hq := hPQ _ hp
      rw [Real.log_mul (hs a ha).ne' (div_pos hp hq).ne', Real.log_div hp.ne' hq.ne']; ring
    _ = _ := by rw [expect_sub, p.kl_eq_expect_logSub q, P.kl_eq_expect_logSub Q, p.expect_map f]
  exact sub_nonneg.mp (he ▸ p.kl_nonneg r hr)

/-- The entropy of a bit is at most `log 2` nats. -/
theorem entropy_bool_le_log_two (p : Law Bool) : p.entropy ≤ Real.log 2 := by
  let q : Law Bool := ⟨fun _ => (2:ℝ)⁻¹, fun _ => by norm_num, by norm_num [Fintype.sum_bool]⟩
  have h := p.kl_nonneg q (fun _ _ => by change 0 < (2:ℝ)⁻¹; norm_num)
  change 0 ≤ -p.entropy - p.expect (fun _ => Real.log (2:ℝ)⁻¹) at h
  rw [expect_const, Real.log_inv] at h; linarith only [h]

/-- Lower bound on KL from one event: `P(C) * (-log Q(C)) - log 2`. -/
theorem event_log_le_kl (p q : Law α) (C : α → Bool) (hs : ∀ a, 0 < p a → 0 < q a) :
    p.map C true * (-Real.log (q.map C true)) - Real.log 2 ≤ p.kl q := by
  let P := p.map C
  let Q := q.map C
  have he : P.kl Q = -P.entropy -
      (P true * Real.log (Q true) + P false * Real.log (Q false)) := by
    rw [kl, expect, Fintype.sum_bool]
  have hn := mul_nonpos_of_nonneg_of_nonpos (P.nonneg false)
    (Real.log_nonpos (Q.nonneg false) (Q.mass_le_one false))
  change P true * (-Real.log (Q true)) - Real.log 2 ≤ _
  calc
    _ ≤ P.kl Q := by linarith only [he, hn, P.entropy_bool_le_log_two]
    _ ≤ _ := p.kl_map_le q C hs

/-- If the reference probability is at most `exp(-2(K+log 2))`, KL at most
`K` forces actual event probability at most one half. Works for null events. -/
theorem half_mass_of_kl_small_event (p q : Law α) (C : α → Bool) (hs : ∀ a, 0 < p a → 0 < q a)
    {K : ℝ} (hK : p.kl q ≤ K) (hQ : q.map C true ≤ Real.exp (-2 * (K + Real.log 2))) :
    p.map C true ≤ 1 / 2 := by
  by_contra! h
  have hp : 0 < p.map C true := by linarith only [h]
  have hq := p.map_support q C hs true hp
  have hlog := Real.log_le_log hq hQ
  rw [Real.log_exp] at hlog
  have htest := (p.event_log_le_kl q C hs).trans hK
  have hk : 0 < K + Real.log 2 := add_pos_of_nonneg_of_pos ((p.kl_nonneg q hs).trans hK)
    (Real.log_pos (by norm_num))
  have hneg := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hp.le
  linarith only [htest, hneg, mul_pos (sub_pos.mpr h) hk]

end
end Erdos101.EntropySplit.Law
