import Submission.ClockBase

/-! Reserving designs before choosing the size and hashing parameters of the clock. -/
namespace Erdos66.Clock
open Filter Finset Real
noncomputable section

/-- The slack is already determined by the scale: neither extra field is used. -/
private def scaleSlack (q : Scale) : ℝ := (Params.mk q 1 1 le_rfl zero_lt_one).slack

private lemma scaleSlack_pos (q : Scale) : 0 < scaleSlack q :=
  (Params.mk q 1 1 le_rfl zero_lt_one).hs

private lemma prefix_min (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (n : ℕ) :
    ∃ x : ℝ, 0 < x ∧ ∀ i ≤ n, x ≤ a i := by
  obtain ⟨i, -, hi⟩ := exists_min_image (Iic n) a nonempty_Iic
  exact ⟨a i, ha i, fun j hj ↦ hi j (mem_Iic.mpr hj)⟩

private lemma relax_good {D : ℕ} {A : Design D} {ε ρ ε' ρ' : ℝ}
    (h : A.Good ε ρ) (he : ε ≤ ε') (hr : ρ ≤ ρ') : A.Good ε' ρ' := by
  have hg : 0 ≤ A.g := zero_le_one.trans h.one
  exact ⟨h.one, fun t ↦ (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl he) hg).trans (h.lo t),
    fun t ↦ (h.hi t).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl he) hg),
    fun t ↦ (h.exc t).trans (mul_le_mul_of_nonneg_right hr hg), h.mult⟩

/-- Given the product `b` of all earlier branching bounds, pay for `2 * b` in
advance. The remaining factor `k` in the new budget is covered by `Supply`. -/
private lemma reserve (supply : Supply) (g : ℕ → Scale) (r b : ℕ) :
    ∃ (k : ℕ) (t : ℝ), 1 ≤ k ∧ 1 ≤ t ∧ ∀ X ≥ t, ∀ excl : Finset ℕ, excl.card ≤ slots r →
      ∃ (D : ℕ) (A : Design D), D.Prime ∧ 2 < D ∧ D ∉ excl ∧ X ≤ log D ∧
        log D ≤ 10000 * X ∧ A.g ≤ k ∧ ∀ u ≤ r+1, A.Good (g u).η (g u).ρ ∧
          ((b * (2 * k) : ℕ) : ℝ) * log A.labels.card ≤ scaleSlack (g u) / 4 * log D := by
  obtain ⟨ε, he, he'⟩ := prefix_min (fun u ↦ (g u).η) (fun u ↦ (g u).hf) (r+1)
  obtain ⟨ρ, hr, hr'⟩ := prefix_min (fun u ↦ (g u).ρ) (fun u ↦ (g u).hr) (r+1)
  obtain ⟨δ, hd, hd'⟩ := prefix_min (fun u ↦ scaleSlack (g u) / 4 / (2 * (b:ℝ) + 1))
    (fun u ↦ by have := scaleSlack_pos (g u); positivity) (r+1)
  obtain ⟨k, hk, hs⟩ := supply ε ρ δ he hr hd (slots r)
  obtain ⟨t, ht⟩ := eventually_atTop.mp (hs.and (eventually_gt_atTop (log 2)))
  refine ⟨k, max 1 t, hk, le_max_left .., ?_⟩
  intro X hX excl hsize
  obtain ⟨h, h2⟩ := ht X ((le_max_right ..).trans hX)
  obtain ⟨D, A, hp, hex, hlo, hhi, good, hg, cost⟩ := h excl hsize
  have odd : 2 < D := by
    exact_mod_cast (log_lt_log_iff (by norm_num) (Nat.cast_pos.mpr hp.pos)).mp (h2.trans_le hlo)
  have hlog : 0 ≤ log D := zero_le_one.trans ((le_max_left ..).trans (hX.trans hlo))
  refine ⟨D, A, hp, odd, hex, hlo, hhi, hg, ?_⟩
  intro u hu
  refine ⟨relax_good good (he' u hu) (hr' u hu), ?_⟩
  have small : 2 * (b:ℝ) * δ ≤ scaleSlack (g u) / 4 := by
    have h := (le_div_iff₀' (by positivity : 0 < 2 * (b:ℝ) + 1)).mp (hd' u hu)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans h
  calc
    ((b * (2 * k) : ℕ) : ℝ) * log A.labels.card =
        2 * (b:ℝ) * (k * log A.labels.card) := by push_cast; ring
    _ ≤ 2 * (b:ℝ) * (δ * log D) := mul_le_mul_of_nonneg_left cost (by positivity)
    _ = 2 * (b:ℝ) * δ * log D := (mul_assoc ..).symm
    _ ≤ scaleSlack (g u) / 4 * log D := mul_le_mul_of_nonneg_right small hlog

/-- Only the product of the earlier caps is needed as state. Once fixed, the
reservations work for *every* extension of `g` to full parameters. -/
private lemma reserve_all (supply : Supply) (g : ℕ → Scale) :
    ∃ (K : ℕ → ℕ) (fee : ℕ → ℝ), (∀ r, 1 ≤ K r) ∧ (∀ r, 1 ≤ fee r) ∧
      ∀ f : ℕ → Params, (∀ u, (f u).toScale = g u) →
        ∀ r (X : ℝ), fee r ≤ X → ∀ excl : Finset ℕ, excl.card ≤ slots r →
          ∃ (D : ℕ) (A : Design D), D.Prime ∧ 2 < D ∧ D ∉ excl ∧
            X ≤ log D ∧ log D ≤ 10000 * X ∧ Gift f K r D A := by
  choose k t hk ht hs using reserve supply g
  let B : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) 1 (fun r b ↦ b * (2 * k r b))
  let K (r : ℕ) := k r (B r)
  have hB (r : ℕ) : (∏ j ∈ range r, 2 * K j) = B r := by
    induction r with
    | zero => simp [B]
    | succ r ih => rw [prod_range_succ, ih]
  refine ⟨K, fun r ↦ t r (B r), fun r ↦ hk r (B r), fun r ↦ ht r (B r), ?_⟩
  intro f hf r X hX excl hsize
  obtain ⟨D, A, hp, odd, hex, hlo, hhi, hg, hall⟩ := hs r (B r) X hX excl hsize
  refine ⟨D, A, hp, odd, hex, hlo, hhi, hg, ?_⟩
  intro u hu
  rw [budget, prod_range_succ, hB]
  specialize hall u hu
  rw [← hf u] at hall
  exact hall

private lemma choose_height (fee : ℕ → ℝ) (u : ℕ) (q : Params) :
    ∃ H : ℝ, 1 ≤ H ∧ (∀ r ∈ levels u, fee r * (10^12 * (u:ℝ)) ≤ H) ∧
      (q.G:ℝ) * 8 ≤ q.slack * H := by
  let fees := (levels u).image fun r ↦ fee r * (10^12 * (u:ℝ))
  obtain ⟨H, hH⟩ := (insert 1 (insert ((q.G:ℝ) * 8 / q.slack) fees)).exists_le
  refine ⟨H, hH _ (mem_insert_self ..), fun r hr ↦ ?_, (div_le_iff₀' q.hs).mp ?_⟩
  · exact hH _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hr)))
  · exact hH _ (mem_insert_of_mem (mem_insert_self ..))

theorem make_stock (supply : Supply) (scales : Scales) : Nonempty Stock := by
  obtain ⟨g, tend, shape⟩ := scales
  obtain ⟨K, fee, good, -, hproduce⟩ := reserve_all supply g
  let G (u : ℕ) := max 1 ((levels u).sup (budget K))
  have hG (u : ℕ) : 1 ≤ G u := le_max_left ..
  have hG' (u : ℕ) : 0 < (G u : ℝ) := Nat.cast_pos.mpr (hG u)
  -- Bound each rate by all the relevant budgets, then fit γ below all earlier rates.
  choose rate hr hhi using fun v : ℕ ↦
    prefix_min (fun u ↦ scaleSlack (g u) / 8 / (G u:ℝ))
      (fun u ↦ div_pos (div_pos (scaleSlack_pos _) (by norm_num)) (hG' u)) (v+1)
  choose γ hg hlo using fun u : ℕ ↦
    prefix_min (fun v ↦ rate v / 2) (fun v ↦ half_pos (hr v)) u
  let f (u : ℕ) : Params := ⟨g u, G u, γ u, hG u, hg u⟩
  choose H many thresholds hashes using fun u ↦ choose_height fee u (f u)
  exact ⟨{
    f, K, fee, H, rate, tend, shape, good
    limit := fun _ _ h ↦ (Finset.le_sup (f := budget K) h).trans (le_max_right ..)
    rate_lo := fun u v h ↦ (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp (hlo u v h)
    rate_hi := fun u v h ↦ (le_div_iff₀' (hG' u)).mp (hhi v u h)
    many, thresholds, hashes
    produce := hproduce f (fun _ ↦ rfl) }⟩

end
end Erdos66.Clock
