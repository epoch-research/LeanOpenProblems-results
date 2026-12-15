import Submission.Sweep
import Submission.Resampling
import Submission.LinearTail

/-! Testing the final coins against the reflected distant blocks. -/
namespace Erdos66.Book
open Finset Real Filter

/-- With bounded multiplicities, even the coarse mean bound `2√b` permits
any fixed tilt. Choose one large enough to pay for all the targets. -/
private lemma last_tail (q : Params) (W : ℝ) (hW : 0 ≤ W) :
    ∀ᶠ b : ℕ in atTop, ∀ (μ : Law (Key → Bool)) (s : Finset Key) (w p : Key → ℝ),
      μ.Indep s (Law.bern p) → (∀ i ∈ s, p i ∈ Set.Icc 0 1) →
      (∀ i ∈ s, w i ∈ Set.Icc 0 W) → linSum s w p ≤ 2 * √(b:ℝ) →
      μ.prob (fun ω ↦ q.ε*b < 2 * linSum s w (draw ω)) ≤ exp (-(5*b:ℝ)) := by
  let lam := 32 / q.ε
  have he := q.he
  have hl : 0 < lam := div_pos (by norm_num) he
  let C := lam^2 * W * exp (lam*W)
  have hC : 0 ≤ C := by unfold C; positivity
  have ht : Tendsto (fun b : ℕ ↦ √(b:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (8 / q.ε), ht.eventually_ge_atTop (C*2),
    eventually_ge_atTop 1] with b h₁ h₂ hb
  intro μ s w p hi hp hw hm
  refine (μ.prob_mono ?_).trans ((linear_tail μ s w p W (q.ε*b/4) lam hi hp hw hW
    (by positivity) hl).trans ?_)
  · intro ω hbad
    have h : 8 * √(b:ℝ) ≤ q.ε*b := by
      simpa only [mul_assoc, mul_self_sqrt (Nat.cast_nonneg _)] using
        mul_le_mul_of_nonneg_right ((div_le_iff₀' he).mp h₁) (sqrt_nonneg (b:ℝ))
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith only [hbad, h, hm]
  · have htilt : C * linSum s w p ≤ b := by
      refine (mul_le_mul_of_nonneg_left hm hC).trans ?_
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg _)).trans_eq
        (mul_self_sqrt (Nat.cast_nonneg _))
    have hspeed : -lam * (q.ε*b/4) = -(8*b:ℝ) := by
      unfold lam
      field_simp
      ring
    have htwo : 2 ≤ exp (2*(b:ℝ)) := by
      refine le_trans ?_ (add_one_le_exp _)
      linarith only [(Nat.one_le_cast (α := ℝ)).mpr hb]
    refine (mul_le_mul_of_nonneg_right htwo (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp, hspeed]
    unfold C at htilt
    linarith only [htilt]

/-- A full key refines a low class, so the second lightness condition bounds
its multiplicity. The first condition cancels the denominator in `Sites.last`. -/
private lemma light_coins (q : Params) (t : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ (B : Book) (τ u : Table) (s : Finset ℤ) (μ : Law (Key → Bool)),
      B.Sites q b → s ⊆ block b → μ.Indep (B.vertices b) (Law.bern B.prob) →
      μ.prob (fun ω ↦ B.light q b t (B.survivors τ b s) ∧
        q.ε*b < 2 * ((s ∩ B.chosen τ u ω b).card : ℝ)) ≤ exp (-(5*b:ℝ)) := by
  classical
  filter_upwards [last_tail q (2 * (t:ℝ)) (by positivity)] with b htail
  intro B τ u s μ hsite hs hi
  by_cases hl : B.light q b t (B.survivors τ b s)
  case neg =>
    simp only [Law.prob, hl, false_and, if_false, Law.avg_const]
    exact (exp_pos _).le
  let T := B.survivors τ b s
  let k := B.key τ u b
  let w (i : Key) : ℝ := (T.filter fun y ↦ k y = i).card
  have hmem : ∀ y ∈ T, k y ∈ B.vertices b := by
    intro y hy
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    exact hsite.member b (q.refl b) none τ u y (hs hy) he
  have heval (x : Key → ℝ) : linSum (B.vertices b) w x = ∑ y ∈ T, x (k y) := by
    rw [← sum_fiberwise_of_maps_to' hmem x]
    simp only [linSum, w, sum_const, nsmul_eq_mul]
  have hw : ∀ i ∈ B.vertices b, w i ∈ Set.Icc 0 (2 * (t:ℝ)) := by
    intro i hi
    have hlow : i.low ∈ range (B.C b) := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
      exact (mem_product.mp hv).1
    have hcard : (T.filter fun y ↦ k y = i).card ≤ 2*t := by
      refine (card_le_card ?_).trans (hl.2 _ hlow)
      intro y hy
      obtain ⟨hy, he⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy, congrArg Key.low he⟩
    unfold w
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hcard⟩
  have hp : ∀ i ∈ B.vertices b, B.prob i ∈ Set.Icc 0 1 := by
    intro i hi
    have h := hsite.bound i (mem_biUnion.mpr ⟨b, mem_neighborhood.mpr (q.refl b), hi⟩)
    refine ⟨h.1, h.2.trans (exp_le_one_iff.mpr ?_)⟩
    have := q.hb
    rw [neg_div]
    exact neg_nonpos.mpr (by positivity)
  have hmean : linSum (B.vertices b) w B.prob ≤ 2 * √(b:ℝ) := by
    have hc : 0 < √(B.C b:ℝ) := sqrt_pos_of_pos (Nat.cast_pos.mpr (B.C_pos b))
    have he : exp (-(q.α*b)/10) ≤ 1 := by
      have := q.hα
      rw [exp_le_one_iff, neg_div]
      exact neg_nonpos.mpr (by positivity)
    rw [heval]
    refine (sum_le_card_nsmul _ _ _ (fun y hy ↦ hsite.last _ (hmem y hy))).trans ?_
    rw [nsmul_eq_mul, mul_comm, div_mul_eq_mul_div, div_le_iff₀ hc]
    exact mul_le_mul_of_nonneg_left (hl.1.trans (mul_le_of_le_one_right hc.le he)) (by positivity)
  refine (μ.prob_mono ?_).trans (htail μ _ w _ hi hp hw hmean)
  rintro ω ⟨-, h⟩
  have heq : (T.filter fun y ↦ ω (k y) = true) = s ∩ B.chosen τ u ω b := by
    ext y
    simp only [T, survivors, k, mem_filter, mem_inter, mem_chosen, and_assoc]
    exact and_congr_right fun hy ↦ (and_iff_right (hs hy)).symm
  rw [heval]
  simpa only [draw, bit, sum_boole, heq] using h

/-- After fixing the coins outside block `b`, each target has a fixed pool.
Only the coins in this block are needed to test its light survivors. -/
theorem far_coins (q : Params) (t : ℕ) : ∀ᶠ b : ℕ in atTop,
    ∀ (B : Book), B.Valid q b → ∀ (b₀ : ℕ) (τ u : Table) (ν : Law (Key → Bool)),
      ν.Indep (B.vertices b) (Law.bern B.prob) →
      ν.prob (fun ω ↦ B.ready τ u ω q b₀ b t ∧ ¬poolGoal (B.chosen τ u ω) q b₀ b) ≤ 1/(b:ℝ)^3 := by
  filter_upwards [light_coins q t, sites q, targets_le, exp_error (by norm_num : (2:ℝ) < 5)]
    with b htail hs ht herr
  intro B hv b₀ τ u ν hν
  refine hν.resample_bound _ _ ?_
  intro ω₀ μ hμ
  let S (n : ℤ) := pool (B.chosen τ u ω₀) q b₀ b n
  let Q (n : ℤ) (ω : Key → Bool) := B.light q b t (B.survivors τ b (S n)) ∧
    q.ε*b < 2 * ((S n ∩ B.chosen τ u ω b).card : ℝ)
  refine (μ.union_bound _ Q ht (exp_pos _).le ?_ ?_).trans herr
  · rintro ω ⟨heq, hr, hbad⟩
    unfold poolGoal at hbad
    push Not at hbad
    obtain ⟨n, hn, h⟩ := hbad
    have he : ∀ a < b, B.chosen τ u ω a = B.chosen τ u ω₀ a :=
      fun _ ha ↦ earlier_coin ha heq τ u
    refine ⟨n, hn, ?_⟩
    unfold Q S
    rw [← pool_congr he, ← pool_count (B.fits τ u ω)]
    exact ⟨hr n hn, h⟩
  · intro n _
    exact htail B τ u (S n) μ (hs B hv) (filter_subset ..) hμ

end Erdos66.Book
