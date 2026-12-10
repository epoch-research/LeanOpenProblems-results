import Submission.Hash
import Submission.Erdos138Potential

/-!
# Noisy Boolean selection

Weight each bit by its probability of being retained or flipped. Two product potentials
then control the mass of each color and the number of flips, respectively.
-/

namespace Erdos138.Selection

private noncomputable def pickProb (p : ℝ) (t a : Bool) : ℝ :=
  if a = t then 1 - p else p

private noncomputable def flipFactor (p : ℝ) (t a : Bool) : ℝ :=
  if a ≠ t then p⁻¹ else 1

private noncomputable def massFactor (v : ℝ) (b a : Bool) : ℝ :=
  if a = b then Real.exp (-v) else 1

private lemma massFactor_nonneg (v : ℝ) (b a : Bool) : 0 ≤ massFactor v b a := by
  unfold massFactor
  split <;> positivity

-- A color with probability at least p contributes an exponential saving.
private lemma massFactor_mean (q : Bool → ℝ) (b : Bool) {p v : ℝ}
    (hp : 0 ≤ p) (hpb : p ≤ q b) (hq : ∑ a, q a = 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    (∑ a, q a * massFactor v b a) ≤ Real.exp (-(p / 2 * v)) := by
  have hexp : Real.exp (-v) ≤ 1 - v / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos v)]
    calc
      1 ≤ (1 - v / 2) * (v + 1) := by nlinarith [mul_nonneg hv (sub_nonneg.mpr hv1)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp v) (by linarith)
  calc
    _ = 1 - q b + q b * Real.exp (-v) := by
      rw [Fintype.sum_bool] at hq ⊢
      cases b <;> simp [massFactor] <;> linarith only [hq]
    _ ≤ 1 - q b + q b * (1 - v / 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp (hp.trans hpb))
    _ ≤ 1 - p / 2 * v := by nlinarith only [mul_le_mul_of_nonneg_right hpb hv]
    _ ≤ _ := Real.one_sub_le_exp_neg _

private lemma massRow_mean {X : Type*} (S : Finset X) (w : X → ℕ) (b : Bool)
    (q : X → Bool → ℝ) {p W M : ℝ} (hp : 0 ≤ p) (hM : 0 < M)
    (hpq : ∀ s a, p ≤ q s a) (hq : ∀ s, ∑ a, q s a = 1)
    (hw : ∀ s ∈ S, (w s : ℝ) ≤ M) (hmass : W ≤ ∑ s ∈ S, (w s : ℝ)) :
    Real.exp (p * W / 4 / M) * (∏ s ∈ S, ∑ a, q s a * massFactor (w s / M) b a) ≤
      Real.exp (-(p * W / 4 / M)) := by
  calc
    _ ≤ Real.exp (p * W / 4 / M) * ∏ s ∈ S, Real.exp (-(p / 2 * (w s / M))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Finset.prod_le_prod (fun s _ => Finset.sum_nonneg fun a _ =>
        mul_nonneg (hp.trans (hpq s a)) (massFactor_nonneg _ _ _))
      intro s hs
      exact massFactor_mean (q s) b hp (hpq s b) (hq s) (by positivity)
        ((div_le_one hM).2 (hw s hs))
    _ = Real.exp (p * W / 4 / M - p / 2 * ((∑ s ∈ S, (w s : ℝ)) / M)) := by
      rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_neg_distrib, ← Finset.mul_sum,
        ← Finset.sum_div, sub_eq_add_neg]
    _ ≤ Real.exp (p * W / 4 / M - p / 2 * (W / M)) := by
      apply Real.exp_le_exp.mpr
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        ((div_le_div_iff_of_pos_right hM).2 hmass) (by positivity)) _
    _ = _ := by congr 1; ring

private lemma massRow_of_lt_one {X : Type*} (S : Finset X) (w : X → ℕ) (c : X → Bool)
    (b : Bool) {T M : ℝ} (hM : 0 < M)
    (h : Real.exp (T / M) * (∏ s ∈ S, massFactor (w s / M) b (c s)) < 1) :
    T ≤ ∑ s ∈ S.filter (fun s => c s = b), (w s : ℝ) := by
  dsimp only [massFactor] at h
  rw [← Finset.prod_filter, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Real.exp_add, Real.exp_lt_one_iff, ← sub_eq_add_neg, sub_neg, div_lt_div_iff_of_pos_right hM] at h
  exact h.le

-- For a flip row the mean factor is 2 − p, independently of the base bit.
private lemma flipRow_mean {X : Type*} (S : Finset X) (base : X → Bool) {p : ℝ} {k : ℕ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hS : S.card ≤ k) :
    (∏ s ∈ S, ∑ a, pickProb p (base s) a * flipFactor p (base s) a) ≤ (2 : ℝ) ^ k := by
  have hbit (t : Bool) : (∑ a, pickProb p t a * flipFactor p t a) = 2 - p := by
    cases t <;> simp [pickProb, flipFactor, hp.ne'] <;> ring
  simp_rw [hbit, Finset.prod_const]
  exact (pow_le_pow_left₀ (by linarith : 0 ≤ 2 - p) (by linarith : 2 - p ≤ 2) _).trans
    (pow_le_pow_right₀ (by norm_num) hS)

private lemma flipRow_of_lt_one {X : Type*} (S : Finset X) (c base : X → Bool) {p : ℝ} {u : ℕ}
    (hp : 0 < p) (hp1 : p ≤ 1)
    (h : p ^ u * (∏ s ∈ S, flipFactor p (base s) (c s)) < 1) :
    (S.filter (fun s => c s ≠ base s)).card < u := by
  dsimp only [flipFactor] at h
  rw [← Finset.prod_filter, Finset.prod_const, inv_pow, ← div_eq_mul_inv,
    div_lt_one (pow_pos hp _)] at h
  exact lt_of_not_ge fun hge => h.not_ge (pow_le_pow_of_le_one hp.le hp1 hge)

/-- Choose a coloring with enough mass of both colors on every `A i` and fewer than `u`
changes from `base` on every `D j`. -/
theorem choose_noisy {I J X : Type*} [DecidableEq X]
    (E : Finset I) (A : I → Finset X) (w : I → X → ℕ)
    (L : Finset J) (D : J → Finset X) (base : X → Bool)
    (W M p : ℝ) (k u : ℕ) (hM : 0 < M) (hW : 0 ≤ W)
    (hp : 0 < p) (hp2 : p ≤ 1/2)
    (hw : ∀ i ∈ E, ∀ s ∈ A i, (w i s : ℝ) ≤ M)
    (hmass : ∀ i ∈ E, W ≤ ∑ s ∈ A i, (w i s : ℝ))
    (hD : ∀ j ∈ L, (D j).card ≤ k)
    (hsize : 2 * (E.card : ℝ) * Real.exp (-(p * W / (4*M))) +
      (L.card : ℝ) * (2:ℝ)^k * p^u < 1) :
    ∃ c : X → Bool,
      (∀ i ∈ E, ∀ b : Bool, p*W/4 ≤ ∑ s ∈ (A i).filter (fun s => c s = b), (w i s : ℝ)) ∧
      ∀ j ∈ L, ((D j).filter (fun s => c s ≠ base s)).card < u := by
  classical
  have hp1 : p ≤ 1 := by linarith
  let q (s : X) := pickProb p (base s)
  have hpq (s : X) (a : Bool) : p ≤ q s a := by
    dsimp only [q, pickProb]
    split <;> linarith only [hp2]
  have hqsum (s : X) : ∑ a, q s a = 1 := by
    cases hs : base s <;> simp [q, pickProb, hs]
  -- Each pair (i, b) asks for mass of color b; each j limits the number of flips.
  let pairs := E ×ˢ (Finset.univ : Finset Bool)
  let rows := pairs.disjSum L
  let support : (I × Bool) ⊕ J → Finset X := Sum.elim (fun r => A r.1) D
  let coeff : (I × Bool) ⊕ J → ℝ :=
    Sum.elim (fun _ => Real.exp (p * W / 4 / M)) (fun _ => p ^ u)
  let z : (I × Bool) ⊕ J → X → Bool → ℝ :=
    Sum.elim (fun r s a => massFactor (w r.1 s / M) r.2 a)
      (fun _ s a => flipFactor p (base s) a)
  have hsmall : (∑ r ∈ rows, coeff r * ∏ s ∈ support r, ∑ a, q s a * z r s a) < 1 := by
    dsimp only [rows]
    rw [Finset.sum_disjSum]
    calc
      _ ≤ (∑ _ ∈ pairs, Real.exp (-(p * W / 4 / M))) + ∑ _ ∈ L, p ^ u * (2 : ℝ) ^ k := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro r hr
          have hi : r.1 ∈ E := (Finset.mem_product.mp hr).1
          exact massRow_mean (A r.1) (w r.1) r.2 q hp.le hM hpq hqsum (hw _ hi) (hmass _ hi)
        · exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (flipRow_mean (D j) base hp hp1 (hD j hj)) (pow_nonneg hp.le u)
      _ = 2 * (E.card : ℝ) * Real.exp (-(p * W / (4 * M))) +
          (L.card : ℝ) * (2 : ℝ) ^ k * p ^ u := by simp [pairs, div_div]; ring
      _ < 1 := hsize
  obtain ⟨c, hc⟩ := potential_choice rows support q coeff z (fun s a => hp.le.trans (hpq s a))
    hqsum (by
      rintro (r | j) _
      · exact zero_le_one.trans (Real.one_le_exp
          (div_nonneg (div_nonneg (mul_nonneg hp.le hW) (by norm_num)) hM.le))
      · exact pow_nonneg hp.le _)
    (by
      rintro (r | j) _ s _ a
      · exact massFactor_nonneg _ _ _
      · change 0 ≤ if a ≠ base s then p⁻¹ else 1
        split <;> positivity) hsmall
  refine ⟨c, ?_, ?_⟩
  · intro i hi b
    exact massRow_of_lt_one (A i) (w i) c b hM
      (hc (.inl (i, b)) (by simpa [rows, pairs] using hi))
  · intro j hj
    exact flipRow_of_lt_one (D j) c base hp hp1 (hc (.inr j) (by simpa [rows] using hj))

end Erdos138.Selection
