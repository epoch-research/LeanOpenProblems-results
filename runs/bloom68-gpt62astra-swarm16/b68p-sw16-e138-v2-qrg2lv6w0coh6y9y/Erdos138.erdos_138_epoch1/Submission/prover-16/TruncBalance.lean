import FormalConjecturesUtil

/-! A weighted, truncated balancing lemma for a finite word family. -/

namespace Erdos138.TruncBalance

open Finset Real

private theorem exp_neg_le_linear {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    Real.exp (-u) ≤ 1 - u / 2 := by
  apply (le_of_mul_le_mul_right _ (show 0 < 1 + u by linarith))
  calc
    Real.exp (-u) * (1 + u) ≤ Real.exp (-u) * Real.exp u :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; simp
    _ ≤ (1 - u / 2) * (1 + u) := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- The sum of a weighted Bernoulli lower-tail potential over the uniform sample space. -/
theorem mgf_le (c : Fin 2) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a ∧ w a ≤ 1) :
    ∑ b : α → Fin 2, Real.exp (-(∑ a, if b a = c then w a else 0)) ≤
      (Fintype.card (α → Fin 2) : ℝ) * Real.exp (-(∑ a, w a) / 4) := by
  classical
  let g (a : α) (j : Fin 2) := Real.exp (-(if j = c then w a else 0))
  have step (a : α) : ∑ j, g a j ≤ 2 * Real.exp (- w a / 4) := by
    have he1 := exp_neg_le_linear (hw a).1 (hw a).2
    have he2 := Real.one_sub_le_exp_neg (w a / 4)
    rw [neg_div] at *
    rw [Fin.sum_univ_two]
    fin_cases c <;> simp [g] <;> linarith
  calc
    _ = ∑ b : α → Fin 2, ∏ a, g a (b a) := by
      apply Finset.sum_congr rfl; intro b _
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ = ∏ a, ∑ j, g a j := (Fintype.prod_sum g).symm
    _ ≤ ∏ a, (2 * Real.exp (- w a / 4)) := Finset.prod_le_prod
      (fun a _ => Finset.sum_nonneg (fun j _ => Real.exp_nonneg _)) (fun a _ => step a)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      simp [← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- Simultaneous balancing of a family of fractional histograms with bin height at most 1.
The sufficient budget is the number of words times two times the Chernoff error. -/
theorem exists_balance (F : Finset ι) (w : ι → α → ℝ) (R : ℝ)
    (hw : ∀ i ∈ F, ∀ a, 0 ≤ w i a ∧ w i a ≤ 1)
    (hn : 2 * (F.card : ℝ) * Real.exp (-R / 80) < 1) :
    ∃ b : α → Fin 2, ∀ i ∈ F, R / 4 ≤ ∑ a, w i a → ∀ c : Fin 2,
      R / 20 ≤ ∑ a, if b a = c then w i a else 0 := by
  classical
  let T := F.filter fun i => R / 4 ≤ ∑ a, w i a
  let pot (i : ι) (c : Fin 2) (b : α → Fin 2) :=
    Real.exp (R / 20 - ∑ a, if b a = c then w i a else 0)
  let sz := (Fintype.card (α → Fin 2) : ℝ)
  have hsz : 0 < sz := by dsimp [sz]; positivity
  have hpot (i) (hi : i ∈ T) (c) : ∑ b, pot i c b ≤ sz * Real.exp (-R / 80) := by
    obtain ⟨hiF,hiS⟩ := Finset.mem_filter.mp hi
    calc
      _ = Real.exp (R/20) * ∑ b : α → Fin 2, Real.exp (-(∑ a, if b a = c then w i a else 0)) := by
        simp [pot, Finset.mul_sum, sub_eq_add_neg, Real.exp_add]
      _ ≤ Real.exp (R/20) * (sz * Real.exp (-(∑ a, w i a)/4)) :=
        mul_le_mul_of_nonneg_left (mgf_le c _ (hw i hiF)) (Real.exp_nonneg _)
      _ = sz * Real.exp (R/20 - (∑ a, w i a)/4) := by rw [Real.exp_sub, neg_div, Real.exp_neg]; ring
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ hsz.le; exact Real.exp_le_exp.mpr (by linarith)
  have htotal : (∑ b : α → Fin 2, ∑ i ∈ T, ∑ c, pot i c b) < ∑ _b : α → Fin 2, (1 : ℝ) := calc
    _ = ∑ i ∈ T, ∑ c, ∑ b, pot i c b := by rw [Finset.sum_comm]; congr 1; funext i; rw [Finset.sum_comm]
    _ ≤ ∑ i ∈ T, ∑ _c : Fin 2, sz * Real.exp (-R / 80) := Finset.sum_le_sum
      (fun i hi => Finset.sum_le_sum fun c _ => hpot i hi c)
    _ = (2 * (T.card : ℝ) * Real.exp (-R / 80)) * sz := by simp; ring
    _ ≤ (2 * (F.card : ℝ) * Real.exp (-R / 80)) * sz := by
      gcongr; exact Finset.filter_subset .. 
    _ < _ := by simpa [sz] using mul_lt_mul_of_pos_right hn hsz
  obtain ⟨b, _, hb⟩ := Finset.exists_lt_of_sum_lt htotal
  refine ⟨b, fun i hi hr c => ?_⟩
  have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hi,hr⟩
  have hleh : pot i c b ≤ ∑ c', pot i c' b := Finset.single_le_sum (f := fun j => pot i j b)
    (fun z _ => Real.exp_nonneg _) (Finset.mem_univ c)
  have hleh' : (∑ c', pot i c' b) ≤ ∑ i' ∈ T, ∑ c', pot i' c' b := Finset.single_le_sum (f := fun j => ∑ c', pot j c' b)
    (fun z _ => Finset.sum_nonneg (fun c _ => Real.exp_nonneg _)) hiT
  have he : Real.exp (R / 20 - ∑ a, if b a = c then w i a else 0) < 1 :=
    (hleh.trans hleh').trans_lt hb
  linarith [Real.exp_lt_one_iff.mp he]

/-- Binary row coloring for all words of a family whose capped histogram has large total mass. -/
theorem exists_trunc_word {k : ℕ} (F : Finset (Fin k → α)) (R : ℝ) (hk : 0 < k)
    (hR : 0 < R) (hn : 2 * (F.card : ℝ) * Real.exp (-R/80) < 1) :
    ∃ b : α → Fin 2, ∀ f ∈ F,
      (k : ℝ)/4 ≤ ∑ a, min (((univ.filter (f · = a)).card : ℕ) : ℝ) (k / R) →
      ∀ c : Fin 2, (k : ℝ)/20 ≤ ∑ a ∈ univ.filter (b · = c),
        min (((univ.filter (f · = a)).card : ℕ) : ℝ) (k / R) := by
  classical
  let m (f : Fin k → α) (a : α) : ℝ := min (((univ.filter (f · = a)).card : ℕ) : ℝ) (k / R)
  let t : ℝ := R / k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht : 0 < t := div_pos hR hk'
  have htK : (k : ℝ) * t = R := by dsimp [t]; field_simp
  have htCap : ((k : ℝ)/R) * t = 1 := by dsimp [t]; field_simp
  have hw (f : Fin k → α) (a : α) : 0 ≤ m f a * t ∧ m f a * t ≤ 1 := by
    refine ⟨mul_nonneg (le_min (Nat.cast_nonneg _) (div_nonneg hk'.le hR.le)) ht.le, ?_⟩
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) ht.le).trans_eq htCap
  obtain ⟨b,hb⟩ := exists_balance F (fun f a => m f a * t) R (fun f _ => hw f) hn
  refine ⟨b, fun f hf hs c => ?_⟩
  change (k : ℝ)/4 ≤ ∑ a, m f a at hs
  have hs' : R / 4 ≤ ∑ a, m f a * t := by
    rw [← sum_mul]; linarith [mul_le_mul_of_nonneg_right hs ht.le, htK]
  have hb' := hb f hf hs' c
  rw [← Finset.sum_filter, ← Finset.sum_mul] at hb'
  apply (le_of_mul_le_mul_right _ ht)
  change (k : ℝ)/20 * t ≤ (∑ a ∈ univ.filter (b · = c), m f a) * t
  linarith [htK]

end Erdos138.TruncBalance
