import FormalConjecturesUtil

/-!
# A finite probabilistic mixing lemma

The probability space is the set of all Boolean colorings, with independent
coordinate flips of probability `p`. We use finite weighted sums throughout.
-/

namespace AP138

open Finset

section Mixer

variable {X : Type*} [Fintype X]

/-- Weight of a single output bit `d` when the original bit is `b`. -/
private noncomputable def bitWt (p : ℝ) (b d : Bool) : ℝ :=
  if d = b then 1 - p else p

private lemma bitWt_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (b d : Bool) :
    0 ≤ bitWt p b d := by
  unfold bitWt
  split <;> linarith

private lemma sum_bitWt (p : ℝ) (b : Bool) : ∑ d, bitWt p b d = 1 := by
  cases b <;> simp [bitWt]

/-- Expectation under the independent flips of the initial coloring `b`. -/
private noncomputable def mixAvg (b : X → Bool) (p : ℝ) (f : (X → Bool) → ℝ) : ℝ := by
  classical exact ∑ g : X → Bool, (∏ x, bitWt p (b x) (g x)) * f g

private lemma mixAvg_prod (b : X → Bool) (p : ℝ) (f : X → Bool → ℝ) :
    mixAvg b p (fun g ↦ ∏ x, f x (g x)) = ∏ x, ∑ d, bitWt p (b x) d * f x d := by
  classical
  unfold mixAvg
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun x d ↦ bitWt p (b x) d * f x d)).symm

/-- Independence, in the form of a factorization for functions on a given set. -/
private lemma mixAvg_prod_on (b : X → Bool) (p : ℝ) (s : Finset X) (f : X → Bool → ℝ) :
    mixAvg b p (fun g ↦ ∏ x ∈ s, f x (g x)) = ∏ x ∈ s, ∑ d, bitWt p (b x) d * f x d := by
  classical
  calc
    _ = mixAvg b p (fun g ↦ ∏ x, if x ∈ s then f x (g x) else 1) := by simp
    _ = ∏ x, ∑ d, bitWt p (b x) d * (if x ∈ s then f x d else 1) :=
      mixAvg_prod b p (fun x d ↦ if x ∈ s then f x d else 1)
    _ = ∏ x, if x ∈ s then ∑ d, bitWt p (b x) d * f x d else 1 := by
      apply Finset.prod_congr rfl
      intro x _
      by_cases hx : x ∈ s
      · simp only [if_pos hx]
      · simp only [if_neg hx, mul_one, sum_bitWt]
    _ = _ := by simp

private lemma mixAvg_one (b : X → Bool) (p : ℝ) : mixAvg b p (fun _ ↦ 1) = 1 := by
  simpa using mixAvg_prod_on b p ∅ (fun _ _ ↦ (1 : ℝ))

private lemma mixAvg_mono (b : X → Bool) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f h : (X → Bool) → ℝ} (hfh : ∀ g, f g ≤ h g) : mixAvg b p f ≤ mixAvg b p h := by
  classical
  apply Finset.sum_le_sum
  intro g _
  exact mul_le_mul_of_nonneg_left (hfh g) (Finset.prod_nonneg fun _ _ ↦ bitWt_nonneg hp hp' _ _)

private lemma mixAvg_const_mul (b : X → Bool) (p a : ℝ) (f : (X → Bool) → ℝ) :
    mixAvg b p (fun g ↦ a * f g) = a * mixAvg b p f := by
  classical
  simp only [mixAvg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  ring

private noncomputable def mixPr (b : X → Bool) (p : ℝ) (E : (X → Bool) → Prop) : ℝ := by
  classical exact mixAvg b p (fun g ↦ if E g then 1 else 0)

private lemma mixPr_mono (b : X → Bool) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {E F : (X → Bool) → Prop} (hEF : ∀ g, E g → F g) : mixPr b p E ≤ mixPr b p F := by
  classical
  apply mixAvg_mono b hp hp'
  intro g
  by_cases he : E g
  · simp [he, hEF g he]
  · simp [he]; split <;> norm_num

private lemma mixPr_or (b : X → Bool) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (E F : (X → Bool) → Prop) :
    mixPr b p (fun g ↦ E g ∨ F g) ≤ mixPr b p E + mixPr b p F := by
  classical
  unfold mixPr mixAvg
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ ↦ bitWt_nonneg hp hp' _ _)
  by_cases he : E g <;> by_cases hf : F g <;> norm_num [he, hf]

/-- The finite union bound; no independence of the failure events is assumed. -/
private lemma mixPr_union {ι : Type*} (b : X → Bool) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Finset ι) (E : ι → (X → Bool) → Prop) :
    mixPr b p (fun g ↦ ∃ i ∈ S, E i g) ≤ ∑ i ∈ S, mixPr b p (E i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mixPr, mixAvg]
  | insert i S hi ih =>
    simp only [Finset.exists_mem_insert, Finset.sum_insert hi]
    exact (mixPr_or b hp hp' _ _).trans (add_le_add le_rfl ih)

/-- An exponential tilt: pay `exp (-1/2)` for a hit of the target color. -/
private noncomputable def bitTilt (c d : Bool) : ℝ :=
  if d = c then Real.exp (-(1 / 2 : ℝ)) else 1

private lemma bitTilt_nonneg (c d : Bool) : 0 ≤ bitTilt c d := by
  unfold bitTilt
  split <;> positivity

omit [Fintype X] in
private lemma prod_bitTilt (s : Finset X) (c : Bool) (g : X → Bool) :
    ∏ x ∈ s, bitTilt c (g x) = Real.exp (-((s.filter fun x ↦ g x = c).card : ℝ) / 2) := by
  classical
  calc
    _ = ∏ _x ∈ s.filter (fun x ↦ g x = c), Real.exp (-(1 / 2 : ℝ)) := by
      rw [Finset.prod_filter]; rfl
    _ = _ := by rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring

/-- Each coordinate hits either target color with probability at least `p`.
Since `exp (-1/2) ≤ 2/3`, its tilted mean is at most `1 - p/3`. -/
private lemma bitTilt_mean_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (b c : Bool) :
    ∑ d, bitWt p b d * bitTilt c d ≤ Real.exp (-(p / 3)) := by
  have he : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hc : p ≤ bitWt p b c := by unfold bitWt; split <;> linarith
  calc
    _ = 1 - bitWt p b c + bitWt p b c * Real.exp (-(1 / 2 : ℝ)) := by
      cases b <;> cases c <;> simp [bitWt, bitTilt] <;> ring
    _ ≤ 1 - bitWt p b c + bitWt p b c * (2 / 3) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left he (hp.trans hc))
    _ ≤ 1 - p / 3 := by linarith
    _ ≤ _ := Real.one_sub_le_exp_neg _

private lemma mixPr_few {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (b : X → Bool) (s : Finset X) (c : Bool) :
    mixPr b p (fun g ↦ ((s.filter fun x ↦ g x = c).card : ℝ) < (s.card : ℝ) * p / 2) ≤
      Real.exp (-(s.card : ℝ) * p / 12) := by
  classical
  have hp1 : p ≤ 1 := by linarith
  have hm : mixAvg b p (fun g ↦ ∏ x ∈ s, bitTilt c (g x)) ≤ Real.exp (-(s.card : ℝ) * p / 3) := calc
    _ = ∏ x ∈ s, ∑ d, bitWt p (b x) d * bitTilt c d := mixAvg_prod_on b p s (fun _ ↦ bitTilt c)
    _ ≤ ∏ _x ∈ s, Real.exp (-(p / 3)) := by
      apply Finset.prod_le_prod
      · intro x _
        exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (bitWt_nonneg hp hp1 _ _) (bitTilt_nonneg _ _)
      · exact fun x _ ↦ bitTilt_mean_le hp hp' (b x) c
    _ = _ := by rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
  -- On the failure event the scaled product of tilts is at least one.
  calc
    _ ≤ mixAvg b p (fun g ↦ Real.exp ((s.card : ℝ) * p / 4) * ∏ x ∈ s, bitTilt c (g x)) := by
      apply mixAvg_mono b hp hp1
      intro g
      rw [prod_bitTilt, ← Real.exp_add]
      split_ifs with h
      · exact Real.one_le_exp (by linarith)
      · exact Real.exp_nonneg _
    _ = _ := mixAvg_const_mul b p _ _
    _ ≤ Real.exp ((s.card : ℝ) * p / 4) * Real.exp (-(s.card : ℝ) * p / 3) :=
      mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private lemma mixPr_few_of_card (b : X → Bool) (u L : ℕ) (hu : 2 ≤ u)
    (s : Finset X) (hs : L ≤ s.card) (c : Bool) :
    mixPr b (1 / (u : ℝ)) (fun g ↦ ((s.filter fun x ↦ g x = c).card : ℝ) < s.card / (2 * (u : ℝ))) ≤
      Real.exp (-(L : ℝ) / (8 * (u : ℝ)^2)) := by
  have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hu0 : (0 : ℝ) < u := by linarith
  have hp := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) huR
  rw [show (s.card : ℝ) / (2 * (u : ℝ)) = s.card * (1 / (u : ℝ)) / 2 by ring]
  refine (mixPr_few (by positivity) hp b s c).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ -(s.card : ℝ) / (8 * (u : ℝ)^2) := by
      field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sub_nonneg.mpr huR)]
    _ ≤ _ := div_le_div_of_nonneg_right (neg_le_neg (by exact_mod_cast hs)) (by positivity)

/-- A fixed set `t` consists entirely of flips with probability `p ^ t.card`. -/
private lemma mixPr_all_flip (b : X → Bool) (p : ℝ) (t : Finset X) :
    mixPr b p (fun g ↦ ∀ x ∈ t, g x ≠ b x) = p ^ t.card := by
  classical
  let f (x : X) (d : Bool) : ℝ := if d ≠ b x then 1 else 0
  calc
    _ = mixAvg b p (fun g ↦ ∏ x ∈ t, f x (g x)) := by
      simp only [mixPr, f, Finset.prod_boole]
      congr 1; funext g
      by_cases h : ∀ x ∈ t, g x ≠ b x <;> simp [h]
    _ = ∏ x ∈ t, ∑ d, bitWt p (b x) d * f x d := mixAvg_prod_on b p t f
    _ = ∏ _x ∈ t, p := by
      apply Finset.prod_congr rfl
      intro x _
      cases h : b x <;> simp [f, bitWt, h]
    _ = _ := Finset.prod_const p

private lemma mixPr_many_flips (b : X → Bool) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Finset X) (K r : ℕ) (hs : s.card ≤ K) :
    mixPr b p (fun g ↦ r ≤ (s.filter fun x ↦ g x ≠ b x).card) ≤ (2 : ℝ) ^ K * p ^ r := by
  classical
  calc
    _ ≤ mixPr b p (fun g ↦ ∃ t ∈ s.powersetCard r, ∀ x ∈ t, g x ≠ b x) := by
      apply mixPr_mono b hp hp'
      intro g hg
      obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hg
      exact ⟨t, Finset.mem_powersetCard.mpr ⟨ht.trans (s.filter_subset _), htc⟩,
        fun x hx ↦ (Finset.mem_filter.mp (ht hx)).2⟩
    _ ≤ ∑ t ∈ s.powersetCard r, mixPr b p (fun g ↦ ∀ x ∈ t, g x ≠ b x) := mixPr_union b hp hp' _ _
    _ = ∑ _t ∈ s.powersetCard r, p ^ r := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [mixPr_all_flip, (Finset.mem_powersetCard.mp ht).2]
    _ = (s.card.choose r : ℝ) * p ^ r := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
      calc
        _ ≤ (2 : ℝ)^s.card := by exact_mod_cast Nat.choose_le_two_pow s.card r
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hs

end Mixer

/-- Simultaneously mix both colors on all sets of `A` and change fewer than `r`
coordinates on each set of `B`. -/
theorem exists_mixer {X : Type*} [Fintype X] (b : X → Bool) (u L K r : ℕ) (hu : 2 ≤ u)
    (A B : Finset (Finset X))
    (hA : ∀ s ∈ A, L ≤ s.card) (hB : ∀ s ∈ B, s.card ≤ K)
    (hsmall : 2 * (A.card : ℝ) * Real.exp (-(L : ℝ) / (8 * (u : ℝ)^2)) +
      (B.card : ℝ) * (2 : ℝ)^K * (1 / (u : ℝ))^r < 1) :
    ∃ g : X → Bool, (∀ s ∈ A, ∀ c : Bool, (s.card : ℝ) / (2 * (u : ℝ)) ≤
      ((s.filter (fun x ↦ g x = c)).card : ℝ)) ∧
      (∀ s ∈ B, (s.filter (fun x ↦ g x ≠ b x)).card < r) := by
  classical
  let p : ℝ := 1 / (u : ℝ)
  have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp' : p ≤ 1 := by
    dsimp [p]
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < u)).2
    linarith
  let few (s : Finset X) (c : Bool) (g : X → Bool) : Prop :=
    ((s.filter fun x ↦ g x = c).card : ℝ) < s.card / (2 * (u : ℝ))
  let many (s : Finset X) (g : X → Bool) : Prop := r ≤ (s.filter fun x ↦ g x ≠ b x).card
  let EA (g : X → Bool) : Prop := ∃ s ∈ A, ∃ c, few s c g
  let EB (g : X → Bool) : Prop := ∃ s ∈ B, many s g
  let q := Real.exp (-(L : ℝ) / (8 * (u : ℝ)^2))
  have hcolors (s : Finset X) (hs : s ∈ A) :
      mixPr b p (fun g ↦ ∃ c, few s c g) ≤ 2 * q := calc
    _ = mixPr b p (fun g ↦ ∃ c ∈ (Finset.univ : Finset Bool), few s c g) := by simp
    _ ≤ ∑ c : Bool, mixPr b p (few s c) := mixPr_union b hp hp' _ _
    _ ≤ ∑ _c : Bool, q := Finset.sum_le_sum fun c _ ↦ mixPr_few_of_card b u L hu s (hA s hs) c
    _ = _ := by simp [two_mul]
  have ha : mixPr b p EA ≤ 2 * (A.card : ℝ) * q := calc
    _ ≤ ∑ s ∈ A, mixPr b p (fun g ↦ ∃ c, few s c g) := mixPr_union b hp hp' A _
    _ ≤ ∑ _s ∈ A, 2 * q := Finset.sum_le_sum hcolors
    _ = _ := by simp [nsmul_eq_mul]; ring
  have hb : mixPr b p EB ≤ (B.card : ℝ) * (2 : ℝ)^K * p^r := calc
    _ ≤ ∑ s ∈ B, mixPr b p (many s) := mixPr_union b hp hp' B many
    _ ≤ ∑ _s ∈ B, (2 : ℝ)^K * p^r :=
      Finset.sum_le_sum fun s hs ↦ mixPr_many_flips b hp hp' s K r (hB s hs)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  by_contra h
  have hcover (g : X → Bool) : EA g ∨ EB g := by
    by_contra hn
    apply h
    refine ⟨g, ?_, ?_⟩
    · intro s hs c
      exact le_of_not_gt (fun hlt ↦ hn (Or.inl ⟨s, hs, c, hlt⟩))
    · intro s hs
      exact lt_of_not_ge (fun hle ↦ hn (Or.inr ⟨s, hs, hle⟩))
  apply (not_le_of_gt hsmall)
  calc
    1 = mixPr b p (fun g ↦ EA g ∨ EB g) := by simp [mixPr, hcover, mixAvg_one]
    _ ≤ mixPr b p EA + mixPr b p EB := mixPr_or b hp hp' EA EB
    _ ≤ _ := add_le_add ha hb

end AP138
