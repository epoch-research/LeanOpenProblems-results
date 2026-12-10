import Submission.Sparse
import Submission.BipCost

/-!
# Telescoping the sparse and dense reductions

Use the binary logarithm of the *cube* of the vertex count: shrinking by
`3/4` then drops at least one whole scale. At scale `j` the price per vertex
is proportional to `4 - 72/j`. This price is bounded, but its increase from
one scale to the next absorbs the sparse reduction's duplicated vertices.
-/

namespace EG184

private def scale (m : ℕ) : ℕ := max 24 ((m^3).log2 + 1)

private theorem log2_mono : Monotone Nat.log2 := by
  intro a b hab
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hab

private theorem scale_mono : Monotone scale := by
  intro a b hab
  exact max_le_max_left _ (Nat.add_le_add_right (log2_mono (Nat.pow_le_pow_left hab 3)) 1)

/-- The clamp does not prevent a scale drop when the parent has at least
`256` vertices. The parent scale is at most three times the sparse logarithm. -/
private theorem scale_step {m : ℕ} (hm : 256 ≤ m) :
    scale (3*m/4) + 1 ≤ scale m ∧ scale m ≤ 3*(m.log2+1) := by
  let n := 3*m/4
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hm' : m ≠ 0 := by omega
  have hlarge : 24 ≤ (m^3).log2 :=
    (Nat.le_log2 (pow_ne_zero _ hm')).mpr (Nat.pow_le_pow_left hm 3)
  have hdrop : (n^3).log2 + 1 ≤ (m^3).log2 := by
    rw [← Nat.log2_two_mul (pow_ne_zero _ hn)]
    apply log2_mono
    have h := Nat.pow_le_pow_left (show 4*n ≤ 3*m by dsimp [n]; omega) 3
    norm_num only [mul_pow, Nat.reducePow] at h
    omega
  have hupper : (m^3).log2 < 3*(m.log2+1) := by
    apply (Nat.log2_lt (pow_ne_zero _ hm')).mpr
    rw [Nat.mul_comm 3, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
  change scale n + 1 ≤ scale m ∧ _
  unfold scale
  omega

private def weight (m : ℕ) : ℚ := 4 - 72 / scale m

private theorem scale_low (m : ℕ) : (24 : ℚ) ≤ scale m := by
  exact_mod_cast (le_max_left .. : 24 ≤ scale m)

private theorem one_le_weight (m : ℕ) : 1 ≤ weight m := by
  have h := scale_low m
  have : 72 / (scale m : ℚ) ≤ 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  unfold weight
  linarith

private theorem weight_le_four (m : ℕ) : weight m ≤ 4 := sub_le_self _ (by positivity)

private theorem weight_mono : Monotone weight := by
  intro a b hab
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith [scale_low a])
    (by exact_mod_cast scale_mono hab)

private theorem weight_step {m : ℕ} (hm : 256 ≤ m) :
    weight (3*m/4) * (1 + 2 / ((m.log2+1 : ℕ) : ℚ)^2) ≤ weight m := by
  let n := 3*m/4
  let a : ℚ := scale n
  let b : ℚ := scale m
  let l : ℚ := (m.log2+1 : ℕ)
  obtain ⟨hd, hu⟩ := scale_step hm
  have hgap : a + 1 ≤ b := by dsimp only [a, b, n]; exact_mod_cast hd
  have hub : b ≤ 3*l := by dsimp only [b, l]; exact_mod_cast hu
  have ha : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℚ) < 24) (scale_low n)
  have hb : 0 < b := by linarith
  have hl : 0 < l := by dsimp [l]; positivity
  have hprod : a*b ≤ (3*l)^2 := calc
    a*b ≤ b*b := mul_le_mul_of_nonneg_right (by linarith) hb.le
    _ = b^2 := (sq b).symm
    _ ≤ (3*l)^2 := by gcongr
  have hfrac : 8/l^2 ≤ 72/(a*b) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [hprod])
  have hdiff : 72/(a*b) ≤ 72/a - 72/b := by
    field_simp
    linarith only [hgap]
  have hincr : weight n + 8/l^2 ≤ weight m := by
    change 4 - 72/a + 8/l^2 ≤ 4 - 72/b
    linarith only [hfrac, hdiff]
  calc
    weight n * (1 + 2/l^2) = weight n + weight n * (2/l^2) := by ring
    _ ≤ weight n + 4 * (2/l^2) := by gcongr; exact weight_le_four n
    _ = weight n + 8/l^2 := by ring
    _ ≤ _ := hincr

private def price (B m : ℕ) : ℚ := B * weight m

private theorem base_le_price (B m : ℕ) : (B : ℚ) ≤ price B m :=
  le_mul_of_one_le_right (Nat.cast_nonneg B) (one_le_weight m)

private theorem price_mono (B : ℕ) : Monotone (price B) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (weight_mono h) (Nat.cast_nonneg B)

/-- Charge both children and the paid pieces at the largest child's price,
then use the increase in price to cover the excess in the joint budget. -/
private theorem sparse_budget {B m a b k : ℕ} (hB : 1 ≤ B) (hm : 256 ≤ m)
    (ha : a ≤ 3*m/4) (hb : b ≤ 3*m/4) (hk : k+a+b ≤ m + 2*m/(m.log2+1)^2) :
    (k : ℚ) + price B a * a + price B b * b ≤ price B m * m := by
  let n := 3*m/4
  let l : ℚ := (m.log2+1 : ℕ)
  have hp : 1 ≤ price B n := (show (1 : ℚ) ≤ B by exact_mod_cast hB).trans (base_le_price ..)
  have hsum : (k : ℚ) + a + b ≤ (1 + 2/l^2)*m := calc
    (k : ℚ) + a + b ≤ m + ((2*m/(m.log2+1)^2 : ℕ) : ℚ) := by exact_mod_cast hk
    _ ≤ (m : ℚ) + (2*m)/l^2 := by
      apply add_le_add_right
      dsimp only [l]
      rw [← Nat.cast_pow]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        (Nat.cast_div_le (α := ℚ) (m := 2*m) (n := (m.log2+1)^2))
    _ = _ := by ring
  have hstep : price B n * (1 + 2/l^2) ≤ price B m := by
    unfold price
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (weight_step hm) (Nat.cast_nonneg _)
  calc
    (k : ℚ) + price B a * a + price B b * b ≤ price B n * k + price B n * a + price B n * b :=
      add_le_add (add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) hp)
        (mul_le_mul_of_nonneg_right (price_mono B ha) (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_right (price_mono B hb) (Nat.cast_nonneg _))
    _ = price B n * ((k : ℚ) + a + b) := by ring
    _ ≤ price B n * ((1 + 2/l^2)*m) := mul_le_mul_of_nonneg_left hsum (zero_le_one.trans hp)
    _ = (price B n * (1 + 2/l^2))*m := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)

/-- A dense step pays for the lost vertices at the base price or less. -/
private theorem dense_budget {B C m n : ℕ} (hc : C ≤ B) (hn : n ≤ m) :
    price B n * n + ((C*(m-n) : ℕ) : ℚ) ≤ price B m * m := by
  have hp := (show (C : ℚ) ≤ B by exact_mod_cast hc).trans (base_le_price B m)
  rw [Nat.cast_mul]
  calc
    _ ≤ price B m * n + price B m * ((m-n : ℕ) : ℚ) :=
      add_le_add (mul_le_mul_of_nonneg_right (price_mono B hn) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
    _ = _ := by rw [Nat.cast_sub hn]; ring

/-- Compare integral witnesses in `ℚ`, rather than rounding a rational price
at every node of the induction. -/
private noncomputable def leastCost {S : Finset ℕ} {F : Finset Edge} (hv : Valid S F) : ℕ := by
  classical exact Nat.find (p := Cost F.val) ⟨_, cost_by_edges hv⟩

private theorem leastCost_spec {S : Finset ℕ} {F : Finset Edge} (hv : Valid S F) :
    Cost F.val (leastCost hv) := by
  classical exact Nat.find_spec _

private theorem leastCost_le {S : Finset ℕ} {F : Finset Edge} (hv : Valid S F) {k : ℕ}
    (h : Cost F.val k) : leastCost hv ≤ k := by
  classical exact Nat.find_min' _ h

/-- A dense one-child reduction with cost proportional to the vertex drop,
together with `sparse_reduction`, gives a uniform linear cost bound. -/
theorem uniform_of_dense_reduction
    (dense : ∃ M C : ℕ, ∀ {S : Finset ℕ} {F : Finset Edge},
      M ≤ S.card → Valid S F → S.card^2 / (S.card.log2+1)^4 < F.card →
      ∃ (S' : Finset ℕ) (F' : Finset Edge), Valid S' F' ∧ S'.card < S.card ∧
        (∀ k, Cost F'.val k → Cost F.val (k + C*(S.card-S'.card)))) :
    ∃ C : ℕ, ∀ (S : Finset ℕ) (F : Finset Edge), Valid S F → Cost F.val (C*S.card) := by
  obtain ⟨M, C, reduce⟩ := dense
  let B := max 256 (max M C)
  have hcut : 256 ≤ B := le_max_left ..
  have hM : M ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hC : C ≤ B := (le_max_right ..).trans (le_max_right ..)
  have bound (S : Finset ℕ) (F : Finset Edge) (hv : Valid S F) :
      (leastCost hv : ℚ) ≤ price B S.card * S.card := by
    induction S using (measure (fun T : Finset ℕ => T.card)).wf.induction generalizing F with
    | _ S ih =>
      by_cases small : S.card ≤ B
      · have low : leastCost hv ≤ B*S.card := calc
          _ ≤ F.card := leastCost_le hv (cost_by_edges hv)
          _ ≤ S.card^2 := card_edges_le_sq hv
          _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ small
        exact (show (leastCost hv : ℚ) ≤ (B : ℚ)*S.card by exact_mod_cast low).trans
          (mul_le_mul_of_nonneg_right (base_le_price ..) (Nat.cast_nonneg _))
      have hm : 256 ≤ S.card := by omega
      by_cases sparse : F.card ≤ S.card^2 / (S.card.log2+1)^4
      · obtain ⟨S₁,F₁,S₂,F₂,k,hv₁,hv₂,h₁,h₂,joint,lift⟩ := sparse_reduction hm hv sparse
        have shrink : 3*S.card/4 < S.card := by omega
        have ih₁ := ih S₁ (h₁.trans_lt shrink) F₁ hv₁
        have ih₂ := ih S₂ (h₂.trans_lt shrink) F₂ hv₂
        have hc := leastCost_le hv (lift _ _ (leastCost_spec hv₁) (leastCost_spec hv₂))
        calc
          (leastCost hv : ℚ) ≤ (k : ℚ) + leastCost hv₁ + leastCost hv₂ := by exact_mod_cast hc
          _ ≤ (k : ℚ) + price B S₁.card * S₁.card + price B S₂.card * S₂.card :=
            add_le_add (add_le_add_right ih₁ _) ih₂
          _ ≤ _ := sparse_budget (by omega) hm h₁ h₂ joint
      · obtain ⟨S',F',hv',hlt,lift⟩ := reduce (by omega) hv (lt_of_not_ge sparse)
        have ih' := ih S' hlt F' hv'
        have hc := leastCost_le hv (lift _ (leastCost_spec hv'))
        calc
          (leastCost hv : ℚ) ≤ (leastCost hv' : ℚ) + ((C*(S.card-S'.card) : ℕ) : ℚ) := by
            exact_mod_cast hc
          _ ≤ price B S'.card * S'.card + ((C*(S.card-S'.card) : ℕ) : ℚ) := add_le_add_left ih' _
          _ ≤ _ := dense_budget hC hlt.le
  refine ⟨B*4, fun S F hv => (leastCost_spec hv).mono ?_⟩
  have h : (leastCost hv : ℚ) ≤ (B : ℚ)*4*S.card := (bound S F hv).trans (by
    unfold price
    gcongr
    exact weight_le_four _)
  exact_mod_cast h

end EG184
