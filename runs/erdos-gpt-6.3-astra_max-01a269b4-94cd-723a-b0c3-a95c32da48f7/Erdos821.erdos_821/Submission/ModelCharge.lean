import Submission.Charge

/-! The model charge for nonempty `I`. An interaction restricts the smoothing
variable to a single residue class at a large prime, even on a reverse edge. -/

noncomputable section
namespace E821.Band
open Finset
open scoped BigOperators Classical

private lemma modelScale {B : ℕ} (hB : 1000 ≤ B) (k : ℕ) : B^k * 2 ≤ B^(k+1) := by
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ (by omega)

private lemma modelRad {B y : ℕ} (hB : 1000 ≤ B) (hy : B^201 ≤ y) : B^140 ≤ rad B y := by
  have hb : 0 < B := by omega
  have h₁ : B^200 * 2 ≤ y := (modelScale hB 200).trans hy
  have h₂ : y < 2^y.log2 * 2 := by rw [← pow_succ]; exact Nat.lt_log2_self
  rw [rad, Nat.le_div_iff_mul_le (by positivity), ← pow_add]
  change B^200 ≤ _
  omega

/-- In one residue class the quotient by `p` determines the shift. -/
private lemma modelCount {B p R : ℕ} (hB : 1000 ≤ B) (hp : B^201 ≤ p) (hR : B^140 ≤ R)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 R) (he : ∀ u ∈ S, ∀ w ∈ S, (u : ZMod p) = w) :
    S.card * B^135 ≤ R := by
  have hb : 0 < B := by omega
  have hc : S.card ≤ R / p + 1 := by
    refine le_trans ?_ (card_range (R / p + 1)).le
    refine card_le_card_of_injOn (fun w => w / p) ?_ ?_
    · intro w hw
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (hS hw)).2))
    · intro u hu w hw hd
      change u / p = w / p at hd
      have hm := (ZMod.natCast_eq_natCast_iff' u w p).mp (he u hu w hw)
      exact (Nat.mod_add_div u p).symm.trans (by rw [hm, hd, Nat.mod_add_div])
  have h₁ : B^135 * 2 ≤ p := (modelScale hB 135).trans
    ((Nat.pow_le_pow_right hb (by decide : 135+1 ≤ 201)).trans hp)
  have h₂ : B^135 * 2 ≤ R := (modelScale hB 135).trans
    ((Nat.pow_le_pow_right hb (by decide : 135+1 ≤ 140)).trans hR)
  have h : S.card * B^135 * 2 ≤ R + R := by
    rw [mul_assoc]
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [add_mul, one_mul]
    exact Nat.add_le_add ((Nat.mul_le_mul_left _ h₁).trans (Nat.div_mul_le_self R p)) h₂
  omega

variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The slope is a product of untouched primes. In the reverse direction
injectivity of `z` separates them from the changed prime. -/
private lemma modelResidue (back : Bool) {l h : ℕ} {s z : b.Labels ι} {T I : Finset ι}
    (hc : b.cool l (T ∪ I) s z) {p : b.Pr} (hp : p ∈ b.primes z (T ∪ I))
    (x : b.Res) {u w : ℕ} (hu : (x + b.delta back h T I s z u) p = 0)
    (hw : (x + b.delta back h T I s z w) p = 0) : (u : ZMod p.val) = w := by
  let : Fact (Nat.Prime p.val) := ⟨b.pr p⟩
  have hn : (b.prod (T ∪ I)ᶜ (b.send back s z) : ZMod p.val) ≠ 0 := by
    rw [prod, Nat.cast_prod]
    refine prod_ne_zero_iff.mpr fun i hi hi' => ?_
    rw [ZMod.natCast_eq_zero_iff, (b.pr (b.send back s z i)).dvd_iff_eq (b.pr p).ne_one] at hi'
    have he : b.send back s z i = p := Subtype.ext hi'
    cases back
    · exact disjoint_left.mp hc.2.2.2 hp (mem_image.mpr ⟨i, mem_univ i, he⟩)
    · obtain ⟨j, hj, hj'⟩ := mem_image.mp hp
      have hij : i = j := hc.2.1.1 (he.trans hj'.symm)
      exact mem_compl.mp hi (hij.symm ▸ hj)
  have he : (b.move h T I (b.send back s z) u : ZMod p.val) = b.move h T I (b.send back s z) w := by
    have he' := hu.trans hw.symm
    rw [Pi.add_apply, Pi.add_apply, add_right_inj] at he'
    cases back <;> simpa [delta, send] using he'
  simp only [move, Nat.cast_add, Nat.cast_mul, add_right_inj] at he
  exact mul_right_cancel₀ hn he

/-- With no interaction the inverse tilt suffices. Otherwise the shift
count must save enough to pay for both the tilt and the filter. -/
private lemma modelTilt {B R : ℕ} (hb : 0 < B) (hr : 0 < R)
    (E V : Finset b.Pr) {S : Finset ℕ} (hS : S ⊆ Icc 1 R)
    (hsave : ¬ Disjoint E V → S.card * B^135 ≤ R) :
    (S.card:ℝ) * ((B:ℝ)^40 / R) * b.tilt ((B:ℝ)^70) E V ≤ 1 / (B:ℝ)^25 := by
  have hb' : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  unfold tilt
  split
  · have hc : (S.card:ℝ) ≤ R := by
      exact_mod_cast (card_le_card hS).trans (by simp)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity)).trans ?_
    rw [mul_div_cancel₀ _ hr'.ne', ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
      (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ hb' (by decide)
  · rename_i hd
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ hr' (by positivity), one_mul,
      mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    exact_mod_cast hsave hd

private lemma modelSum {B R : ℕ} {v : ℝ} (hb : 0 < B) (hr : 0 < R) (hv : 0 < v)
    (E V : Finset b.Pr)
    (x : b.Res) (δ : ℕ → b.Res)
    (hsave : ¬ Disjoint E V → #{w ∈ Icc 1 R | b.hit (V ∩ E) (x + δ w)} * B^135 ≤ R) :
    (∑ w ∈ Icc 1 R, ‖filt (B^20) R w‖ * b.tax ((B:ℝ)^70) v E V x (δ w)) ≤
      (b.cardP (V ∩ E):ℝ) * (1 / v^E.card / (B:ℝ)^25) := by
  let S := (Icc 1 R).filter fun w => b.hit (V ∩ E) (x + δ w)
  let K := b.tilt ((B:ℝ)^70) E V
  have hk : 0 ≤ K := by unfold K tilt; split <;> positivity
  let C : ℝ := b.cardP (V ∩ E)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  calc
    _ = ∑ w ∈ S, ‖filt (B^20) R w‖ * b.tax ((B:ℝ)^70) v E V x (δ w) := by
      refine (sum_filter_of_ne fun w _ hm => ?_).symm
      by_contra h
      simp [tax, pin, h] at hm
    _ ≤ ∑ _w ∈ S, ((B:ℝ)^40 / R) * (K * C / v^E.card) := by
      refine sum_le_sum fun w hw => ?_
      have hf : ‖filt (B^20) R w‖ ≤ (B:ℝ)^40 / R := by
        have hf := filt_bound (B^20) R w
        rw [Nat.cast_pow, ← pow_mul] at hf
        exact hf
      refine mul_le_mul hf ?_ (b.tax_nn (by positivity) hv.le _ _ _ _) (by positivity)
      rw [tax, pin, if_pos (mem_filter.mp hw).2, div_mul_eq_div_div]
      exact div_le_self (div_nonneg (mul_nonneg hk hC) (by positivity)) (one_le_pow₀ (by norm_num))
    _ = ((S.card:ℝ) * ((B:ℝ)^40 / R) * K) * (C / v^E.card) := by
      rw [sum_const, nsmul_eq_mul, mul_assoc, mul_assoc, mul_div_assoc]
    _ ≤ (1 / (B:ℝ)^25) * (C / v^E.card) :=
      mul_le_mul_of_nonneg_right (b.modelTilt hb hr E V (S := S) (filter_subset _ _) hsave)
        (by positivity)
    _ = _ := by unfold C; ring

private lemma modelSlot (back : Bool) {l B h n d : ℕ} {v : ℝ} {s z : b.Labels ι}
    (E : Finset b.Pr) (x : b.Res) {T I : Finset ι} (hv : 0 < v) (hok : b.RangeOK B n d)
    (hne : I.Nonempty) (hc : b.cool l (T ∪ I) s z) :
    (∑ w ∈ b.shifts B I (b.send back s z), ‖b.coeff B I (b.send back s z) w‖ *
      b.tax ((B:ℝ)^70) v E (b.primes z (T ∪ I)) x (b.delta back h T I s z w)) ≤
      (b.cardP (b.primes z (T ∪ I) ∩ E):ℝ) * (1 / v^E.card / (B:ℝ)^25) := by
  have hb : 0 < B := lt_of_lt_of_le (by decide) hok.big
  have hR := modelRad hok.big (b.prod_min hok hne (b.send back s z))
  simp only [shifts, coeff, if_neg hne.ne_empty]
  refine b.modelSum hb ((pow_pos hb 140).trans_le hR) hv E _ x (b.delta back h T I s z) ?_
  intro hd
  obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp hd
  refine modelCount hok.big (hok.hmin _ p.property) hR (filter_subset _ _) ?_
  intro u hu w hw
  have hm := mem_inter.mpr ⟨hp', hp⟩
  exact b.modelResidue back hc hp' x ((mem_filter.mp hu).2 p hm) ((mem_filter.mp hw).2 p hm)

/-- Split `j` into `d` blocks and apply Bernoulli in each block. -/
private lemma modelLoss {a d : ℕ} {J : ℝ} (hd : 0 < d) (ha : a ≤ d) (hJ : 1 ≤ J) (j : ℕ) :
    (1 + (j:ℝ))^a / (1 + 1/J)^j ≤ (10 * J * d)^(d+2) := by
  have hj := zero_lt_one.trans_le hJ
  have hv : 1 ≤ 1 + 1/J := le_add_of_nonneg_right (by positivity)
  have hm : 1 + (j:ℝ) ≤ d * (((j/d:ℕ):ℝ) + 1) := by
    rw [add_comm]
    exact_mod_cast (show j + 1 ≤ d * (j/d + 1) from Nat.lt_mul_div_succ j hd)
  have hp : ((j/d:ℕ):ℝ) + 1 ≤ J * (1 + 1/J)^(j/d) := by
    have h := one_add_mul_le_pow (show -(2:ℝ) ≤ 1/J from
      (by norm_num : -(2:ℝ) ≤ 0).trans (by positivity)) (j/d)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hj.le)
    rw [mul_add, mul_one, mul_left_comm, mul_div_cancel₀ _ hj.ne', mul_one]
    linarith
  have h₁ : 1 ≤ J * d := one_le_mul_of_one_le_of_one_le hJ (by exact_mod_cast hd)
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (1 + (j:ℝ))^d := pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) ha
    _ ≤ ((d:ℝ) * (J * (1 + 1/J)^(j/d)))^d :=
      pow_le_pow_left₀ (by positivity) (hm.trans (mul_le_mul_of_nonneg_left hp (by positivity))) _
    _ = (J * d)^d * (1 + 1/J)^(j/d*d) := by
      rw [← mul_assoc, mul_comm (d:ℝ) J, mul_pow, ← pow_mul]
    _ ≤ _ := by
      refine mul_le_mul ?_ (pow_le_pow_right₀ hv (Nat.div_mul_le_self j d))
        (by positivity) (by positivity)
      refine (pow_le_pow_right₀ h₁ (show d ≤ d + 2 by omega)).trans ?_
      rw [mul_assoc (10:ℝ)]
      exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) (by norm_num)) _

/-- Model charge in either direction. The shift-count saving is uniform
in the new labels, so the remaining pin costs average against the link law. -/
theorem modelCharge (back : Bool) (l B h n d : ℕ) (J : ℝ) (s : b.Labels ι) (E : Finset b.Pr)
    (x : b.Res) (T I : Finset ι) (hJ : 1 ≤ J) (hok : b.RangeOK B n d) (hne : I.Nonempty)
    (hc : (T ∪ I).card ≤ d) :
    b.charge back l B h (1+1/J) ((B:ℝ)^70) T I s E x ≤ (10*J*d)^(d+2) / (B:ℝ)^25 := by
  have hd : 0 < d := (card_pos.mpr (hne.mono subset_union_right)).trans_le hc
  have hj := zero_lt_one.trans_le hJ
  let v := 1 + 1/J
  have hv : 0 < v := by unfold v; positivity
  calc
    _ ≤ (b.labels ι).r (fun z => b.link (T ∪ I) s z * (b.cardP (b.primes z (T ∪ I) ∩ E):ℝ) *
          (1 / v^E.card / (B:ℝ)^25)) := by
      unfold charge
      refine (b.labels ι).mono fun z => ?_
      have hl := b.link_nn (T ∪ I) s z
      unfold join
      split
      · rename_i hcool
        rw [mul_assoc (b.link _ _ _)]
        exact mul_le_mul_of_nonneg_left (b.modelSlot back E x hv hok hne hcool) hl
      · rw [zero_mul]
        positivity
    _ = _ := Law.r_mul' _ _ _
    _ ≤ (1 + (E.card:ℝ))^(T ∪ I).card * (1 / v^E.card / (B:ℝ)^25) :=
      mul_le_mul_of_nonneg_right (Links.r_link_cardP_le b s (T ∪ I) E) (by positivity)
    _ = (1 + (E.card:ℝ))^(T ∪ I).card / v^E.card / (B:ℝ)^25 := by
      rw [← mul_div_assoc, ← mul_div_assoc, mul_one]
    _ ≤ _ := div_le_div_of_nonneg_right (modelLoss hd hc hJ E.card) (by positivity)

end E821.Band
