import FormalConjecturesUtil

/-!
# Finite folding of the two-marker error

The retained amplitude is already a **marker-pair sum at fixed box, cofactor and
frequency**. We only take the norm of this sum, not a sum of its markerwise norms.
The discarded tail, on the other hand, can be bounded absolutely for each marker pair.
All index sets below can have holes.
-/

namespace PoolFold11

open Finset

/-- Both signs of the frequencies, with arbitrary omissions. -/
theorem signed_harmonic_le (s : Finset ℤ) {N : ℝ} (hN : 1 ≤ N)
    (hs : ∀ h ∈ s, h ≠ 0 ∧ |(h : ℝ)| ≤ N) :
    ∑ h ∈ s, 1 / |(h : ℝ)| ≤ 2 * (1 + Real.log N) := by
  let I := Icc 1 ⌊N⌋₊
  let pos : ℕ → ℤ := fun n => n
  let neg : ℕ → ℤ := fun n => -(n : ℤ)
  have hsub : s ⊆ I.image pos ∪ I.image neg := by
    intro h hh
    obtain ⟨hne, hmax⟩ := hs h hh
    have hm : h.natAbs ∈ I := mem_Icc.mpr ⟨Int.natAbs_pos.mpr hne, Nat.le_floor
      (by simpa only [Nat.cast_natAbs, Int.cast_abs] using hmax)⟩
    rcases le_total 0 h with h0 | h0
    · exact mem_union_left _ (mem_image.mpr ⟨_, hm, (Int.eq_natAbs_of_nonneg h0).symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_, hm, by simp [neg, abs_of_nonpos h0]⟩)
  have hd : Disjoint (I.image pos) (I.image neg) := by
    rw [disjoint_left]
    intro h hp hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨b, _, hb⟩ := mem_image.mp hn
    have ha' := (mem_Icc.mp ha).1
    change -(b : ℤ) = a at hb
    omega
  have hi : (∑ n ∈ I, 1 / (n : ℝ)) = (harmonic ⌊N⌋₊ : ℝ) := by
    simp only [I, harmonic_eq_sum_Icc, one_div, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  calc
    _ ≤ ∑ h ∈ I.image pos ∪ I.image neg, 1 / |(h : ℝ)| :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = 2 * (harmonic ⌊N⌋₊ : ℝ) := by
      rw [sum_union hd, sum_image (show Set.InjOn pos ↑I from fun _ _ _ _ he =>
        Int.ofNat_inj.mp he), sum_image (show Set.InjOn neg ↑I from fun _ _ _ _ he =>
        Int.ofNat_inj.mp (neg_inj.mp he))]
      simp only [pos, neg, Int.cast_natCast, Int.cast_neg, abs_neg, Nat.abs_cast, hi, two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log N hN) (by norm_num)

/-- In the height regime of §3, the full *two-sided* harmonic cost is at most `3 L`.
Here `1/50 = 2η` with `η = 1/100`. -/
theorem height_harmonic_le (s : Finset ℤ) {X H L : ℝ} (hX : 2 ≤ X)
    (hL : L = Real.log X) (hL2 : 2 ≤ L) (hH : 1 ≤ H)
    (hcap : H ≤ X ^ (1 / 1000 : ℝ))
    (hs : ∀ h ∈ s, h ≠ 0 ∧ |(h : ℝ)| ≤ H ^ (1 / 50 : ℝ) * L) :
    ∑ h ∈ s, 1 / |(h : ℝ)| ≤ 3 * L := by
  have hX0 : 0 < X := by linarith
  have hH0 : 0 < H := by linarith
  have hL0 : 0 < L := by linarith
  have hN := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hH (by norm_num : (0:ℝ) ≤ 1/50))
    (by linarith : 1 ≤ L)
  have hc := Real.log_le_log hH0 hcap
  rw [Real.log_rpow hX0, ← hL] at hc
  refine (signed_harmonic_le s hN hs).trans ?_
  rw [Real.log_mul (by positivity) hL0.ne', Real.log_rpow hH0]
  linarith [Real.log_le_sub_one_of_pos hL0]

/-- Count any mask on the *positive* cofactors up to a floor. This works even if the
smaller cutoff `D` is negative, in which case the mask must be empty. -/
theorem card_cofactors_le (s : Finset ℕ) {D Y : ℝ} (hY : 0 ≤ Y) (hD : D ≤ Y)
    (hs : s ⊆ Icc 1 ⌊D⌋₊) : (s.card : ℝ) ≤ Y := by
  have hc := card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr (hc.trans (Nat.floor_mono hD))).trans (Nat.floor_le hY)

/-- A mask on integers in `[P,2P)` has at most `2P` entries (also for nonintegral `P`). -/
theorem card_mark_band_le (s : Finset ℕ) {P : ℝ} (hP : 0 < P)
    (hs : ∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) : (s.card : ℝ) ≤ 2 * P := by
  apply card_cofactors_le s (by positivity) (le_refl _)
  intro p hp
  obtain ⟨h₁, h₂⟩ := hs p hp
  exact mem_Icc.mpr ⟨by exact_mod_cast (hP.trans_le h₁), Nat.le_floor h₂.le⟩

/-- Number of distinct ordered pairs of dyadic ranks represented by boxes with lower
endpoints `2^i, 2^j ≤ X`. This does not count the same rank pair twice. -/
theorem card_dyadic_pairs (T : Finset (ℕ × ℕ)) {X : ℝ} (hX : 1 ≤ X)
    (hT : ∀ t ∈ T, (2 : ℝ) ^ t.1 ≤ X ∧ (2 : ℝ) ^ t.2 ≤ X) :
    (T.card : ℝ) ≤ (1 + Real.logb 2 X) ^ 2 := by
  let R := range (⌊Real.logb 2 X⌋₊ + 1)
  have hr (k : ℕ) (hk : (2 : ℝ) ^ k ≤ X) : k ∈ R := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le (Nat.le_floor _)
    apply (Real.le_logb_iff_rpow_le (by norm_num) (by linarith : 0 < X)).mpr
    simpa only [Real.rpow_natCast] using hk
  have hsub : T ⊆ R ×ˢ R := fun t ht => mem_product.mpr
    ⟨hr t.1 (hT t ht).1, hr t.2 (hT t ht).2⟩
  have hc := card_le_card hsub
  rw [card_product, show R.card = ⌊Real.logb 2 X⌋₊ + 1 from card_range _] at hc
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hX
  calc
    _ ≤ ((⌊Real.logb 2 X⌋₊ : ℝ) + 1) ^ 2 := by exact_mod_cast (by simpa [sq] using hc)
    _ ≤ _ := by
      rw [add_comm (1 : ℝ)]
      gcongr
      exact Nat.floor_le hlog

/-- In particular this counts the nonempty boxes obtained by sorting any set of
positive marker pairs by their two `Nat.log2` ranks. -/
theorem card_mark_rank_pairs (S : Finset (ℕ × ℕ)) {X : ℝ} (hX : 1 ≤ X)
    (hS : ∀ a ∈ S, 0 < a.1 ∧ (a.1 : ℝ) ≤ X ∧ 0 < a.2 ∧ (a.2 : ℝ) ≤ X) :
    ((S.image (fun a => (a.1.log2, a.2.log2))).card : ℝ) ≤ (1 + Real.logb 2 X) ^ 2 := by
  apply card_dyadic_pairs _ hX
  intro t ht
  obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
  obtain ⟨hp, hpX, hq, hqX⟩ := hS a ha
  exact ⟨le_trans (by exact_mod_cast (Nat.log2_self_le hp.ne')) hpX,
    le_trans (by exact_mod_cast (Nat.log2_self_le hq.ne')) hqX⟩

/-- A convenient natural-log version of `card_dyadic_pairs`. -/
theorem card_dyadic_pairs_le_log_sq (T : Finset (ℕ × ℕ)) {X : ℝ} (hX : 1 ≤ X)
    (hL : 1 ≤ Real.log X) (hT : ∀ t ∈ T, (2 : ℝ) ^ t.1 ≤ X ∧ (2 : ℝ) ^ t.2 ≤ X) :
    (T.card : ℝ) ≤ 9 * Real.log X ^ 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.logb 2 X ≤ 2 * Real.log X := by
    rw [Real.logb, div_le_iff₀ h2]
    nlinarith [mul_nonneg (show 0 ≤ Real.log X by linarith)
      (show 0 ≤ 2 * Real.log 2 - 1 by linarith [Real.log_two_gt_d9])]
  calc
    _ ≤ _ := card_dyadic_pairs T hX hT
    _ ≤ (3 * Real.log X) ^ 2 := pow_le_pow_left₀
      (by linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hX]) (by linarith) _
    _ = _ := by ring

/-- Geometry and cofactor support of one box; primality/squarefreeness may be imposed
by masks. The two marker masks and the frequency mask are supplied separately. -/
structure Box where
  P : ℝ
  Q : ℝ
  D : ℝ
  ds : Finset ℕ

/-- `V` is an upper bound on `D P Q`, typically `X H^η`. -/
structure Box.AtLevel (b : Box) (V : ℝ) : Prop where
  posP : 0 < b.P
  posQ : 0 < b.Q
  level : b.D ≤ V / (b.P * b.Q)
  cofactors : b.ds ⊆ Icc 1 ⌊b.D⌋₊

theorem Box.AtLevel.volume {b : Box} {V : ℝ} (hb : b.AtLevel V) (hV : 0 ≤ V) :
    (b.ds.card : ℝ) * (b.P * b.Q) ≤ V := by
  have ha := mul_pos hb.posP hb.posQ
  exact (le_div_iff₀ ha).mp
    (card_cofactors_le b.ds (div_nonneg hV ha.le) hb.level hb.cofactors)

/-- The outer two finite sums (boxes, then allowed positive cofactors). -/
def pool {β G : Type*} [AddCommMonoid G] (T : Finset β) (b : β → Box) (f : β → ℕ → G) : G :=
  ∑ t ∈ T, ∑ d ∈ (b t).ds, f t d

/-- Counting with an arbitrary real upper bound on a finite cardinal. -/
theorem sum_le_count_mul {α : Type*} (s : Finset α) {f : α → ℝ} {N A : ℝ}
    (hN : (s.card : ℝ) ≤ N) (hA : 0 ≤ A) (hf : ∀ x ∈ s, f x ≤ A) :
    ∑ x ∈ s, f x ≤ N * A := by
  have h := sum_le_card_nsmul s f A hf
  rw [nsmul_eq_mul] at h
  exact h.trans <| mul_le_mul_of_nonneg_right hN hA

/-- Turn side counts into a bound on the total number of pairs in a masked box.
The main tail interface also accepts a bound on this total directly. -/
theorem pair_count_le_of_side_counts {α γ : Type*} (ps : Finset α) (qp : α → Finset γ)
    {A B : ℝ} (hp : (ps.card : ℝ) ≤ A) (hB : 0 ≤ B) (hq : ∀ p ∈ ps, ((qp p).card : ℝ) ≤ B) :
    ∑ p ∈ ps, ((qp p).card : ℝ) ≤ A * B := sum_le_count_mul ps hp hB hq

/-- In particular, arbitrary masks in the two dyadic mark bands have pair count
at most `(2P)(2Q)`; the second mask may depend on the first marker. -/
theorem dyadic_mark_pair_count_le (ps : Finset ℕ) (qp : ℕ → Finset ℕ) {P Q : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hp : ∀ p ∈ ps, P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P)
    (hq : ∀ p ∈ ps, ∀ q ∈ qp p, Q ≤ (q : ℝ) ∧ (q : ℝ) < 2 * Q) :
    ∑ p ∈ ps, ((qp p).card : ℝ) ≤ (2 * P) * (2 * Q) :=
  pair_count_le_of_side_counts ps qp (card_mark_band_le ps hP hp) (by positivity)
    fun p hp' => card_mark_band_le (qp p) hQ (hq p hp')

/-- Fold any rowwise estimate `P Q Y`. This is purely volumetric and needs no
frequency, tail, or height hypotheses. -/
theorem pool_le_of_rows {β : Type*} (T : Finset β) (b : β → Box) (f : β → ℕ → ℝ)
    {N V Y : ℝ} (hT : (T.card : ℝ) ≤ N) (hV : 0 ≤ V) (hY : 0 ≤ Y)
    (hb : ∀ t ∈ T, (b t).AtLevel V)
    (hf : ∀ t ∈ T, ∀ d ∈ (b t).ds, f t d ≤ (b t).P * (b t).Q * Y) :
    pool T b f ≤ N * V * Y := by
  rw [mul_assoc N]
  apply sum_le_count_mul T hT (mul_nonneg hV hY)
  intro t ht
  have h := sum_le_card_nsmul _ (f t) _ (hf t ht)
  rw [nsmul_eq_mul, ← mul_assoc] at h
  exact h.trans <| mul_le_mul_of_nonneg_right ((hb t ht).volume hV) hY

/-- Sum after multiplying each entire cofactor row by its (box-dependent) weight.
For example one may take real weights on complex amplitudes or complex weights on
complex amplitudes. -/
def weightedFold {β K E : Type*} [SMul K E] [AddCommMonoid E] (T : Finset β) (b : β → Box)
    (w : β → ℕ → K) (f : β → ℕ → E) : E := pool T b (fun t d => w t d • f t d)

theorem norm_weightedFold_le_pool {β K E : Type*} [NormedField K] [SeminormedAddCommGroup E]
    [NormedSpace K E] (T : Finset β) (b : β → Box) (w : β → ℕ → K) (f : β → ℕ → E)
    (u : β → ℕ → ℝ) (hw : ∀ t ∈ T, ∀ d ∈ (b t).ds, ‖w t d‖ ≤ 1)
    (hf : ∀ t ∈ T, ∀ d ∈ (b t).ds, ‖f t d‖ ≤ u t d) :
    ‖weightedFold T b w f‖ ≤ pool T b u := by
  apply norm_sum_le_of_le
  intro t ht
  apply norm_sum_le_of_le
  intro d hd
  exact (norm_smul_le ..).trans <| (mul_le_of_le_one_left (norm_nonneg _) (hw t ht d hd)).trans
    (hf t ht d hd)

/-- Sum of the absolute values of the **already marker-pooled** amplitudes. `B` is the
extension factor (`H^η`); `Ch L` is the available two-sided harmonic budget.
Two powers for boxes and one for frequencies leave an `L⁻⁵` bound. -/
theorem retained_abs_le {β E : Type*} [SeminormedAddCommGroup E] (T : Finset β) (b : β → Box)
    (freq : β → ℕ → Finset ℤ) (a : β → ℕ → ℤ → E) {X B L Cb Cw Ch : ℝ}
    (hX : 0 ≤ X) (hB : 0 < B) (hL : 0 < L) (hCw : 0 ≤ Cw) (hCh : 0 ≤ Ch)
    (hT : (T.card : ℝ) ≤ Cb * L ^ 2) (hb : ∀ t ∈ T, (b t).AtLevel (X * B))
    (hmass : ∀ t ∈ T, ∀ d ∈ (b t).ds, ∑ h ∈ freq t d, 1 / |(h : ℝ)| ≤ Ch * L)
    (ha : ∀ t ∈ T, ∀ d ∈ (b t).ds, ∀ h ∈ freq t d,
      ‖a t d h‖ ≤ Cw * (b t).P * (b t).Q * (1 / |(h : ℝ)|) / B / L ^ 8) :
    pool T b (fun t d => ∑ h ∈ freq t d, ‖a t d h‖) ≤ Cb * Cw * Ch * X / L ^ 5 := by
  let Y := (Cw / B / L ^ 8) * (Ch * L)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  calc
    _ ≤ Cb * L ^ 2 * (X * B) * Y := by
      apply pool_le_of_rows T b _ hT (mul_nonneg hX hB.le) hY hb
      intro t ht d hd
      let G := (b t).P * (b t).Q * (Cw / B / L ^ 8)
      have hG : 0 ≤ G := mul_nonneg (mul_nonneg (hb t ht).posP.le (hb t ht).posQ.le)
        (by positivity)
      calc
        _ ≤ ∑ h ∈ freq t d, G * (1 / |(h : ℝ)|) := sum_le_sum fun h hh =>
          (ha t ht d hd h hh).trans_eq (by dsimp [G]; ring)
        _ = G * ∑ h ∈ freq t d, 1 / |(h : ℝ)| := (mul_sum ..).symm
        _ ≤ G * (Ch * L) := mul_le_mul_of_nonneg_left (hmass t ht d hd) hG
        _ = _ := by dsimp [G, Y]; ring
    _ = _ := by dsimp [Y]; field_simp

/-- The discarded tail is bounded *absolutely over all marker pairs*, rather than
using any retained-frequency cancellation. `qp t d p` can even depend on the first
marker. There are two box powers and no loss in `B`: the result is `O(X/L^(j-2))`. -/
theorem tail_abs_le {β E : Type*} [SeminormedAddCommGroup E] (T : Finset β) (b : β → Box)
    (ps : β → ℕ → Finset ℕ) (qp : β → ℕ → ℕ → Finset ℕ) (e : β → ℕ → ℕ → ℕ → E)
    {X B L Cb Cp Cq CW : ℝ} {j : ℕ} (hj : 2 ≤ j)
    (hX : 0 ≤ X) (hB : 1 ≤ B) (hL : 0 < L) (hp₀ : 0 ≤ Cp) (hq₀ : 0 ≤ Cq) (hW : 0 ≤ CW)
    (hT : (T.card : ℝ) ≤ Cb * L ^ 2) (hb : ∀ t ∈ T, (b t).AtLevel (X * B))
    (hpq : ∀ t ∈ T, ∀ d ∈ (b t).ds,
      ∑ p ∈ ps t d, ((qp t d p).card : ℝ) ≤ (Cp * (b t).P) * (Cq * (b t).Q))
    (he : ∀ t ∈ T, ∀ d ∈ (b t).ds, ∀ p ∈ ps t d, ∀ q ∈ qp t d p,
      ‖e t d p q‖ ≤ CW / (1 + B * L) ^ j) :
    pool T b (fun t d => ∑ p ∈ ps t d, ∑ q ∈ qp t d p, ‖e t d p q‖) ≤
      Cb * Cp * Cq * CW * X / L ^ (j - 2) := by
  have hB₀ : 0 < B := by linarith
  have hpow : B * L ^ j ≤ (1 + B * L) ^ j := by
    calc
      _ ≤ B ^ j * L ^ j := mul_le_mul_of_nonneg_right
        (by simpa only [pow_one] using (pow_le_pow_right₀ hB (by omega : 1 ≤ j))) (by positivity)
      _ = (B * L) ^ j := (mul_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
  let K₀ := CW / (B * L ^ j)
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hK : CW / (1 + B * L) ^ j ≤ K₀ := div_le_div_of_nonneg_left hW (by positivity) hpow
  calc
    _ ≤ Cb * L ^ 2 * (X * B) * (Cp * Cq * K₀) := by
      apply pool_le_of_rows T b _ hT (by positivity) (by positivity) hb
      intro t ht d hd
      calc
        _ ≤ (∑ p ∈ ps t d, ((qp t d p).card : ℝ)) * K₀ := by
          rw [sum_mul]
          apply sum_le_sum
          intro p hp'
          exact sum_le_count_mul _ le_rfl hK₀ fun q hq' => (he t ht d hd p hp' q hq').trans hK
        _ ≤ (Cp * (b t).P) * (Cq * (b t).Q) * K₀ :=
          mul_le_mul_of_nonneg_right (hpq t ht d hd) hK₀
        _ = _ := by ring
    _ = _ := by
      dsimp [K₀]
      rw [show L ^ j = L ^ (j - 2) * L ^ 2 by rw [← pow_add, Nat.sub_add_cancel hj]]
      field_simp

/-- `retained_abs_le` at the logarithmic height and with real powers exactly as they
occur in the per-modulus, per-frequency estimate. -/
theorem height_retained_abs_le {β E : Type*} [SeminormedAddCommGroup E] (T : Finset β)
    (b : β → Box) (freq : β → ℕ → Finset ℤ) (a : β → ℕ → ℤ → E) {X H L Cb Cw : ℝ}
    (hX : 2 ≤ X) (hL : L = Real.log X) (hL2 : 2 ≤ L) (hH : 1 ≤ H)
    (hcap : H ≤ X ^ (1 / 1000 : ℝ)) (hw₀ : 0 ≤ Cw) (hT : (T.card : ℝ) ≤ Cb * L ^ 2)
    (hb : ∀ t ∈ T, (b t).AtLevel (X * H ^ (1 / 100 : ℝ)))
    (hh : ∀ t ∈ T, ∀ d ∈ (b t).ds, ∀ h ∈ freq t d, h ≠ 0 ∧ |(h : ℝ)| ≤ H ^ (1 / 50 : ℝ) * L)
    (ha : ∀ t ∈ T, ∀ d ∈ (b t).ds, ∀ h ∈ freq t d, ‖a t d h‖ ≤
      Cw * (b t).P * (b t).Q * (1 / |(h : ℝ)|) * H ^ (-(1 / 100) : ℝ) * L ^ (-8 : ℝ)) :
    pool T b (fun t d => ∑ h ∈ freq t d, ‖a t d h‖) ≤ 3 * Cb * Cw * X / L ^ 5 := by
  have hH₀ : 0 < H := by linarith
  have hL₀ : 0 < L := by linarith
  have hinv : L ^ (-8 : ℝ) = (L ^ 8)⁻¹ := by rw [Real.rpow_neg hL₀.le]; norm_num
  calc
    _ ≤ Cb * Cw * 3 * X / L ^ 5 := by
      apply retained_abs_le T b freq a (by linarith) (Real.rpow_pos_of_pos hH₀ _) hL₀ hw₀
        (by norm_num) hT hb
      · intro t ht d hd
        exact height_harmonic_le _ hX hL hL2 hH hcap (hh t ht d hd)
      · intro t ht d hd h hh'
        simpa only [Real.rpow_neg hH₀.le, hinv, div_eq_mul_inv] using ha t ht d hd h hh'
    _ = _ := by ring

/-- Triangle inequality for the actual weighted sum. Norms on the right are at
`(t,d,h)` for the main terms but at `(t,d,p,q)` for the discarded tails. -/
theorem norm_weightedFold_main_tail {β K E : Type*} [NormedField K] [SeminormedAddCommGroup E]
    [NormedSpace K E] (T : Finset β) (b : β → Box) (w : β → ℕ → K)
    (freq : β → ℕ → Finset ℤ) (a : β → ℕ → ℤ → E)
    (ps : β → ℕ → Finset ℕ) (qp : β → ℕ → ℕ → Finset ℕ) (e : β → ℕ → ℕ → ℕ → E)
    (hw : ∀ t ∈ T, ∀ d ∈ (b t).ds, ‖w t d‖ ≤ 1) :
    ‖weightedFold T b w (fun t d => (∑ h ∈ freq t d, a t d h) +
      ∑ p ∈ ps t d, ∑ q ∈ qp t d p, e t d p q)‖ ≤
      pool T b (fun t d => ∑ h ∈ freq t d, ‖a t d h‖) +
      pool T b (fun t d => ∑ p ∈ ps t d, ∑ q ∈ qp t d p, ‖e t d p q‖) := by
  calc
    _ ≤ pool T b (fun t d => (∑ h ∈ freq t d, ‖a t d h‖) +
          ∑ p ∈ ps t d, ∑ q ∈ qp t d p, ‖e t d p q‖) := by
      apply norm_weightedFold_le_pool T b w _ _ hw
      intro t ht d hd
      exact (norm_add_le ..).trans <| add_le_add (norm_sum_le ..)
        (norm_sum_le_of_le _ fun p _ => norm_sum_le (qp t d p) _)
    _ = _ := by simp only [pool, sum_add_distrib]

/-- Complete finite folding. `j = 10` works, as does every natural `j ≥ 6`.
`ps,qp` may have arbitrary masks and `freq` may be different at every cofactor.
The scalar and per-triple tail estimates are inputs; no analytic kernel estimate
or tail-decay theorem is being asserted here. -/
theorem pooled_error_le {β K E : Type*} [NormedField K] [SeminormedAddCommGroup E]
    [NormedSpace K E] (T : Finset β) (b : β → Box) (w : β → ℕ → K)
    (freq : β → ℕ → Finset ℤ) (a : β → ℕ → ℤ → E)
    (ps : β → ℕ → Finset ℕ) (qp : β → ℕ → ℕ → Finset ℕ) (e : β → ℕ → ℕ → ℕ → E)
    {X H L Cb Cw Cp Cq CW : ℝ} {j : ℕ} (hj : 6 ≤ j)
    (hX : 2 ≤ X) (hL : L = Real.log X) (hL2 : 2 ≤ L) (hH : 1 ≤ H)
    (hcap : H ≤ X ^ (1 / 1000 : ℝ)) (hw₀ : 0 ≤ Cw) (hp₀ : 0 ≤ Cp) (hq₀ : 0 ≤ Cq)
    (hW : 0 ≤ CW) (hT : (T.card : ℝ) ≤ Cb * L ^ 2)
    (hb : ∀ t ∈ T, (b t).AtLevel (X * H ^ (1 / 100 : ℝ)))
    (hw : ∀ t ∈ T, ∀ d ∈ (b t).ds, ‖w t d‖ ≤ 1)
    (hh : ∀ t ∈ T, ∀ d ∈ (b t).ds, ∀ h ∈ freq t d, h ≠ 0 ∧ |(h : ℝ)| ≤ H ^ (1 / 50 : ℝ) * L)
    (ha : ∀ t ∈ T, ∀ d ∈ (b t).ds, ∀ h ∈ freq t d, ‖a t d h‖ ≤
      Cw * (b t).P * (b t).Q * (1 / |(h : ℝ)|) * H ^ (-(1 / 100) : ℝ) * L ^ (-8 : ℝ))
    (hpq : ∀ t ∈ T, ∀ d ∈ (b t).ds,
      ∑ p ∈ ps t d, ((qp t d p).card : ℝ) ≤ (Cp * (b t).P) * (Cq * (b t).Q))
    (he : ∀ t ∈ T, ∀ d ∈ (b t).ds, ∀ p ∈ ps t d, ∀ q ∈ qp t d p,
      ‖e t d p q‖ ≤ CW / (1 + H ^ (1 / 100 : ℝ) * L) ^ j) :
    ‖weightedFold T b w (fun t d => (∑ h ∈ freq t d, a t d h) +
      ∑ p ∈ ps t d, ∑ q ∈ qp t d p, e t d p q)‖ ≤ Cb * (3 * Cw + Cp * Cq * CW) * X / L ^ 4 := by
  have hL₀ : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hX₀ : 0 ≤ X := by linarith
  have hCb : 0 ≤ Cb := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hT) (pow_pos hL₀ _)
  have hm := height_retained_abs_le T b freq a hX hL hL2 hH hcap hw₀ hT hb hh ha
  have ht := tail_abs_le T b ps qp e (by omega : 2 ≤ j) hX₀ (Real.one_le_rpow hH (by norm_num))
    hL₀ hp₀ hq₀ hW hT hb hpq he
  calc
    _ ≤ _ := norm_weightedFold_main_tail T b w freq a ps qp e hw
    _ ≤ _ := add_le_add hm ht
    _ ≤ 3 * Cb * Cw * X / L ^ 4 + Cb * Cp * Cq * CW * X / L ^ 4 := add_le_add
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hL₀ 4)
        (pow_le_pow_right₀ hL₁ (by decide : 4 ≤ 5)))
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hL₀ 4)
        (pow_le_pow_right₀ hL₁ (by omega : 4 ≤ j - 2)))
    _ = _ := by ring

end PoolFold11
