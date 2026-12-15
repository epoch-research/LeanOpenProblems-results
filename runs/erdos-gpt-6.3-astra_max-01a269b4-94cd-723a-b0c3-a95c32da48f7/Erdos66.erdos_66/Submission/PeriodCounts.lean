import Submission.Graphs
import Submission.Digits

/-! Period counts for pairs, with and without a collision requirement. -/
namespace Erdos66.Book
open Finset
noncomputable section

variable {B : Book} {q : Params} {a b i : ℕ}

private lemma active_range (hle : B.hi a ≤ B.hi b) : B.active a ⊆ range (B.hi b) :=
  fun _ hi ↦ mem_range.mpr ((mem_Ico.mp hi).2.trans_le hle)

private lemma mem_common_iff (h : B.Window q a b) :
    i ∈ B.common a b ↔ i ∈ B.active a ∧ i ∈ B.active b := by
  have := h.lower
  have := h.upper
  simp only [common, active, mem_Ico]
  omega

/-- Each side tests the digit precisely when that side is active. -/
private def pairDigit (B : Book) (τ : Table) (a b : ℕ) (n : ℤ) (i : ℕ) (y : ℤ) : Prop :=
  (i ∈ B.active a → B.passes τ a i y) ∧ (i ∈ B.active b → B.passes τ b i (n-y))

/-- The nominal number of choices, with a factor `v` on shared digits only. -/
private def digitMass (B : Book) (a b : ℕ) (v : ℝ) (i : ℕ) : ℝ :=
  (if i ∈ B.common a b then v else 1) * B.D i *
    (if i ∈ B.active a then ((B.des i).S.card : ℝ) / B.D i else 1) *
    (if i ∈ B.active b then ((B.des i).S.card : ℝ) / B.D i else 1)

private lemma digitMass_common (h : B.Window q a b) (hi : i ∈ B.common a b) (v : ℝ) :
    B.digitMass a b v i = v * (B.des i).g := by
  obtain ⟨ha, hb⟩ := (mem_common_iff h).mp hi
  have hd : (B.D i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (B.prime i).ne_zero
  rw [digitMass, if_pos hi, if_pos ha, if_pos hb, mul_assoc v, mul_div_cancel₀ _ hd,
    mul_assoc, Design.g, sq, mul_div_assoc]

/-- The fixed predecessors determine both translations, including the one at `n-y`. -/
private lemma digit_fixed (hle : B.hi a ≤ B.hi b) (τ : Table) {x y : ℤ}
    (hy : B.Same (B.pred (range (B.hi b)) i) y x) :
    B.digit τ a i y = (y : ZMod (B.D i)) - B.shiftAt τ a i x := by
  have hs := hy.mono (inputs_mono ((B.live_sub a).trans (active_range hle)) i)
  rw [digit, hs.shiftAt τ]

private lemma other_digit_fixed (τ : Table) (n : ℤ) {x y : ℤ}
    (hy : B.Same (B.pred (range (B.hi b)) i) y x) :
    B.digit τ b i (n-y) = (n : ZMod (B.D i)) - B.shiftAt τ b i (n-x) - y := by
  rw [digit_fixed le_rfl τ (hy.sub_right n), Int.cast_sub, sub_right_comm]

private lemma pair_tests (h : B.Window q a b) (τ : Table) (n : ℤ) :
    B.Tests (range (B.hi b)) (B.pairDigit τ a b n)
      (B.digitMass a b (1-q.η)) (B.digitMass a b (1+q.η)) := by
  intro i _ x
  let u := B.shiftAt τ a i x
  let v := (n : ZMod (B.D i)) - B.shiftAt τ b i (n-x)
  have hd : (B.D i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (B.prime i).ne_zero
  by_cases ha : i ∈ B.active a
  · by_cases hb : i ∈ B.active b
    · -- Both tests use the same residue; translate representations of `v-u`.
      have hi := (mem_common_iff h).mpr ⟨ha, hb⟩
      have hg := h.good i (h.common_sub hi)
      refine ⟨(reps (B.des i).S (v-u)).map (Equiv.subRight u).symm.toEmbedding, ?_, ?_⟩
      · intro y hy
        rw [mem_map_equiv, Equiv.symm_symm, Equiv.subRight_apply, mem_reps,
          sub_sub_sub_cancel_right]
        simp [pairDigit, passes, ha, hb, digit_fixed h.upper τ hy, other_digit_fixed τ n hy, u, v]
      · rw [card_map, digitMass_common h hi, digitMass_common h hi]
        exact ⟨mul_nonneg (sub_nonneg.mpr q.hf') (zero_le_one.trans hg.one), hg.lo _, hg.hi _⟩
    · refine ⟨(B.des i).S.map (Equiv.subRight u).symm.toEmbedding, ?_, ?_⟩
      · intro y hy
        simp [pairDigit, passes, ha, hb, mem_map_equiv, digit_fixed h.upper τ hy, u]
      · simp [digitMass, mem_common_iff h, ha, hb, mul_div_cancel₀ _ hd]
  · by_cases hb : i ∈ B.active b
    · refine ⟨(B.des i).S.map (Equiv.subLeft v).symm.toEmbedding, ?_, ?_⟩
      · intro y hy
        simp [pairDigit, passes, ha, hb, mem_map_equiv, other_digit_fixed τ n hy, v]
      · simp [digitMass, mem_common_iff h, ha, hb, mul_div_cancel₀ _ hd]
    · refine ⟨univ, ?_, ?_⟩
      · simp [pairDigit, ha, hb]
      · simp [digitMass, mem_common_iff h, ha, hb, ZMod.card]

/-- Mark a position at which we require a collision in addition to the pair tests. -/
private def markedDigit (B : Book) (τ : Table) (a b : ℕ) (n : ℤ) (r i : ℕ) (y : ℤ) : Prop :=
  B.pairDigit τ a b n i y ∧ (i = r → B.collide τ a b r n y)

private lemma marked_at {τ : Table} {n y : ℤ} :
    B.markedDigit τ a b n i i y ↔ B.collide τ a b i n y := by
  simp only [markedDigit, true_implies]
  apply and_iff_right_of_imp
  intro hc
  obtain ⟨hl, hr⟩ := mem_reps.mp (mem_bad.mp hc).1
  rw [add_sub_cancel_left] at hr
  exact ⟨fun _ ↦ hl, fun _ ↦ hr⟩

/-- At the marked position we can use `ρ*g` instead of `(1+η)*g`. We allow
`ρ*(1+η)*g` so that the upper product is just scaled by `ρ`. -/
private lemma marked_tests (h : B.Window q a b) (τ : Table) (n : ℤ) {r : ℕ}
    (hr : r ∈ B.common a b) :
    B.Tests (range (B.hi b)) (B.markedDigit τ a b n r) (fun _ ↦ 0)
      (fun i ↦ (if i = r then q.ρ else 1) * B.digitMass a b (1+q.η) i) := by
  intro i hi x
  by_cases e : i = r
  · subst i
    let u := B.shiftAt τ a r x
    let v := (n : ZMod (B.D r)) - B.shiftAt τ b r (n-x)
    refine ⟨(bad (B.des r).S (B.des r).c (v-u)).map (Equiv.subRight u).symm.toEmbedding, ?_, ?_⟩
    · intro y hy
      have hsum : B.digit τ a r y + B.digit τ b r (n-y) = v-u := by
        rw [digit_fixed h.upper τ hy, other_digit_fixed τ n hy]
        change (y : ZMod (B.D r)) - u + (v-y) = v-u
        abel
      rw [marked_at, collide, hsum, digit_fixed h.upper τ hy, mem_map_equiv,
        Equiv.symm_symm, Equiv.subRight_apply]
    · have hg := h.good r (h.common_sub hr)
      simp only [card_map, digitMass_common h hr]
      refine ⟨le_rfl, Nat.cast_nonneg _, (hg.exc _).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (zero_le_one.trans hg.one)
        (le_add_of_nonneg_right q.hf.le)) q.hr.le
  · obtain ⟨S, hs, -, -, hu⟩ := pair_tests h τ n i hi x
    refine ⟨S, ?_, le_rfl, Nat.cast_nonneg _, ?_⟩
    · simpa [markedDigit, e] using hs
    · simpa [e] using hu

private lemma common_range (h : B.Window q a b) : B.common a b ⊆ range (B.hi b) :=
  fun _ hi ↦ active_range h.upper ((mem_common_iff h).mp hi).1

/-- Each active side contributes its density, while each shared position
contributes one copy of the allowed error factor. -/
private lemma digitMass_prod (h : B.Window q a b) (v : ℝ) :
    ∏ i ∈ range (B.hi b), B.digitMass a b v i =
      v ^ #(B.common a b) * B.P b * B.θ a * B.θ b := by
  have hb : B.active b ⊆ range (B.hi b) := active_range le_rfl
  simp only [digitMass, prod_mul_distrib, prod_ite_mem, inter_eq_right.mpr (active_range h.upper),
    inter_eq_right.mpr hb, inter_eq_right.mpr (common_range h), prod_const, P, base, moduli,
    Nat.cast_prod, θ]

private lemma period_mono (B : Book) (a b : ℕ) :
    Monotone (fun v : ℝ ↦ v * B.P b * B.θ a * B.θ b) := by
  intro s t hst
  dsimp only [θ]
  gcongr

private lemma upper_power (h : B.Window q a b) : (1+q.η) ^ #(B.common a b) ≤ 1+q.δ :=
  (pow_le_pow_right₀ (le_add_of_nonneg_right q.hf.le) (h.len h.common_sub)).trans q.flatHi

private lemma pair_period (h : B.Window q a b) (τ : Table) (n x : ℤ) :
    (pcount (B.P b) (B.test τ none a b n) x : ℝ) ∈ Set.Icc
      ((1-q.δ)*B.P b*B.θ a*B.θ b) ((1+q.δ)*B.P b*B.θ a*B.θ b) := by
  have he : B.test τ none a b n = fun y ↦ ∀ i ∈ range (B.hi b), B.pairDigit τ a b n i y := by
    funext y
    apply propext
    change B.pair τ a b n y ∧ True ↔ _
    rw [and_true]
    exact ⟨fun hp i _ ↦ ⟨hp.1 i, hp.2 i⟩, fun hp ↦
      ⟨fun i hi ↦ (hp i (active_range h.upper hi)).1 hi,
       fun i hi ↦ (hp i (active_range le_rfl hi)).2 hi⟩⟩
  rw [he]
  have ht := period_tree B _ _ _ _ (pair_tests h τ n) x
  rw [digitMass_prod h, digitMass_prod h] at ht
  have hlo := q.flatLo.trans (pow_le_pow_of_le_one (sub_nonneg.mpr q.hf')
    (sub_le_self _ q.hf.le) (h.len h.common_sub))
  exact ⟨(period_mono B a b hlo).trans ht.1, ht.2.trans (period_mono B a b (upper_power h))⟩

private lemma marked_period (h : B.Window q a b) (τ : Table) (n x : ℤ) {r : ℕ}
    (hr : r ∈ B.common a b) :
    (pcount (B.P b) (fun y ↦ ∀ i ∈ range (B.hi b), B.markedDigit τ a b n r i y) x : ℝ) ≤
      2*q.ρ*B.P b*B.θ a*B.θ b := by
  have ht := (period_tree B _ _ _ _ (marked_tests h τ n hr) x).2
  rw [prod_mul_distrib, prod_ite_eq_of_mem' _ r (fun _ ↦ q.ρ) (common_range h hr),
    digitMass_prod h] at ht
  refine ht.trans ?_
  have hu : (1+q.η) ^ #(B.common a b) ≤ 2 := (upper_power h).trans (by linarith only [q.hd'])
  simp only [← mul_assoc]
  exact period_mono B a b ((mul_le_mul_of_nonneg_left hu q.hr.le).trans_eq (mul_comm _ _))

/-- Count all pairs over a translated period, and bound exceptional pairs by
summing over a possible collision position. -/
theorem periods {B : Book} {q : Params} {a b : ℕ} (h : B.Window q a b) : B.Periods q a b := by
  classical
  refine ⟨pair_period h, ?_⟩
  intro τ n x
  let E (r : ℕ) (y : ℤ) := ∀ i ∈ range (B.hi b), B.markedDigit τ a b n r i y
  calc
    _ ≤ ∑ r ∈ B.common a b, (pcount (B.P b) (E r) x : ℝ) := by
      rw [← Nat.cast_sum, Nat.cast_le]
      unfold pcount
      refine le_trans (card_le_card ?_) card_biUnion_le
      intro k hk
      obtain ⟨hk, hp, r, hr, hc⟩ := mem_filter.mp hk
      refine mem_biUnion.mpr ⟨r, hr, ?_⟩
      simp only [mem_filter]
      exact ⟨hk, fun i _ ↦ ⟨⟨hp.1 i, hp.2 i⟩, fun _ ↦ hc⟩⟩
    _ ≤ #(B.common a b) • (2*q.ρ*B.P b*B.θ a*B.θ b) :=
      sum_le_card_nsmul _ _ _ fun r hr ↦ marked_period h τ n x hr
    _ ≤ _ := by
      simp only [nsmul_eq_mul, ← mul_assoc]
      refine period_mono B a b ?_
      rw [mul_comm _ (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (h.len h.common_sub)) (by norm_num)) q.hr.le

end
end Erdos66.Book
