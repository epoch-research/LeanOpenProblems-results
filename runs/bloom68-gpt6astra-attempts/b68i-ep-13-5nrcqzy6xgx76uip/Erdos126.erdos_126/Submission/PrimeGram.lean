import Submission.InvolutionGram
import Submission.Common
import Submission.PrimeColor

open scoped BigOperators

namespace Erdos126Proof

noncomputable section

/-- All negative levels of an off-diagonal pair occur before this cutoff. -/
def gramLimit (A : Finset ℕ) (p : ℕ) : ℕ :=
  A.offDiag.sup fun ab => (ab.1 + ab.2).factorization p

/-- The prime-local Gram kernel, with one residue feature at every relevant level. -/
def primeGram (A : Finset ℕ) (p a b : ℕ) : ℝ :=
  Real.log p * ∑ k ∈ Finset.range (gramLimit A p + 1),
    levelGram A (fun x => (x : ZMod (p ^ k))) a b

theorem factorization_sum_le_gramLimit {A : Finset ℕ} {p a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (a + b).factorization p ≤ gramLimit A p := by
  exact Finset.le_sup (f := fun ab : ℕ × ℕ => (ab.1 + ab.2).factorization p)
    (show (a, b) ∈ A.offDiag from Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)

theorem primeGram_log_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast hp.one_lt.le)

theorem primeGram_comm (A : Finset ℕ) (p a b : ℕ) :
    primeGram A p a b = primeGram A p b a := by
  unfold primeGram
  congr 1
  exact Finset.sum_congr rfl fun k _ => levelGram_comm A _ a b

@[simp] theorem primeGram_level_zero (A : Finset ℕ) (p a b : ℕ) :
    levelGram A (fun x => (x : ZMod (p ^ 0))) a b = 0 := by
  rw [pow_zero]
  apply levelGram_eq_zero_of_self_opposite
  exact Subsingleton.elim _ _

/-- Positive semidefiniteness does not require positivity of the members of `A`. -/
theorem primeGram_psdOn (A : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    PSDOn A (primeGram A p) := by
  intro v
  have hform :
      (∑ a ∈ A, ∑ b ∈ A, v a * v b * primeGram A p a b) =
        Real.log p * ∑ k ∈ Finset.range (gramLimit A p + 1),
          ∑ a ∈ A, ∑ b ∈ A,
            v a * v b * levelGram A (fun x => (x : ZMod (p ^ k))) a b := by
    calc
      _ = Real.log p * ∑ a ∈ A, ∑ b ∈ A,
          ∑ k ∈ Finset.range (gramLimit A p + 1),
            v a * v b * levelGram A (fun x => (x : ZMod (p ^ k))) a b := by
        simp only [primeGram, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        congr 1
        calc
          _ = ∑ a ∈ A, ∑ k ∈ Finset.range (gramLimit A p + 1), ∑ b ∈ A,
              v a * v b * levelGram A (fun x => (x : ZMod (p ^ k))) a b := by
            apply Finset.sum_congr rfl
            intro a ha
            exact Finset.sum_comm
          _ = _ := Finset.sum_comm
  rw [hform]
  exact mul_nonneg (primeGram_log_nonneg hp)
    (Finset.sum_nonneg fun k _ => levelGram_psdOn A A _ v)

theorem primeGram_natCast_eq_iff_dvd_dist (q a b : ℕ) :
    (a : ZMod q) = (b : ZMod q) ↔ q ∣ Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le h]
  · rw [eq_comm, ZMod.natCast_eq_natCast_iff,
      Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le_right h]

theorem primeGram_natCast_eq_neg_iff (q a b : ℕ) :
    (a : ZMod q) = -(b : ZMod q) ↔ q ∣ a + b := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

theorem primeGram_opposite_nonself_iff (q a b : ℕ) :
    ((a : ZMod q) = -(b : ZMod q) ∧ (a : ZMod q) ≠ -(a : ZMod q)) ↔
      q ∣ a + b ∧ ¬q ∣ Nat.dist a b := by
  constructor
  · rintro ⟨ho, hs⟩
    refine ⟨(primeGram_natCast_eq_neg_iff q a b).mp ho, ?_⟩
    intro hd
    have he := (primeGram_natCast_eq_iff_dvd_dist q a b).mpr hd
    exact hs (by simpa only [← he] using ho)
  · rintro ⟨hd, hn⟩
    have ho := (primeGram_natCast_eq_neg_iff q a b).mpr hd
    refine ⟨ho, ?_⟩
    intro hs
    apply hn
    apply (primeGram_natCast_eq_iff_dvd_dist q a b).mp
    simpa only [neg_neg] using hs.trans (congrArg Neg.neg ho)

/-- Negative levels form the interval `(v_p(dist a b), v_p(a+b)]`. -/
theorem primeGram_level_negativePart {A : Finset ℕ} {p a b : ℕ}
    (hp : p.Prime) (ha : a ∈ A) (hb : b ∈ A)
    (ha0 : 0 < a) (hb0 : 0 < b) (hab : a ≠ b) (k : ℕ) :
    max (-(levelGram A (fun x => (x : ZMod (p ^ k))) a b)) 0 =
      if k ≤ (a + b).factorization p ∧ (Nat.dist a b).factorization p < k
        then 1 else 0 := by
  rw [levelGram_negativePart A _ ha hb]
  simp only [primeGram_opposite_nonself_iff,
    hp.pow_dvd_iff_le_factorization (show a + b ≠ 0 by omega),
    hp.pow_dvd_iff_le_factorization (ne_of_gt (Nat.dist_pos_of_ne hab)), not_le]

private theorem primeGram_count_interval (L s d : ℕ) (hs : s ≤ L) :
    (∑ k ∈ Finset.range (L + 1), if k ≤ s ∧ d < k then (1 : ℝ) else 0) =
      (s - d : ℕ) := by
  rw [Finset.sum_boole]
  have hf : (Finset.range (L + 1)).filter (fun k => k ≤ s ∧ d < k) =
      Finset.Ioc d s := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  rw [hf, Nat.card_Ioc]

private theorem primeGram_count_le (L s : ℕ) :
    (∑ k ∈ Finset.range (L + 1), if k ≤ s then (1 : ℝ) else 0) =
      (min L s + 1 : ℕ) := by
  rw [Finset.sum_boole]
  have hf : (Finset.range (L + 1)).filter (fun k => k ≤ s) =
      Finset.range (min L s + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]

/-- The sum of the negative parts can be counted without any switching argument. -/
theorem primeGram_sum_level_negativePart {A : Finset ℕ} {p a b : ℕ}
    (hp : p.Prime) (ha : a ∈ A) (hb : b ∈ A) (ha0 : 0 < a) (hb0 : 0 < b) :
    Real.log p * (∑ k ∈ Finset.range (gramLimit A p + 1),
      max (-(levelGram A (fun x => (x : ZMod (p ^ k))) a b)) 0) =
        cancellation p a b := by
  by_cases hab : a = b
  · subst b
    have hz (k : ℕ) : max (-(levelGram A (fun x => (x : ZMod (p ^ k))) a a)) 0 = 0 :=
      max_eq_right (neg_nonpos.mpr (levelGram_diag_nonneg A _ ha))
    simp [hz]
  · simp_rw [primeGram_level_negativePart hp ha hb ha0 hb0 hab]
    rw [primeGram_count_interval _ _ _ (factorization_sum_le_gramLimit ha hb hab)]
    simp only [cancellation, cancelExp, if_neg hab]
    ring

/-- The supplied prime sign switches every level, with the same signs at all levels. -/
theorem primeGram_level_switching {A : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpos : ∀ a ∈ A, 0 < a) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (k : ℕ) :
    primeSign p a * primeSign p b * levelGram A (fun x => (x : ZMod (p ^ k))) a b =
      |levelGram A (fun x => (x : ZMod (p ^ k))) a b| := by
  apply levelGram_switching A _ (primeSign p) (fun x _ => primeSign_eq_one_or_neg_one p x)
    (fun u hu v hv ho hs =>
      primeSign_mul_eq_neg_one_of_mod_opposite hp (hpos u hu) (hpos v hv) ho hs) ha hb

private theorem primeGram_sign_product (p a b : ℕ) :
    primeSign p a * primeSign p b = 1 ∨ primeSign p a * primeSign p b = -1 := by
  rcases primeSign_eq_one_or_neg_one p a with ha | ha <;>
    rcases primeSign_eq_one_or_neg_one p b with hb | hb <;> simp [ha, hb]

/-- In particular, the levels of any fixed pair never have conflicting signs. -/
theorem primeGram_levels_same_sign {A : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpos : ∀ a ∈ A, 0 < a) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) :
    (∀ k : ℕ, 0 ≤ levelGram A (fun x => (x : ZMod (p ^ k))) a b) ∨
      (∀ k : ℕ, levelGram A (fun x => (x : ZMod (p ^ k))) a b ≤ 0) := by
  rcases primeGram_sign_product p a b with hs | hs
  · left
    intro k
    have h := primeGram_level_switching hp hpos ha hb k
    rw [hs, one_mul] at h
    rw [h]
    exact abs_nonneg _
  · right
    intro k
    have h := primeGram_level_switching hp hpos ha hb k
    rw [hs, neg_one_mul] at h
    have h0 := abs_nonneg (levelGram A (fun x => (x : ZMod (p ^ k))) a b)
    linarith

/-- For the prime kernel, taking the negative part commutes with its weighted sum. -/
theorem primeGram_negativePart_sum {A : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpos : ∀ a ∈ A, 0 < a) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) :
    max (-(primeGram A p a b)) 0 = Real.log p *
      ∑ k ∈ Finset.range (gramLimit A p + 1),
        max (-(levelGram A (fun x => (x : ZMod (p ^ k))) a b)) 0 := by
  have hl := primeGram_log_nonneg hp
  rcases primeGram_levels_same_sign hp hpos ha hb with hn | hn
  · have hsum := Finset.sum_nonneg (s := Finset.range (gramLimit A p + 1))
      (fun k _ => hn k)
    have hmax (k : ℕ) : max (-(levelGram A (fun x => (x : ZMod (p ^ k))) a b)) 0 = 0 :=
      max_eq_right (neg_nonpos.mpr (hn k))
    simp only [primeGram, hmax, Finset.sum_const_zero, mul_zero]
    exact max_eq_right (neg_nonpos.mpr (mul_nonneg hl hsum))
  · have hsum := Finset.sum_nonpos (s := Finset.range (gramLimit A p + 1))
      (fun k _ => hn k)
    have hmax (k : ℕ) : max (-(levelGram A (fun x => (x : ZMod (p ^ k))) a b)) 0 =
        -(levelGram A (fun x => (x : ZMod (p ^ k))) a b) :=
      max_eq_left (neg_nonneg.mpr (hn k))
    rw [primeGram, max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hl hsum))]
    simp only [hmax, Finset.sum_neg_distrib, mul_neg]

/-- Exact cancellation identity, including the diagonal. -/
theorem primeGram_cancellation {A : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpos : ∀ a ∈ A, 0 < a) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) :
    cancellation p a b = max (-(primeGram A p a b)) 0 := by
  rw [primeGram_negativePart_sum hp hpos ha hb]
  exact (primeGram_sum_level_negativePart hp ha hb (hpos a ha) (hpos b hb)).symm

private theorem primeGram_level_le_indicators {A : Finset ℕ} {q a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) :
    levelGram A (fun x => (x : ZMod q)) a b ≤
      (if (a : ZMod q) = (b : ZMod q) then (1 : ℝ) else 0) -
      (if (a : ZMod q) = -(b : ZMod q) then (1 : ℝ) else 0) := by
  rw [levelGram_eq A _ ha hb]
  by_cases hs : (a : ZMod q) = -(a : ZMod q)
  · rw [if_pos hs]
    have hi : (a : ZMod q) = (b : ZMod q) ↔ (a : ZMod q) = -(b : ZMod q) := by
      constructor
      · intro he
        simpa only [← he] using hs
      · intro ho
        simpa only [neg_neg] using hs.trans (congrArg Neg.neg ho)
    simp only [← hi, sub_self, le_refl]
  · rw [if_neg hs]
    by_cases ho : (a : ZMod q) = -(b : ZMod q)
    · have he : (a : ZMod q) ≠ (b : ZMod q) := by
        intro he
        exact hs (by simpa only [← he] using ho)
      simp only [if_pos ho, if_neg he]
      norm_num
    · simp only [if_neg ho, sub_zero]
      by_cases hc : (a : ZMod q) = (b : ZMod q) ∧
          -(a : ZMod q) ∈ A.image (fun x : ℕ => (x : ZMod q))
      · rw [if_pos hc, if_pos hc.1]
      · rw [if_neg hc]
        split_ifs <;> norm_num

/-- The positive levels may be truncated; every negative level is retained. -/
theorem primeGram_le_factorization_sub {A : Finset ℕ} {p a b : ℕ}
    (hp : p.Prime) (ha : a ∈ A) (hb : b ∈ A)
    (ha0 : 0 < a) (hb0 : 0 < b) (hab : a ≠ b) :
    primeGram A p a b ≤
      ((Nat.dist a b).factorization p : ℝ) * Real.log p -
      ((a + b).factorization p : ℝ) * Real.log p := by
  have hs := factorization_sum_le_gramLimit (p := p) ha hb hab
  have hlev (k : ℕ) : levelGram A (fun x => (x : ZMod (p ^ k))) a b ≤
      (if k ≤ (Nat.dist a b).factorization p then (1 : ℝ) else 0) -
      (if k ≤ (a + b).factorization p then (1 : ℝ) else 0) := by
    simpa only [primeGram_natCast_eq_iff_dvd_dist, primeGram_natCast_eq_neg_iff,
      hp.pow_dvd_iff_le_factorization (ne_of_gt (Nat.dist_pos_of_ne hab)),
      hp.pow_dvd_iff_le_factorization (show a + b ≠ 0 by omega)] using
        (primeGram_level_le_indicators (q := p ^ k) ha hb)
  have hsum : (∑ k ∈ Finset.range (gramLimit A p + 1),
      levelGram A (fun x => (x : ZMod (p ^ k))) a b) ≤
        ((Nat.dist a b).factorization p : ℝ) - ((a + b).factorization p : ℝ) := by
    calc
      _ ≤ ∑ k ∈ Finset.range (gramLimit A p + 1),
          ((if k ≤ (Nat.dist a b).factorization p then (1 : ℝ) else 0) -
          (if k ≤ (a + b).factorization p then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun k _ => hlev k
      _ = (min (gramLimit A p) ((Nat.dist a b).factorization p) : ℝ) -
          ((a + b).factorization p : ℝ) := by
        rw [Finset.sum_sub_distrib, primeGram_count_le, primeGram_count_le,
          min_eq_right hs]
        push_cast
        ring
      _ ≤ _ := sub_le_sub_right (by exact_mod_cast (min_le_right
        (gramLimit A p) ((Nat.dist a b).factorization p))) _
  calc
    primeGram A p a b ≤ Real.log p *
        (((Nat.dist a b).factorization p : ℝ) - ((a + b).factorization p : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (primeGram_log_nonneg hp)
    _ = _ := by ring

/-- The diagonal of the prime kernel is nonnegative. -/
theorem primeGram_diag_nonneg {A : Finset ℕ} {p a : ℕ}
    (hp : p.Prime) (ha : a ∈ A) : 0 ≤ primeGram A p a a := by
  exact mul_nonneg (primeGram_log_nonneg hp)
    (Finset.sum_nonneg fun k _ => levelGram_diag_nonneg A _ ha)

private theorem primeGram_level_diag_le_of_max {A : Finset ℕ} {p a b : ℕ}
    (hp : p.Prime) (ha : a ∈ A) (hb : b ∈ A) (ha0 : 0 < a)
    (hmax : ∀ z ∈ A, (a + z).factorization p ≤ (a + b).factorization p) (k : ℕ) :
    levelGram A (fun x => (x : ZMod (p ^ k))) a a ≤
      max (-(levelGram A (fun x => (x : ZMod (p ^ k))) a b)) 0 := by
  rw [levelGram_diag A _ ha, levelGram_negativePart A _ ha hb]
  by_cases hc : (a : ZMod (p ^ k)) ≠ -(a : ZMod (p ^ k)) ∧
      -(a : ZMod (p ^ k)) ∈ A.image (fun x : ℕ => (x : ZMod (p ^ k)))
  · rw [if_pos hc]
    obtain ⟨z, hz, hzρ⟩ := Finset.mem_image.mp hc.2
    have haz : (a : ZMod (p ^ k)) = -(z : ZMod (p ^ k)) := by
      rw [hzρ, neg_neg]
    have hdiv := (primeGram_natCast_eq_neg_iff (p ^ k) a z).mp haz
    have hk : k ≤ (a + z).factorization p :=
      (hp.pow_dvd_iff_le_factorization (show a + z ≠ 0 by omega)).mp hdiv
    have hab : (a : ZMod (p ^ k)) = -(b : ZMod (p ^ k)) :=
      (primeGram_natCast_eq_neg_iff (p ^ k) a b).mpr
        ((hp.pow_dvd_iff_le_factorization (show a + b ≠ 0 by omega)).mpr
          (hk.trans (hmax z hz)))
    rw [if_pos ⟨hab, hc.1⟩]
  · rw [if_neg hc]
    split_ifs <;> norm_num

/-- One member of `A` witnesses a bound for every active diagonal level at once. -/
theorem primeGram_diag_le_cancellation_witness {A : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpos : ∀ a ∈ A, 0 < a) {a : ℕ} (ha : a ∈ A) :
    ∃ b ∈ A, primeGram A p a a ≤ cancellation p a b := by
  obtain ⟨b, hb, hmax⟩ :=
    Finset.exists_max_image A (fun b => (a + b).factorization p) ⟨a, ha⟩
  refine ⟨b, hb, ?_⟩
  calc
    primeGram A p a a ≤ Real.log p *
        ∑ k ∈ Finset.range (gramLimit A p + 1),
          max (-(levelGram A (fun x => (x : ZMod (p ^ k))) a b)) 0 := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => primeGram_level_diag_le_of_max hp ha hb (hpos a ha) hmax k)
        (primeGram_log_nonneg hp)
    _ = cancellation p a b :=
      primeGram_sum_level_negativePart hp ha hb (hpos a ha) (hpos b hb)

/-- A uniform row bound for cancellation also bounds the diagonal. In fact no
separate nonnegativity assumption on `β` is needed. -/
theorem primeGram_diag_le {A : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpos : ∀ a ∈ A, 0 < a) {a : ℕ} (ha : a ∈ A) {β : ℝ}
    (hcancel : ∀ b ∈ A, cancellation p a b ≤ β) : primeGram A p a a ≤ β := by
  obtain ⟨b, hb, h⟩ := primeGram_diag_le_cancellation_witness hp hpos ha
  exact h.trans (hcancel b hb)

/-- Switching by `primeSign` makes the entire prime kernel entrywise nonnegative. -/
theorem primeGram_switching {A : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpos : ∀ a ∈ A, 0 < a) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) :
    primeSign p a * primeSign p b * primeGram A p a b = |primeGram A p a b| := by
  have heq : primeSign p a * primeSign p b * primeGram A p a b =
      Real.log p * ∑ k ∈ Finset.range (gramLimit A p + 1),
        |levelGram A (fun x => (x : ZMod (p ^ k))) a b| := by
    unfold primeGram
    simp_rw [← primeGram_level_switching hp hpos ha hb]
    rw [← Finset.mul_sum]
    ring
  have hn : 0 ≤ primeSign p a * primeSign p b * primeGram A p a b := by
    rw [heq]
    exact mul_nonneg (primeGram_log_nonneg hp) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rcases primeGram_sign_product p a b with hs | hs
  · rw [hs, one_mul] at hn ⊢
    exact (abs_of_nonneg hn).symm
  · rw [hs, neg_one_mul] at hn ⊢
    exact (abs_of_nonpos (neg_nonneg.mp hn)).symm

/-- Positive cancellation forces opposite prime signs. -/
theorem primeGram_sign_mul_eq_neg_one_of_cancellation_pos {A : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpos : ∀ a ∈ A, 0 < a) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : 0 < cancellation p a b) :
    primeSign p a * primeSign p b = -1 := by
  rcases primeGram_sign_product p a b with hs | hs
  · have hsw := primeGram_switching hp hpos ha hb
    rw [hs, one_mul] at hsw
    have hg : 0 ≤ primeGram A p a b := hsw.symm ▸ abs_nonneg _
    rw [primeGram_cancellation hp hpos ha hb,
      max_eq_right (neg_nonpos.mpr hg)] at hc
    exact False.elim (lt_irrefl 0 hc)
  · exact hs

private theorem primeGram_level_fork {A : Finset ℕ} {p x y z : ℕ}
    (hp : p.Prime) (hpos : ∀ a ∈ A, 0 < a)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hval : (x + y).factorization p ≤ (x + z).factorization p)
    (hsign : primeSign p y * primeSign p z = 1) (k : ℕ) :
    max (-(levelGram A (fun a => (a : ZMod (p ^ k))) x y)) 0 ≤
      levelGram A (fun a => (a : ZMod (p ^ k))) y z := by
  have hn : 0 ≤ levelGram A (fun a => (a : ZMod (p ^ k))) y z := by
    have hsw := primeGram_level_switching hp hpos hy hz k
    rw [hsign, one_mul] at hsw
    rw [hsw]
    exact abs_nonneg _
  rw [levelGram_negativePart A _ hx hy]
  by_cases hc : (x : ZMod (p ^ k)) = -(y : ZMod (p ^ k)) ∧
      (x : ZMod (p ^ k)) ≠ -(x : ZMod (p ^ k))
  · rw [if_pos hc]
    have hx0 := hpos x hx
    have hk : k ≤ (x + y).factorization p :=
      (hp.pow_dvd_iff_le_factorization (show x + y ≠ 0 by omega)).mp
        ((primeGram_natCast_eq_neg_iff (p ^ k) x y).mp hc.1)
    have hxz : (x : ZMod (p ^ k)) = -(z : ZMod (p ^ k)) :=
      (primeGram_natCast_eq_neg_iff (p ^ k) x z).mpr
        ((hp.pow_dvd_iff_le_factorization (show x + z ≠ 0 by omega)).mpr
          (hk.trans hval))
    have hyz : (y : ZMod (p ^ k)) = (z : ZMod (p ^ k)) := by
      simpa only [neg_neg] using congrArg Neg.neg (hc.1.symm.trans hxz)
    have hys : (y : ZMod (p ^ k)) ≠ -(y : ZMod (p ^ k)) := by
      intro he
      apply hc.2
      calc
        (x : ZMod (p ^ k)) = -(y : ZMod (p ^ k)) := hc.1
        _ = (y : ZMod (p ^ k)) := he.symm
        _ = -(x : ZMod (p ^ k)) := by rw [hc.1, neg_neg]
    have hyo : (y : ZMod (p ^ k)) ≠ -(z : ZMod (p ^ k)) := by
      intro he
      exact hys (by simpa only [← hyz] using he)
    have hym : -(y : ZMod (p ^ k)) ∈ A.image (fun a : ℕ => (a : ZMod (p ^ k))) :=
      Finset.mem_image.mpr ⟨x, hx, hc.1⟩
    rw [levelGram_eq A _ hy hz, if_neg hys, if_neg hyo, if_pos ⟨hyz, hym⟩]
  · rw [if_neg hc]
    exact hn

/-- An ordered sum-valuation comparison transfers all negative `xy` levels to
positive `yz` levels. The sign hypothesis excludes any other negative `yz` levels. -/
theorem primeGram_cancellation_le_of_sum_factorization_le {A : Finset ℕ} {p x y z : ℕ}
    (hp : p.Prime) (hpos : ∀ a ∈ A, 0 < a)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hval : (x + y).factorization p ≤ (x + z).factorization p)
    (hsign : primeSign p y * primeSign p z = 1) :
    cancellation p x y ≤ primeGram A p y z := by
  calc
    cancellation p x y = Real.log p *
        ∑ k ∈ Finset.range (gramLimit A p + 1),
          max (-(levelGram A (fun a => (a : ZMod (p ^ k))) x y)) 0 :=
      (primeGram_sum_level_negativePart hp hx hy (hpos x hx) (hpos y hy)).symm
    _ ≤ primeGram A p y z :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => primeGram_level_fork hp hpos hx hy hz hval hsign k)
        (primeGram_log_nonneg hp)

/-- The three-point fork inequality. Pairwise distinctness is unnecessary:
positive cancellation already excludes `x = y` and `x = z`, and the conclusion
also holds when `y = z`. -/
theorem primeGram_fork {A : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpos : ∀ a ∈ A, 0 < a) {δ : ℝ} (hδ : 0 ≤ δ)
    {x y z : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : δ < cancellation p x y) (hxz : δ < cancellation p x z) :
    δ < primeGram A p y z := by
  have hxyσ := primeGram_sign_mul_eq_neg_one_of_cancellation_pos hp hpos hx hy (hδ.trans_lt hxy)
  have hxzσ := primeGram_sign_mul_eq_neg_one_of_cancellation_pos hp hpos hx hz (hδ.trans_lt hxz)
  have hxx : primeSign p x * primeSign p x = 1 := by
    rcases primeSign_eq_one_or_neg_one p x with h | h <;> rw [h] <;> norm_num
  have hyzσ : primeSign p y * primeSign p z = 1 := by
    calc
      _ = (primeSign p x * primeSign p x) * (primeSign p y * primeSign p z) := by
        rw [hxx, one_mul]
      _ = (primeSign p x * primeSign p y) * (primeSign p x * primeSign p z) := by ring
      _ = 1 := by rw [hxyσ, hxzσ]; norm_num
  rcases le_total ((x + y).factorization p) ((x + z).factorization p) with hval | hval
  · exact hxy.trans_le
      (primeGram_cancellation_le_of_sum_factorization_le hp hpos hx hy hz hval hyzσ)
  · have hzyσ : primeSign p z * primeSign p y = 1 := by rwa [mul_comm]
    have hcomp := primeGram_cancellation_le_of_sum_factorization_le hp hpos hx hz hy hval hzyσ
    rw [primeGram_comm A p z y] at hcomp
    exact hxz.trans_le hcomp

end

end Erdos126Proof
