import Submission.Radix

/-! The extension dictionary for the quotient guard and fine quadratic bin.
The two kinds of threshold test use weak inequalities, including at exact bin boundaries. -/

namespace Erdos138Construction

set_option autoImplicit false

private theorem dict_card_of_fibers {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (E : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x ∈ E, ∀ y ∈ E, f x = f y → g x = g y) :
    (E.image g).card ≤ (E.image f).card := by
  classical
  by_cases hE : E.Nonempty
  · obtain ⟨x₀, _⟩ := hE
    let decode (v : β) : γ := if hv : ∃ x ∈ E, f x = v then g hv.choose else g x₀
    apply Finset.card_le_card_of_surjOn decode
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨f x, Finset.mem_image_of_mem f hx, ?_⟩
    have hex : ∃ y ∈ E, f y = f x := ⟨x, hx, rfl⟩
    dsimp only [decode]
    rw [dif_pos hex]
    exact h hex.choose hex.choose_spec.1 x hx hex.choose_spec.2
  · simp [Finset.not_nonempty_iff_eq_empty.mp hE]

private theorem dict_card_pair {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (E : Finset α) (f : α → β) (g : α → γ) :
    (E.image (fun x => (f x, g x))).card ≤ (E.image f).card * (E.image g).card := by
  rw [← Finset.card_product]
  apply Finset.card_mono
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f hx, Finset.mem_image_of_mem g hx⟩

private theorem dict_card_slices {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (E : Finset α) (f : α → β) (g : α → γ) (n : ℕ)
    (h : ∀ v ∈ E.image f, ((E.filter (fun x => f x = v)).image g).card ≤ n) :
    (E.image g).card ≤ (E.image f).card * n := by
  let slice (v : β) := (E.filter (fun x => f x = v)).image g
  calc
    _ ≤ ((E.image f).biUnion slice).card := by
      apply Finset.card_mono
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_biUnion.mpr ⟨f x, Finset.mem_image_of_mem f hx,
        Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩
    _ ≤ ∑ v ∈ E.image f, (slice v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ E.image f, n := Finset.sum_le_sum h
    _ = _ := by simp

/-- Use real affine counting on the casts of integer tests. -/
private theorem int_affine_card (hc : AffineCounting) {α : Type} [DecidableEq α] {h d : ℕ}
    (E : Finset α) (a : Fin h → Fin d → ℤ) (b : Fin h → ℤ) (x : α → Fin d → ℤ) :
    (E.image (fun u j => decide (0 ≤ b j + ∑ i, a j i * x u i))).card ≤ (h+1)^(2*d+2) := by
  let a' (j : Fin h) (i : Fin d) := (a j i : ℝ)
  let b' (j : Fin h) := (b j : ℝ)
  let x' (u : α) (i : Fin d) := (x u i : ℝ)
  have he : (fun u j => decide (0 ≤ b j + ∑ i, a j i * x u i)) =
      (fun u => affineCode a' b' (x' u)) := by
    funext u j
    simp only [affineCode, a', b', x', ← Int.cast_mul, ← Int.cast_sum, ← Int.cast_add,
      Int.cast_nonneg_iff]
  rw [he]
  exact hc E a' b' x'

private def timeLine {k : ℕ} (t : Fin k) (a d : ℤ) : ℤ := a + (t.val : ℤ) * d

private theorem timeLine_bounds {k : ℕ} (t : Fin k) {D a d : ℤ} (hD : 0 < D)
    (ha : 0 ≤ a ∧ a < D) (hd : 0 ≤ d ∧ d < D) :
    0 ≤ timeLine t a d ∧ timeLine t a d < (k : ℤ) * D := by
  unfold timeLine
  refine ⟨add_nonneg ha.1 (mul_nonneg (Int.natCast_nonneg _) hd.1), ?_⟩
  have ht : (t.val : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast t.isLt
  calc
    _ < D + (t.val : ℤ) * D := add_lt_add_of_lt_of_le ha.2
      (mul_le_mul_of_nonneg_left hd.2.le (Int.natCast_nonneg _))
    _ = ((t.val : ℤ) + 1) * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht hD.le

/-- One wrap word, cut by `k(k+1)` integer thresholds in two variables. -/
private theorem dict_wrap_card (hc : AffineCounting) (k : ℕ) (E : Finset (ℕ × ℕ))
    (D : ℤ) (hD : 0 < D) (a d : ℕ × ℕ → ℤ) (c : Fin k → ℤ)
    (ha : ∀ x ∈ E, 0 ≤ a x ∧ a x < D) (hd : ∀ x ∈ E, 0 ≤ d x ∧ d x < D)
    (hcarry : ∀ t, -D < c t ∧ c t < D) :
    (E.image (fun x t => (timeLine t (a x) (d x) + c t) / D)).card ≤ (k+1)^12 := by
  let e : Fin k × Fin (k+1) ≃ Fin (k*(k+1)) := finProdFinEquiv
  let A (j : Fin (k*(k+1))) : Fin 2 → ℤ := ![1, ((e.symm j).1.val : ℤ)]
  let b (j : Fin (k*(k+1))) : ℤ := c (e.symm j).1 - ((e.symm j).2.val : ℤ) * D
  let x (ad : ℕ × ℕ) : Fin 2 → ℤ := ![a ad, d ad]
  let code (ad : ℕ × ℕ) (j : Fin (k*(k+1))) : Bool :=
    decide (0 ≤ b j + ∑ i, A j i * x ad i)
  let w (ad : ℕ × ℕ) (t : Fin k) := (timeLine t (a ad) (d ad) + c t) / D
  have hrange (ad : ℕ × ℕ) (had : ad ∈ E) (t : Fin k) : -1 ≤ w ad t ∧ w ad t ≤ (k : ℤ) := by
    have hV := timeLine_bounds t hD (ha ad had) (hd ad had)
    have ht := hcarry t
    dsimp only [w]
    constructor
    · rw [Int.le_ediv_iff_mul_le hD]
      linarith only [hV.1, ht.1]
    · have hb : (timeLine t (a ad) (d ad) + c t) / D < (k : ℤ) + 1 := by
        rw [Int.ediv_lt_iff_lt_mul hD]
        linarith only [hV.2, ht.2]
      omega
  have htest (ad : ℕ × ℕ) (t : Fin k) (u : Fin (k+1)) :
      code ad (e (t, u)) = decide ((u.val : ℤ) ≤ w ad t) := by
    simp only [code, w, decide_eq_decide, Int.le_ediv_iff_mul_le hD, b, A, x,
      e.symm_apply_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, timeLine]
    constructor <;> intro h <;> linarith only [h]
  calc
    _ = (E.image w).card := rfl
    _ ≤ (E.image code).card := by
      apply dict_card_of_fibers
      intro ad had ad' had' h
      funext t
      have hl := hrange ad had t
      have hr := hrange ad' had' t
      have ht (z : ℤ) (hz : 0 ≤ z) (hz' : z ≤ (k : ℤ)) :
          z ≤ w ad t ↔ z ≤ w ad' t := by
        let u : Fin (k+1) := ⟨z.toNat, by omega⟩
        have hu : (u.val : ℤ) = z := Int.toNat_of_nonneg hz
        have hh := congrFun h (e (t, u))
        rwa [htest, htest, decide_eq_decide, hu] at hh
      by_contra hne
      obtain hlt | hgt := lt_or_gt_of_ne hne
      · exact (not_le_of_gt hlt) ((ht _ (by omega) hr.2).mpr le_rfl)
      · exact (not_le_of_gt hgt) ((ht _ (by omega) hl.2).mp le_rfl)
    _ ≤ (k*(k+1)+1)^6 := int_affine_card hc E A b x
    _ ≤ ((k+1)^2)^6 := Nat.pow_le_pow_left (by nlinarith) _
    _ = (k+1)^12 := by rw [← pow_mul]

/-- A perturbation smaller than the denominator moves an integer quotient by at most one. -/
private theorem div_near {D a u : ℤ} (hD : 0 < D) (hu : |u| < D) :
    a / D - 1 ≤ (a + u) / D ∧ (a + u) / D ≤ a / D + 1 := by
  have ⟨hlo, hhi⟩ := abs_lt.mp hu
  have hl := Int.ediv_le_ediv hD (show a - D * 1 ≤ a + u by linarith)
  have hr := Int.ediv_le_ediv hD (show a + u ≤ a + D * 1 by linarith)
  rw [Int.sub_mul_ediv_left _ _ hD.ne'] at hl
  rw [Int.add_mul_ediv_left _ _ hD.ne'] at hr
  exact ⟨hl, hr⟩

private def quadError {m k : ℕ} (c : Fin m → Fin k → ℤ)
    (a d : Fin m → ℤ) (t : Fin k) : ℤ :=
  2 * ∑ i, timeLine t (a i) (d i) * c i t

private def liftedBin {m k : ℕ} (D J : ℤ) (nom : Fin k → ℤ) (c : Fin m → Fin k → ℤ)
    (a d : Fin m → ℤ) (t : Fin k) : ℤ :=
  J * (nom t + quadError c a d t) / D

/-- With the nominal word fixed, two thresholds per time suffice. The affine
variables are the `m` start residues and the `m` slope residues. -/
private theorem dict_bin_card (hc : AffineCounting) {m k : ℕ} (E : Finset (ℕ × ℕ))
    (D J : ℤ) (hD : 0 < D) (nom : Fin k → ℤ) (c : Fin m → Fin k → ℤ)
    (a d : ℕ × ℕ → Fin m → ℤ)
    (hsmall : ∀ x ∈ E, ∀ t, |J * quadError c (a x) (d x) t| < D) :
    (E.image (fun x => liftedBin D J nom c (a x) (d x))).card ≤ (k*2+1)^(2*(m*2)+2) := by
  let tests : Fin k × Fin 2 ≃ Fin (k*2) := finProdFinEquiv
  let coords : Fin m × Fin 2 ≃ Fin (m*2) := finProdFinEquiv
  let z (t : Fin k) := J * nom t / D
  let A (j : Fin (k*2)) (i : Fin (m*2)) : ℤ :=
    let t := (tests.symm j).1
    let v := coords.symm i
    2 * J * c v.1 t * (if v.2 = 0 then 1 else (t.val : ℤ))
  let b (j : Fin (k*2)) : ℤ :=
    let t := (tests.symm j).1
    J * nom t - D * (z t + ((tests.symm j).2.val : ℤ))
  let x (ad : ℕ × ℕ) (i : Fin (m*2)) : ℤ :=
    let v := coords.symm i
    if v.2 = 0 then a ad v.1 else d ad v.1
  let code (ad : ℕ × ℕ) (j : Fin (k*2)) : Bool :=
    decide (0 ≤ b j + ∑ i, A j i * x ad i)
  let w (ad : ℕ × ℕ) := liftedBin D J nom c (a ad) (d ad)
  have hrange (ad : ℕ × ℕ) (had : ad ∈ E) (t : Fin k) :
      z t - 1 ≤ w ad t ∧ w ad t ≤ z t + 1 := by
    simpa only [z, w, liftedBin, mul_add] using div_near hD (hsmall ad had t)
  have hlin (ad : ℕ × ℕ) (t : Fin k) (u : Fin 2) :
      (∑ i, A (tests (t, u)) i * x ad i) = J * quadError c (a ad) (d ad) t := by
    rw [← coords.sum_comp (fun i => A (tests (t, u)) i * x ad i), Fintype.sum_prod_type]
    simp only [A, x, tests.symm_apply_apply, coords.symm_apply_apply, Fin.sum_univ_two,
      if_true, Ne.symm Fin.zero_ne_one, if_false, mul_one, quadError, ← mul_assoc,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold timeLine
    ring
  have htest (ad : ℕ × ℕ) (t : Fin k) (u : Fin 2) :
      code ad (tests (t, u)) = decide (z t + (u.val : ℤ) ≤ w ad t) := by
    simp only [code, hlin, w, decide_eq_decide, liftedBin, Int.le_ediv_iff_mul_le hD,
      b, tests.symm_apply_apply]
    constructor <;> intro h <;> linarith only [h]
  calc
    _ = (E.image w).card := rfl
    _ ≤ (E.image code).card := by
      apply dict_card_of_fibers
      intro ad had ad' had' h
      funext t
      have h₁ := hrange ad had t
      have h₂ := hrange ad' had' t
      have h₀ := congrFun h (tests (t, 0))
      have h₃ := congrFun h (tests (t, 1))
      simp only [htest, decide_eq_decide, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, add_zero] at h₀ h₃
      omega
    _ ≤ _ := int_affine_card hc E A b x

/- Quotients and the fixed low datum. -/

private abbrev DictDatum (p : Data) :=
  (Fin p.m → ℤ) × (Fin p.m → ℤ) × (Fin p.m → Fin p.k → ℤ)

private def dictCarry (p : Data) (i a d t : ℕ) : ℤ :=
  (((a % p.B ^ i + t * (d % p.B ^ i)) / p.B ^ i : ℕ) : ℤ)

private theorem dict_F_add (p : Data) (hB : 0 < p.B) (i a d t : ℕ) :
    p.F i (a + t*d) = p.F i a + (t : ℤ) * p.F i d + dictCarry p i a d t := by
  let b := p.B ^ i
  have hb : 0 < b := pow_pos hB i
  have hs : a + t*d = (a % b + t * (d % b)) + b * (a / b + t * (d / b)) := by
    calc
      _ = (a % b + b * (a / b)) + t * (d % b + b * (d / b)) := by
        simp only [Nat.mod_add_div]
      _ = _ := by ring
  change (((a + t*d) / b : ℕ) : ℤ) =
    (↑(a / b) : ℤ) + (t : ℤ) * ↑(d / b) + ↑((a % b + t * (d % b)) / b)
  rw [hs, Nat.add_mul_div_left _ _ hb]
  push_cast
  ac_rfl

private theorem dict_carry_bounds (p : Data) (hB : 0 < p.B) (i a d t : ℕ) :
    0 ≤ dictCarry p i a d t ∧ dictCarry p i a d t ≤ (t : ℤ) := by
  let b := p.B ^ i
  have hb : 0 < b := pow_pos hB i
  have hlt : a % b + t * (d % b) < (t + 1) * b := by
    calc
      _ < b + t*b := Nat.add_lt_add_of_lt_of_le (Nat.mod_lt a hb)
        (Nat.mul_le_mul_left t (Nat.mod_lt d hb).le)
      _ = _ := by ring
  refine ⟨Int.natCast_nonneg _, ?_⟩
  exact Int.ofNat_le.mpr (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr hlt))

private theorem dict_L_add (p : Data) (hB : 0 < p.B) (i a d t : ℕ) :
    p.L i (a + t*d) = (p.L i a + (t : ℤ) * p.L i d + dictCarry p i a d t) % (p.M : ℤ) := by
  unfold Data.L
  rw [dict_F_add p hB]
  exact (((Int.mod_modEq (p.F i a) _).add
    ((Int.mod_modEq (p.F i d) _).mul_left (t : ℤ))).add Int.ModEq.rfl).symm.eq

private theorem dict_top_zero (p : Data) (hB : 0 < p.B) (hk : 2 ≤ p.k) {a d : ℕ}
    (hf : Fits p.N p.k a d) (t : Fin p.k) :
    p.F p.m a = 0 ∧ p.F p.m d = 0 ∧ dictCarry p p.m a d t.val = 0 := by
  have fzero {n : ℕ} (hn : n < p.N) : p.F p.m n = 0 :=
    congrArg (fun x : ℕ => (x : ℤ)) (Nat.div_eq_of_lt hn)
  have hstep : d ≤ (p.k - 1) * d := by
    simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ p.k - 1 by omega)
  have ht : t.val ≤ p.k - 1 := by have := t.isLt; omega
  have ha := fzero ((Nat.le_add_right _ _).trans_lt hf.2)
  have hd := fzero ((hstep.trans (Nat.le_add_left _ _)).trans_lt hf.2)
  have hn := fzero ((Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt hf.2)
  have hc := dict_F_add p hB p.m a d t.val
  rw [hn, ha, hd, mul_zero, add_zero, zero_add] at hc
  exact ⟨ha, hd, hc.symm⟩

/-- Extend the three pieces of the low datum by zero at the top place. -/
private def padLow {m : ℕ} (u : Fin m → ℤ) (i : ℕ) : ℤ :=
  if hi : i < m then u ⟨i, hi⟩ else 0

private theorem dict_padded_datum (p : Data) (hB : 0 < p.B) (hk : 2 ≤ p.k)
    {a d : ℕ} (hf : Fits p.N p.k a d) {r : DictDatum p} (hr : p.datum a d = r)
    (i : ℕ) (hi : i ≤ p.m) (t : Fin p.k) :
    p.L i a = padLow r.1 i ∧ p.L i d = padLow r.2.1 i ∧
      dictCarry p i a d t.val = padLow (fun j => r.2.2 j t) i := by
  by_cases hj : i < p.m
  · let j : Fin p.m := ⟨i, hj⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [padLow, dif_pos hj, j, Data.datum, Data.low] using
        congrArg (fun z : DictDatum p => z.1 j) hr
    · simpa only [padLow, dif_pos hj, j, Data.datum, Data.low] using
        congrArg (fun z : DictDatum p => z.2.1 j) hr
    · simpa only [padLow, dif_pos hj, j, Data.datum, dictCarry] using
        congrArg (fun z : DictDatum p => z.2.2 j t) hr
  · have he : i = p.m := by omega
    subst i
    obtain ⟨ha, hd, hc⟩ := dict_top_zero p hB hk hf t
    simp only [padLow, lt_irrefl, dite_false, Data.L, ha, hd, hc, Int.zero_emod, and_self]

private def knownLow (p : Data) (r : DictDatum p) (i : ℕ) (t : Fin p.k) : ℤ :=
  (padLow r.1 i + (t.val : ℤ) * padLow r.2.1 i + padLow (fun j => r.2.2 j t) i) % (p.M : ℤ)

private theorem dict_L_known (p : Data) (hB : 0 < p.B) (hk : 2 ≤ p.k)
    {a d : ℕ} (hf : Fits p.N p.k a d) {r : DictDatum p} (hr : p.datum a d = r)
    (i : ℕ) (hi : i ≤ p.m) (t : Fin p.k) :
    p.L i (a + t.val*d) = knownLow p r i t := by
  obtain ⟨ha, hd, hc⟩ := dict_padded_datum p hB hk hf hr i hi t
  rw [dict_L_add p hB, ha, hd, hc, knownLow]

private abbrev differencer (p : Data) (Q : ℕ) : ℤ := (p.B % Q : ℕ)
private abbrev wrapMod (p : Data) (Q : ℕ) : ℤ := (p.M : ℤ) * Q
private abbrev binDenom (p : Data) (Q : ℕ) : ℤ := (p.M : ℤ)^2 * Q
private abbrev numBins (p : Data) (Q : ℕ) : ℤ := (p.k : ℤ) * Q
private abbrev guardBase (p : Data) : ℤ := (p.k : ℤ) - 1
private abbrev guardMod (p : Data) : ℤ := (guardBase p)^p.m

private def diffCarry (p : Data) (Q : ℕ) (r : DictDatum p) (i : Fin p.m) (t : Fin p.k) : ℤ :=
  padLow (fun j => r.2.2 j t) i.val -
    differencer p Q * padLow (fun j => r.2.2 j t) (i.val+1)

private def diffLow (p : Data) (Q : ℕ) (r : DictDatum p) (i : Fin p.m) (t : Fin p.k) : ℤ :=
  knownLow p r i.val t - differencer p Q * knownLow p r (i.val+1) t

private theorem dict_diffCarry_bounds (p : Data) (Q : ℕ) (hB : 0 < p.B) (hk : 2 ≤ p.k)
    (hQ : 0 < Q) {a d : ℕ} (hf : Fits p.N p.k a d) {r : DictDatum p} (hr : p.datum a d = r)
    (i : Fin p.m) (t : Fin p.k) : |diffCarry p Q r i t| ≤ (p.k : ℤ)*Q := by
  have hc₁ := (dict_padded_datum p hB hk hf hr i.val i.isLt.le t).2.2
  have hc₂ := (dict_padded_datum p hB hk hf hr (i.val+1) i.isLt t).2.2
  have h₁ := dict_carry_bounds p hB i.val a d t.val
  have h₂ := dict_carry_bounds p hB (i.val+1) a d t.val
  have he₀ : 0 ≤ differencer p Q := Int.natCast_nonneg _
  have he₁ : differencer p Q ≤ (Q : ℤ) := by exact_mod_cast (Nat.mod_lt p.B hQ).le
  have ht : (t.val : ℤ) ≤ (p.k : ℤ) := by exact_mod_cast t.isLt.le
  have hp : 0 ≤ differencer p Q * dictCarry p (i.val+1) a d t.val := mul_nonneg he₀ h₂.1
  have hp' : differencer p Q * dictCarry p (i.val+1) a d t.val ≤ (p.k : ℤ)*Q := by
    have := mul_le_mul he₁ (h₂.2.trans ht) h₂.1 (Int.natCast_nonneg Q)
    simpa only [mul_comm (Q : ℤ)] using this
  have hq : (p.k : ℤ) ≤ (p.k : ℤ)*Q := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show (1 : ℤ) ≤ Q by exact_mod_cast hQ) (Int.natCast_nonneg p.k)
  rw [diffCarry, ← hc₁, ← hc₂, abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, hp, hp', hq, ht]

private theorem dict_G_add (p : Data) (Q : ℕ) (hB : 0 < p.B) (hk : 2 ≤ p.k)
    {a d : ℕ} (hf : Fits p.N p.k a d) {r : DictDatum p} (hr : p.datum a d = r)
    (i : Fin p.m) (t : Fin p.k) :
    p.G Q i.val (a + t.val*d) = p.G Q i.val a + (t.val : ℤ)*p.G Q i.val d + diffCarry p Q r i t := by
  have hc₁ := (dict_padded_datum p hB hk hf hr i.val i.isLt.le t).2.2
  have hc₂ := (dict_padded_datum p hB hk hf hr (i.val+1) i.isLt t).2.2
  unfold Data.G diffCarry
  rw [dict_F_add p hB, dict_F_add p hB, hc₁, hc₂]
  ring

private def gRes (p : Data) (Q n : ℕ) (i : Fin p.m) : ℤ := p.G Q i.val n % wrapMod p Q

private def wrapWord (p : Data) (Q : ℕ) (r : DictDatum p) (ad : ℕ × ℕ)
    (i : Fin p.m) (t : Fin p.k) : ℤ :=
  (timeLine t (gRes p Q ad.1 i) (gRes p Q ad.2 i) + diffCarry p Q r i t) / wrapMod p Q

/-- Splitting both coefficients of a shifted line gives its exact quotient and residue. -/
private theorem affine_divmod {g a d s c D : ℤ} (hD : D ≠ 0) (hg : g = a+s*d+c) :
    g / D = a / D + s*(d / D) + (a%D+s*(d%D)+c) / D ∧
      g % D = (a%D+s*(d%D)+c) - D*((a%D+s*(d%D)+c) / D) := by
  have hs : g = (a%D+s*(d%D)+c) + D*(a / D + s*(d / D)) := by
    calc
      _ = (a%D + D*(a/D)) + s*(d%D + D*(d/D)) + c := by
        simpa only [Int.emod_add_mul_ediv] using hg
      _ = _ := by ring
  constructor
  · rw [hs, Int.add_mul_ediv_left _ _ hD, add_comm]
  · rw [hs, Int.add_mul_emod_self_left]
    exact Int.emod_def _ _

private theorem dict_quot_res (p : Data) (Q : ℕ) (hB : 0 < p.B) (hk : 2 ≤ p.k)
    (hD : wrapMod p Q ≠ 0) (ad : ℕ × ℕ) (hf : Fits p.N p.k ad.1 ad.2)
    {r : DictDatum p} (hr : p.datum ad.1 ad.2 = r) (i : Fin p.m) (t : Fin p.k) :
    p.G Q i.val (ad.1 + t.val*ad.2) / wrapMod p Q = p.G Q i.val ad.1 / wrapMod p Q +
      (t.val : ℤ)*(p.G Q i.val ad.2 / wrapMod p Q) + wrapWord p Q r ad i t ∧
    p.X Q i.val (ad.1 + t.val*ad.2) = timeLine t (gRes p Q ad.1 i) (gRes p Q ad.2 i) +
      diffCarry p Q r i t - wrapMod p Q * wrapWord p Q r ad i t :=
  affine_divmod hD (dict_G_add p Q hB hk hf hr i t)

private theorem dict_line_mod_low (p : Data) (Q : ℕ) (hB : 0 < p.B) (hk : 2 ≤ p.k)
    (ad : ℕ × ℕ) (hf : Fits p.N p.k ad.1 ad.2) {r : DictDatum p} (hr : p.datum ad.1 ad.2 = r)
    (i : Fin p.m) (t : Fin p.k) :
    timeLine t (gRes p Q ad.1 i) (gRes p Q ad.2 i) + diffCarry p Q r i t ≡
      diffLow p Q r i t [ZMOD (p.M : ℤ)] := by
  have hres (n : ℕ) : gRes p Q n i ≡ p.G Q i.val n [ZMOD (p.M : ℤ)] :=
    (Int.mod_modEq _ (wrapMod p Q)).of_dvd (dvd_mul_right (p.M : ℤ) (Q : ℤ))
  have hline := ((hres ad.1).add ((hres ad.2).mul_left (t.val : ℤ))).add
    (Int.ModEq.rfl (a := diffCarry p Q r i t))
  rw [← dict_G_add p Q hB hk hf hr i t] at hline
  refine hline.trans ?_
  unfold Data.G diffLow
  rw [← dict_L_known p hB hk hf hr i.val i.isLt.le t,
    ← dict_L_known p hB hk hf hr (i.val+1) i.isLt t]
  exact ((Int.mod_modEq _ _).sub ((Int.mod_modEq _ _).mul_left (differencer p Q))).symm

/- Recovering the guard and bin from a small number of parameters. -/

private def guardAggregate (p : Data) (Q n : ℕ) : ℤ :=
  ∑ i : Fin p.m, (guardBase p)^i.val * (p.G Q i.val n / wrapMod p Q)

private def guardResidue (p : Data) (Q n : ℕ) : ℤ := guardAggregate p Q n % guardMod p

private def guardDecode (p : Data) (a d : ℤ) (w : Fin p.m → Fin p.k → ℤ) (t : Fin p.k) : ℤ :=
  (timeLine t a d + ∑ i, (guardBase p)^i.val * w i t) % guardMod p

/-- Only two scalar residues besides the wrap words contribute to the quotient guard. -/
private theorem dict_guard_decode (p : Data) (Q : ℕ) (hB : 0 < p.B) (hk : 2 ≤ p.k)
    (hD : wrapMod p Q ≠ 0) (ad : ℕ × ℕ) (hf : Fits p.N p.k ad.1 ad.2)
    {r : DictDatum p} (hr : p.datum ad.1 ad.2 = r) (t : Fin p.k) :
    p.guard Q (ad.1 + t.val*ad.2) =
      guardDecode p (guardResidue p Q ad.1) (guardResidue p Q ad.2) (wrapWord p Q r ad) t := by
  let a := guardAggregate p Q ad.1
  let d := guardAggregate p Q ad.2
  let w := ∑ i : Fin p.m, (guardBase p)^i.val * wrapWord p Q r ad i t
  calc
    _ = (a + (t.val : ℤ)*d + w) % guardMod p := by
      unfold Data.guard
      congr 1
      simp only [guardAggregate, a, d, w, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [(dict_quot_res p Q hB hk hD ad hf hr i t).1]
      ring
    _ = _ := (((Int.mod_modEq a _).add ((Int.mod_modEq d _).mul_left (t.val : ℤ))).add
      (Int.ModEq.rfl (a := w))).symm.eq

private def polyCoeffs (p : Data) (Q : ℕ) (ad : ℕ × ℕ) : ℤ × ℤ × ℤ :=
  (∑ i, (gRes p Q ad.1 i)^2,
   ∑ i, 2 * gRes p Q ad.1 i * gRes p Q ad.2 i,
   ∑ i, (gRes p Q ad.2 i)^2)

private def polyResidues (p : Data) (Q : ℕ) (ad : ℕ × ℕ) : ℤ × ℤ × ℤ :=
  let h := polyCoeffs p Q ad
  (h.1 % binDenom p Q, h.2.1 % binDenom p Q, h.2.2 % binDenom p Q)

private def polyEval (v : ℤ × ℤ × ℤ) (t : ℤ) : ℤ := v.1 + t*v.2.1 + t^2*v.2.2

private theorem dict_poly_mod (p : Data) (Q : ℕ) (ad : ℕ × ℕ) (t : Fin p.k) :
    (∑ i, (timeLine t (gRes p Q ad.1 i) (gRes p Q ad.2 i))^2) ≡
      polyEval (polyResidues p Q ad) (t.val : ℤ) [ZMOD binDenom p Q] := by
  calc
    _ = polyEval (polyCoeffs p Q ad) (t.val : ℤ) := by
      simp only [polyEval, polyCoeffs, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by unfold timeLine; ring)
    _ ≡ _ [ZMOD binDenom p Q] :=
      (((Int.mod_modEq _ _).add ((Int.mod_modEq _ _).mul_left (t.val : ℤ))).add
        ((Int.mod_modEq _ _).mul_left ((t.val : ℤ)^2))).symm

private def nominalNum (p : Data) (Q : ℕ) (r : DictDatum p)
    (w : Fin p.m → Fin p.k → ℤ) (v : ℤ × ℤ × ℤ) (t : Fin p.k) : ℤ :=
  polyEval v (t.val : ℤ) + (∑ i, (diffCarry p Q r i t)^2) -
    2 * wrapMod p Q * ∑ i, w i t * diffLow p Q r i t

private theorem square_wrap_mod {M Q v c w l : ℤ} (hl : v+c ≡ l [ZMOD M]) :
    (v+c-M*Q*w)^2 ≡ v^2 + 2*v*c + c^2 - 2*(M*Q)*w*l [ZMOD M^2*Q] := by
  obtain ⟨z, hz⟩ := hl.dvd
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-2*w*z - Q*w^2, ?_⟩
  calc
    _ = -(2*(M*Q)*w*(l-(v+c))) - (M*Q)^2*w^2 := by ring
    _ = _ := by rw [hz]; ring

/-- The quadratic identity modulo the integer common denominator. Its only
unknown summand after the coarse code is fixed is the cross term `quadError`. -/
private theorem dict_numerator_mod (p : Data) (Q : ℕ) (hB : 0 < p.B) (hk : 2 ≤ p.k)
    (hD : wrapMod p Q ≠ 0) (ad : ℕ × ℕ) (hf : Fits p.N p.k ad.1 ad.2)
    {r : DictDatum p} (hr : p.datum ad.1 ad.2 = r) (t : Fin p.k) :
    (∑ i : Fin p.m, (p.X Q i.val (ad.1+t.val*ad.2))^2) ≡
      nominalNum p Q r (wrapWord p Q r ad) (polyResidues p Q ad) t +
        quadError (diffCarry p Q r) (gRes p Q ad.1) (gRes p Q ad.2) t [ZMOD binDenom p Q] := by
  let V (i : Fin p.m) := timeLine t (gRes p Q ad.1 i) (gRes p Q ad.2 i)
  let c (i : Fin p.m) := diffCarry p Q r i t
  let w (i : Fin p.m) := wrapWord p Q r ad i t
  let l (i : Fin p.m) := diffLow p Q r i t
  let D := wrapMod p Q
  let T := (∑ i, c i ^ 2) - 2 * D * ∑ i, w i * l i
  let error := quadError (diffCarry p Q r) (gRes p Q ad.1) (gRes p Q ad.2) t
  calc
    _ ≡ (∑ i, (V i^2 + 2*V i*c i + c i^2 - 2*D*w i*l i)) [ZMOD binDenom p Q] := by
      apply Int.ModEq.sum
      intro i _
      rw [(dict_quot_res p Q hB hk hD ad hf hr i t).2]
      exact square_wrap_mod (dict_line_mod_low p Q hB hk ad hf hr i t)
    _ = (∑ i, V i^2) + T + error := by
      simp only [T, error, quadError, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, ← mul_assoc, V, c]
      abel
    _ ≡ _ [ZMOD binDenom p Q] := by
      have hm := ((dict_poly_mod p Q ad t).add (Int.ModEq.rfl (a := T))).add
        (Int.ModEq.rfl (a := error))
      unfold nominalNum
      simpa only [T, ← add_sub_assoc, add_assoc] using hm

private theorem bin_congr_of_num {A B D J : ℤ} (hD : D ≠ 0) (h : A ≡ B [ZMOD D]) :
    (J*A / D) % J = (J*B / D) % J := by
  obtain ⟨u, hu⟩ := Int.modEq_iff_add_fac.mp h
  rw [hu, mul_add, show J*(D*u) = D*(J*u) by ring, Int.add_mul_ediv_left _ _ hD]
  exact (Int.add_mul_emod_self_left _ _ _).symm

private theorem dict_bin_decode (p : Data) (Q : ℕ) (hB : 0 < p.B) (hk : 2 ≤ p.k)
    (hD : wrapMod p Q ≠ 0) (hden : binDenom p Q ≠ 0) (hQ : 0 < (Q : ℤ))
    (ad : ℕ × ℕ) (hf : Fits p.N p.k ad.1 ad.2) {r : DictDatum p} (hr : p.datum ad.1 ad.2 = r)
    (t : Fin p.k) :
    p.bin Q (ad.1+t.val*ad.2) = (liftedBin (binDenom p Q) (numBins p Q)
      (nominalNum p Q r (wrapWord p Q r ad) (polyResidues p Q ad)) (diffCarry p Q r)
      (gRes p Q ad.1) (gRes p Q ad.2) t) % numBins p Q := by
  let A := ∑ i : Fin p.m, (p.X Q i.val (ad.1 + t.val*ad.2))^2
  calc
    _ = (numBins p Q * A / binDenom p Q) % numBins p Q := by
      change (((p.k : ℤ)*A) / (p.M : ℤ)^2) % numBins p Q = _
      rw [show numBins p Q * A = (Q : ℤ) * ((p.k : ℤ)*A) by unfold numBins; ring,
        show binDenom p Q = (Q : ℤ) * (p.M : ℤ)^2 by unfold binDenom; ring,
        Int.mul_ediv_mul_of_pos _ _ hQ]
    _ = _ := bin_congr_of_num hden (dict_numerator_mod p Q hB hk hD ad hf hr t)

/-- The scaled cross term is strictly smaller than the common denominator. -/
private theorem dict_error_bound {m k : ℕ} {M Q : ℤ} (hM : 0 < M) (hQ : 0 < Q)
    (hsmall : 2*(m : ℤ)*(k : ℤ)^3*Q^2 < M) (c : Fin m → Fin k → ℤ)
    (a d : Fin m → ℤ) (t : Fin k)
    (ha : ∀ i, 0 ≤ a i ∧ a i < M*Q) (hd : ∀ i, 0 ≤ d i ∧ d i < M*Q)
    (hc : ∀ i, |c i t| ≤ (k : ℤ)*Q) :
    |((k : ℤ)*Q) * quadError c a d t| < M^2*Q := by
  let V (i : Fin m) := timeLine t (a i) (d i)
  let L := (k : ℤ)*(M*Q)*((k : ℤ)*Q)
  have hD := mul_pos hM hQ
  have hk₀ : 0 ≤ (k : ℤ) := Int.natCast_nonneg _
  have hs : |∑ i, V i * c i t| ≤ (m : ℤ)*L := by
    calc
      _ ≤ ∑ i, |V i * c i t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, L := by
        apply Finset.sum_le_sum
        intro i _
        have hv := timeLine_bounds t hD (ha i) (hd i)
        rw [abs_mul, abs_of_nonneg hv.1]
        exact mul_le_mul hv.2.le (hc i) (abs_nonneg _) (mul_nonneg hk₀ hD.le)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Int.nsmul_eq_mul]
  have hcoeff : 0 ≤ (k : ℤ)*Q*2 := mul_nonneg (mul_nonneg hk₀ hQ.le) (by decide)
  calc
    _ = ((k : ℤ)*Q*2) * |∑ i, V i * c i t| := by
      unfold quadError
      rw [← mul_assoc, abs_mul, abs_of_nonneg hcoeff]
    _ ≤ ((k : ℤ)*Q*2) * ((m : ℤ)*L) := mul_le_mul_of_nonneg_left hs hcoeff
    _ = (2*(m : ℤ)*(k : ℤ)^3*Q^2) * (M*Q) := by unfold L; ring
    _ < M*(M*Q) := mul_lt_mul_of_pos_right hsmall hD
    _ = _ := by ring

/- Counting the coarse code and each of its slices. -/

private theorem dict_residue_card {α : Type*} (E : Finset α) (f : α → ℤ) {n : ℕ}
    (hn : 0 < n) : (E.image (fun ad => f ad % (n : ℤ))).card ≤ n := by
  have h : 0 < (n : ℤ) := by exact_mod_cast hn
  calc
    _ ≤ (Finset.Ico 0 (n : ℤ)).card := by
      apply Finset.card_mono
      intro z hz
      obtain ⟨ad, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩
    _ = _ := by simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]

private theorem dict_wrap_total_card (hc : AffineCounting) (p : Data) (Q : ℕ)
    (E : Finset (ℕ × ℕ)) (r : DictDatum p) (hD : 0 < wrapMod p Q)
    (hcarry : ∀ i t, -(wrapMod p Q) < diffCarry p Q r i t ∧ diffCarry p Q r i t < wrapMod p Q) :
    (E.image (wrapWord p Q r)).card ≤ (p.k+1)^(12*p.m) := by
  let boxes (i : Fin p.m) := E.image (fun ad => wrapWord p Q r ad i)
  have hres (n : ℕ) (i : Fin p.m) : 0 ≤ gRes p Q n i ∧ gRes p Q n i < wrapMod p Q :=
    ⟨Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD⟩
  calc
    _ ≤ (Fintype.piFinset boxes).card := by
      apply Finset.card_mono
      intro v hv
      obtain ⟨ad, had, rfl⟩ := Finset.mem_image.mp hv
      exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ had)
    _ = ∏ i, (boxes i).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin p.m, (p.k+1)^12 := by
      apply Finset.prod_le_prod'
      intro i _
      exact dict_wrap_card hc p.k E (wrapMod p Q) hD
        (fun ad => gRes p Q ad.1 i) (fun ad => gRes p Q ad.2 i) (diffCarry p Q r i)
        (fun ad _ => hres ad.1 i) (fun ad _ => hres ad.2 i) (hcarry i)
    _ = _ := by simp [pow_mul]

private theorem dict_guard_total_card (p : Data) (Q : ℕ) (E : Finset (ℕ × ℕ)) (hk : 2 ≤ p.k) :
    (E.image (fun ad => (guardResidue p Q ad.1, guardResidue p Q ad.2))).card ≤ (p.k+1)^(2*p.m) := by
  let S := (p.k-1)^p.m
  have hcast : guardMod p = (S : ℤ) := by
    simp only [S, Int.natCast_pow, Int.natCast_sub (show 1 ≤ p.k by omega), Int.natCast_one]
  have hS : 0 < S := pow_pos (by omega) _
  have hS' : S ≤ (p.k+1)^p.m := Nat.pow_le_pow_left (by omega) _
  have hpart (f : ℕ × ℕ → ℕ) : (E.image (fun ad => guardResidue p Q (f ad))).card ≤ (p.k+1)^p.m := by
    simp only [guardResidue, hcast]
    exact (dict_residue_card E (fun ad => guardAggregate p Q (f ad)) hS).trans hS'
  calc
    _ ≤ (E.image (fun ad => guardResidue p Q ad.1)).card *
        (E.image (fun ad => guardResidue p Q ad.2)).card := dict_card_pair E _ _
    _ ≤ (p.k+1)^p.m * (p.k+1)^p.m := Nat.mul_le_mul (hpart Prod.fst) (hpart Prod.snd)
    _ = _ := by rw [← pow_add]; congr 1; omega

private theorem dict_poly_total_card (p : Data) (Q : ℕ) (E : Finset (ℕ × ℕ))
    (hM : 0 < p.M) (hQ : 0 < Q) :
    (E.image (polyResidues p Q)).card ≤ (p.M*Q+1)^6 := by
  let D := p.M^2*Q
  have hcast : binDenom p Q = (D : ℤ) := by simp only [D, Int.natCast_mul, Int.natCast_pow]
  have hD : 0 < D := Nat.mul_pos (pow_pos hM _) hQ
  let f (ad : ℕ × ℕ) := (polyCoeffs p Q ad).1 % (D : ℤ)
  let g (ad : ℕ × ℕ) := (polyCoeffs p Q ad).2.1 % (D : ℤ)
  let h (ad : ℕ × ℕ) := (polyCoeffs p Q ad).2.2 % (D : ℤ)
  have hf : (E.image f).card ≤ D := dict_residue_card E _ hD
  have hg : (E.image g).card ≤ D := dict_residue_card E _ hD
  have hh : (E.image h).card ≤ D := dict_residue_card E _ hD
  have he : (polyResidues p Q) = fun ad => (f ad, g ad, h ad) := by
    funext ad
    simp only [polyResidues, hcast, f, g, h]
  have hmajor : D ≤ (p.M*Q+1)^2 := by
    change p.M^2*Q ≤ (p.M*Q+1)^2
    rw [pow_two, pow_two, mul_assoc]
    exact Nat.mul_le_mul ((Nat.le_mul_of_pos_right p.M hQ).trans (Nat.le_succ _)) (Nat.le_succ _)
  rw [he]
  calc
    _ ≤ (E.image f).card * (E.image (fun ad => (g ad, h ad))).card := dict_card_pair E _ _
    _ ≤ D * (D * D) := Nat.mul_le_mul hf ((dict_card_pair E g h).trans (Nat.mul_le_mul hg hh))
    _ = D^3 := by ring
    _ ≤ ((p.M*Q+1)^2)^3 := Nat.pow_le_pow_left hmajor _
    _ = _ := by rw [← pow_mul]

private abbrev ObsCoarse (p : Data) := (Fin p.m → Fin p.k → ℤ) × (ℤ × ℤ) × (ℤ × ℤ × ℤ)

private def obsCoarse (p : Data) (Q : ℕ) (r : DictDatum p) (ad : ℕ × ℕ) : ObsCoarse p :=
  (wrapWord p Q r ad, (guardResidue p Q ad.1, guardResidue p Q ad.2), polyResidues p Q ad)

private theorem dict_slice_card (hc : AffineCounting) (p : Data) (Q : ℕ)
    (hB : 0 < p.B) (hk : 2 ≤ p.k) (hD : wrapMod p Q ≠ 0) (hden : 0 < binDenom p Q)
    (hQ : 0 < (Q : ℤ)) (E : Finset (ℕ × ℕ)) (hf : ∀ ad ∈ E, Fits p.N p.k ad.1 ad.2)
    (r : DictDatum p) (hr : ∀ ad ∈ E, p.datum ad.1 ad.2 = r)
    (herror : ∀ ad ∈ E, ∀ t, |numBins p Q *
      quadError (diffCarry p Q r) (gRes p Q ad.1) (gRes p Q ad.2) t| < binDenom p Q)
    (v : ObsCoarse p) :
    ((E.filter (fun ad => obsCoarse p Q r ad = v)).image
      (fun ad (t : Fin p.k) => p.obs Q (ad.1+t.val*ad.2))).card ≤ (p.k*2+1)^(2*(p.m*2)+2) := by
  let S := E.filter (fun ad => obsCoarse p Q r ad = v)
  let nom := nominalNum p Q r v.1 v.2.2
  let z (ad : ℕ × ℕ) := liftedBin (binDenom p Q) (numBins p Q) nom (diffCarry p Q r)
    (gRes p Q ad.1) (gRes p Q ad.2)
  let output (ad : ℕ × ℕ) (t : Fin p.k) := p.obs Q (ad.1+t.val*ad.2)
  have hparts (ad : ℕ × ℕ) (had : ad ∈ S) :
      ad ∈ E ∧ wrapWord p Q r ad = v.1 ∧
        (guardResidue p Q ad.1, guardResidue p Q ad.2) = v.2.1 ∧ polyResidues p Q ad = v.2.2 := by
    obtain ⟨hE, hv⟩ : ad ∈ E ∧ obsCoarse p Q r ad = v := Finset.mem_filter.mp had
    exact ⟨hE, congrArg Prod.fst hv, congrArg (fun c : ObsCoarse p => c.2.1) hv,
      congrArg (fun c : ObsCoarse p => c.2.2) hv⟩
  have hg (ad : ℕ × ℕ) (had : ad ∈ S) (t : Fin p.k) :
      p.guard Q (ad.1+t.val*ad.2) = guardDecode p v.2.1.1 v.2.1.2 v.1 t := by
    obtain ⟨hE, hw, hguard, _⟩ := hparts ad had
    rw [dict_guard_decode p Q hB hk hD ad (hf ad hE) (hr ad hE) t, hw, ← hguard]
  have hb (ad : ℕ × ℕ) (had : ad ∈ S) (t : Fin p.k) :
      p.bin Q (ad.1+t.val*ad.2) = (z ad t) % numBins p Q := by
    obtain ⟨hE, hw, _, hpoly⟩ := hparts ad had
    rw [dict_bin_decode p Q hB hk hD hden.ne' hQ ad (hf ad hE) (hr ad hE) t, hw, hpoly]
  calc
    _ = (S.image output).card := rfl
    _ ≤ (S.image z).card := by
      apply dict_card_of_fibers
      intro ad had ad' had' hz
      funext t
      simp only [output, Data.obs, hg ad had t, hg ad' had' t, hb ad had t, hb ad' had' t,
        congrFun hz t]
    _ ≤ _ := dict_bin_card hc S (binDenom p Q) (numBins p Q) hden nom (diffCarry p Q r)
      (fun ad => gRes p Q ad.1) (fun ad => gRes p Q ad.2)
      (fun ad had => herror ad (hparts ad had).1)

/-- The observation words on fitted progressions with a fixed low datum have a
uniformly bounded dictionary at each modulus. -/
theorem obs_card (hc : AffineCounting) (p : Data) (Q : ℕ) (hk : 32 ≤ p.k) (hm : 0 < p.m)
    (hM : 2*p.k < p.M) (hR : 2 ≤ p.R) (hQ : 2 ≤ Q) (hsmall : 2*p.m*p.k^3*Q^2 < p.M)
    (E : Finset (ℕ × ℕ)) (hf : ∀ ad ∈ E, Fits p.N p.k ad.1 ad.2)
    (r : (Fin p.m → ℤ) × (Fin p.m → ℤ) × (Fin p.m → Fin p.k → ℤ))
    (hr : ∀ ad ∈ E, p.datum ad.1 ad.2 = r) :
    (E.image (fun ad (t : Fin p.k) => p.obs Q (ad.1+t.val*ad.2))).card ≤ p.ObsBound Q := by
  by_cases hE : E = ∅
  · simp [hE]
  obtain ⟨ref, href⟩ := Finset.nonempty_iff_ne_empty.mpr hE
  have hk₂ : 2 ≤ p.k := by omega
  have hk₀ : 0 < p.k := by omega
  have hQ₀ : 0 < Q := by omega
  have hM₀ : 0 < p.M := (show 0 < 2*p.m*p.k^3*Q^2 by positivity).trans hsmall
  have hB : 0 < p.B := Nat.mul_pos hM₀ (by omega)
  have hMZ : 0 < (p.M : ℤ) := by exact_mod_cast hM₀
  have hQZ : 0 < (Q : ℤ) := by exact_mod_cast hQ₀
  have hD : 0 < wrapMod p Q := mul_pos hMZ hQZ
  have hden : 0 < binDenom p Q := mul_pos (pow_pos hMZ _) hQZ
  have hsmallZ : 2*(p.m : ℤ)*(p.k : ℤ)^3*(Q : ℤ)^2 < (p.M : ℤ) := by exact_mod_cast hsmall
  have hcarry (i : Fin p.m) (t : Fin p.k) : |diffCarry p Q r i t| ≤ (p.k : ℤ)*Q :=
    dict_diffCarry_bounds p Q hB hk₂ hQ₀ (hf ref href) (hr ref href) i t
  have hc_lt (i : Fin p.m) (t : Fin p.k) :
      -(wrapMod p Q) < diffCarry p Q r i t ∧ diffCarry p Q r i t < wrapMod p Q := by
    have h : (p.k : ℤ)*Q < wrapMod p Q :=
      mul_lt_mul_of_pos_right (by exact_mod_cast (show p.k < p.M by omega)) hQZ
    exact abs_lt.mp ((hcarry i t).trans_lt h)
  have hres (n : ℕ) (i : Fin p.m) : 0 ≤ gRes p Q n i ∧ gRes p Q n i < wrapMod p Q :=
    ⟨Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD⟩
  have herror (ad : ℕ × ℕ) (_ : ad ∈ E) (t : Fin p.k) : |numBins p Q *
      quadError (diffCarry p Q r) (gRes p Q ad.1) (gRes p Q ad.2) t| < binDenom p Q :=
    dict_error_bound hMZ hQZ hsmallZ (diffCarry p Q r) (gRes p Q ad.1) (gRes p Q ad.2) t
      (hres ad.1) (hres ad.2) (fun i => hcarry i t)
  let A := p.k+1
  let C := p.M*Q+1
  let n := (p.k*2+1)^(2*(p.m*2)+2)
  let gp (ad : ℕ × ℕ) := (guardResidue p Q ad.1, guardResidue p Q ad.2)
  let cp (ad : ℕ × ℕ) := polyResidues p Q ad
  have hcoarse : (E.image (obsCoarse p Q r)).card ≤ A^(12*p.m)*(A^(2*p.m)*C^6) := by
    calc
      _ = (E.image (fun ad => (wrapWord p Q r ad, gp ad, cp ad))).card := rfl
      _ ≤ (E.image (wrapWord p Q r)).card * (E.image (fun ad => (gp ad, cp ad))).card :=
        dict_card_pair E _ _
      _ ≤ _ := Nat.mul_le_mul (dict_wrap_total_card hc p Q E r hD hc_lt)
        ((dict_card_pair E gp cp).trans (Nat.mul_le_mul
          (dict_guard_total_card p Q E hk₂) (dict_poly_total_card p Q E hM₀ hQ₀)))
  have hslice := dict_card_slices E (obsCoarse p Q r)
    (fun ad (t : Fin p.k) => p.obs Q (ad.1+t.val*ad.2)) n
    (fun v _ => dict_slice_card hc p Q hB hk₂ hD.ne' hden hQZ E hf r hr herror v)
  have hn : n ≤ A^(8*p.m+4) := by
    calc
      _ ≤ (A^2)^(2*(p.m*2)+2) := Nat.pow_le_pow_left (by dsimp [A]; nlinarith) _
      _ = _ := by rw [← pow_mul]; congr 1; omega
  calc
    _ ≤ (E.image (obsCoarse p Q r)).card * n := hslice
    _ ≤ (A^(12*p.m)*(A^(2*p.m)*C^6))*A^(8*p.m+4) := Nat.mul_le_mul hcoarse hn
    _ = A^(22*p.m+4)*C^6 := by
      have he : 12*p.m + 2*p.m + (8*p.m+4) = 22*p.m+4 := by omega
      calc
        _ = (A^(12*p.m)*A^(2*p.m)*A^(8*p.m+4))*C^6 := by ac_rfl
        _ = _ := by rw [← pow_add, ← pow_add, he]
    _ ≤ p.ObsBound Q := by
      change A^(22*p.m+4)*C^6 ≤ A^(100*(p.m+1))*C^10
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))

end Erdos138Construction
