import Submission.Radix

/-! A low datum determines the low word, and few distinct data can meet a fixed low label. -/

namespace Erdos138Construction

set_option autoImplicit false

/-- The carry into place `i` at time `t`, obtained from the two remainders. -/
def Data.carry (p : Data) (i a d t : ℕ) : ℤ :=
  (((a % p.B ^ i + t * (d % p.B ^ i)) / p.B ^ i : ℕ) : ℤ)

/-- Splitting each of the start and the slope into its quotient and remainder. -/
theorem Data.F_decomp (p : Data) (i a d t : ℕ) :
    p.F i (a + t * d) = p.F i a + (t : ℤ) * p.F i d + p.carry i a d t := by
  unfold Data.F Data.carry
  let b := p.B ^ i
  change (↑((a + t * d) / b) : ℤ) =
    ↑(a / b) + (t : ℤ) * ↑(d / b) + ↑((a % b + t * (d % b)) / b)
  by_cases hb : b = 0
  · simp [hb]
  · have hs : a + t * d = (a % b + t * (d % b)) + b * (a / b + t * (d / b)) := by
      calc
        _ = (a % b + b * (a / b)) + t * (d % b + b * (d / b)) := by
          simp only [Nat.mod_add_div]
        _ = _ := by ring
    rw [hs, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hb)]
    push_cast
    ac_rfl

/-- A low letter can be read from the start and slope residues and the carry. -/
theorem Data.low_at (p : Data) (a d t : ℕ) (i : Fin p.m) :
    p.low (a + t * d) i =
      (p.low a i + (t : ℤ) * p.low d i + p.carry i.val a d t) % (p.M : ℤ) := by
  unfold Data.low Data.L
  rw [p.F_decomp]
  exact (((Int.mod_modEq (p.F i.val a) _).add
    ((Int.mod_modEq (p.F i.val d) _).mul_left (t : ℤ))).add Int.ModEq.rfl).symm

/-- Equal data give the same low word at every time. -/
theorem datum_low (p : Data) {a d a' d' : ℕ} (h : p.datum a d = p.datum a' d') :
    (fun t : Fin p.k => p.low (a + t.val * d)) =
      (fun t : Fin p.k => p.low (a' + t.val * d')) := by
  have hρ : p.low a = p.low a' := congrArg Prod.fst h
  have hlam : p.low d = p.low d' := congrArg (fun z => z.2.1) h
  have hC : (fun (i : Fin p.m) (t : Fin p.k) => p.carry i.val a d t.val) =
      (fun (i : Fin p.m) (t : Fin p.k) => p.carry i.val a' d' t.val) :=
    congrArg (fun z => z.2.2) h
  funext t i
  rw [p.low_at a d, p.low_at a' d', hρ, hlam, congrFun (congrFun hC i) t]

/-- Pointwise form of `datum_low`. -/
theorem datum_low_apply (p : Data) {a d a' d' : ℕ} (h : p.datum a d = p.datum a' d')
    (t : Fin p.k) : p.low (a + t.val * d) = p.low (a' + t.val * d') :=
  congrFun (datum_low p h) t

/-- The carry is bounded by the time. -/
theorem Data.carry_le (p : Data) (hB : 0 < p.B) (i a d t : ℕ) :
    0 ≤ p.carry i a d t ∧ p.carry i a d t ≤ (t : ℤ) := by
  let b := p.B ^ i
  have hb : 0 < b := pow_pos hB i
  have hlt : a % b + t * (d % b) < (t + 1) * b := by
    calc
      _ < b + t * b := Nat.add_lt_add_of_lt_of_le (Nat.mod_lt a hb)
        (Nat.mul_le_mul_left t (Nat.mod_lt d hb).le)
      _ = _ := by ring
  change 0 ≤ ((↑((a % b + t * (d % b)) / b)) : ℤ) ∧
    ((↑((a % b + t * (d % b)) / b)) : ℤ) ≤ (t : ℤ)
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.lt_succ_iff.mp
    ((Nat.div_lt_iff_lt_mul hb).mpr hlt))⟩

/-- The carry as a floor of a line with intercept and slope in `[0,1)` when the base is positive. -/
theorem Data.carry_eq_floor (p : Data) (i a d t : ℕ) :
    p.carry i a d t =
      ⌊((a % p.B ^ i : ℕ) : ℝ) / (p.B ^ i : ℕ) +
        (t : ℝ) * (((d % p.B ^ i : ℕ) : ℝ) / (p.B ^ i : ℕ))⌋ := by
  unfold Data.carry
  rw [← mul_div_assoc, ← add_div, ← Nat.cast_mul, ← Nat.cast_add,
    Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]

/-- All terms of a fitted progression are below its cutoff. -/
theorem Fits.term_lt {N k a d : ℕ} (hf : Fits N k a d) (t : Fin k) :
    a + t.val * d < N := by
  have ht : t.val ≤ k - 1 := by have := t.isLt; omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt hf.2

/-- The quotient at the top place vanishes below the cutoff. -/
theorem Data.F_top (p : Data) {n : ℕ} (hn : n < p.N) : p.F p.m n = 0 := by
  have hn' : n < p.B ^ p.m := hn
  simp only [Data.F, Nat.div_eq_of_lt hn', Int.natCast_zero]

/-- The two quotients and the carry at the top place are all zero for a fit. -/
theorem Data.top_decomp_zero (p : Data) (hk : 2 ≤ p.k) {a d : ℕ}
    (hf : Fits p.N p.k a d) (t : Fin p.k) :
    p.F p.m a = 0 ∧ p.F p.m d = 0 ∧ p.carry p.m a d t.val = 0 := by
  have ha : p.F p.m a = 0 := p.F_top ((Nat.le_add_right _ _).trans_lt hf.2)
  have hstep : d ≤ (p.k - 1) * d := by
    simpa only [one_mul] using (Nat.mul_le_mul_right d (show 1 ≤ p.k - 1 by omega))
  have hd : p.F p.m d = 0 := p.F_top ((hstep.trans (Nat.le_add_left _ _)).trans_lt hf.2)
  have ht := p.F_decomp p.m a d t.val
  rw [p.F_top (hf.term_lt t), ha, hd, mul_zero, add_zero, zero_add] at ht
  exact ⟨ha, hd, ht.symm⟩

/-- A map constant on the fibers of `f` on `S` has at most as many values as `f` does. -/
private theorem card_image_le_of_fibers {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y) :
    (S.image g).card ≤ (S.image f).card := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, _⟩ := hS
    let decode (v : β) : γ := if hv : ∃ x ∈ S, f x = v then g hv.choose else g x₀
    apply Finset.card_le_card_of_surjOn decode
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨f x, Finset.mem_image_of_mem f hx, ?_⟩
    have hv : ∃ z ∈ S, f z = f x := ⟨x, hx, rfl⟩
    dsimp only [decode]
    rw [dif_pos hv]
    exact h hv.choose hv.choose_spec.1 x hx hv.choose_spec.2
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- At one place there are at most `(k+1)^12` carry words. Each integer threshold
comparison is a weak affine sign test in the two remainder fractions. -/
theorem carry_word_card (hc : AffineCounting) (p : Data) (hB : 0 < p.B)
    (E : Finset (ℕ × ℕ)) (i : ℕ) :
    (E.image (fun ad (t : Fin p.k) => p.carry i ad.1 ad.2 t.val)).card ≤ (p.k + 1)^12 := by
  classical
  let e : Fin p.k × Fin p.k ≃ Fin (p.k * p.k) := finProdFinEquiv
  let A (j : Fin (p.k * p.k)) : Fin 2 → ℝ := ![1, ((e.symm j).1.val : ℝ)]
  let c (j : Fin (p.k * p.k)) : ℝ := -((e.symm j).2.val : ℝ)
  let x (ad : ℕ × ℕ) : Fin 2 → ℝ :=
    ![((ad.1 % p.B ^ i : ℕ) : ℝ) / (p.B ^ i : ℕ),
      ((ad.2 % p.B ^ i : ℕ) : ℝ) / (p.B ^ i : ℕ)]
  have htest (ad : ℕ × ℕ) (t u : Fin p.k) :
      affineCode A c (x ad) (e (t, u)) = decide ((u.val : ℤ) ≤ p.carry i ad.1 ad.2 t.val) := by
    unfold affineCode
    rw [p.carry_eq_floor, decide_eq_decide, Int.le_floor]
    simp only [A, c, x, e.symm_apply_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Int.cast_natCast]
    constructor <;> intro h <;> linarith only [h]
  have hcard := hc E A c x
  calc
    _ ≤ (E.image (fun ad => affineCode A c (x ad))).card := by
      apply card_image_le_of_fibers
      intro ad _ ad' _ h
      funext t
      have ha := p.carry_le hB i ad.1 ad.2 t.val
      have ha' := p.carry_le hB i ad'.1 ad'.2 t.val
      have hthreshold (u : Fin p.k) :
          (u.val : ℤ) ≤ p.carry i ad.1 ad.2 t.val ↔
            (u.val : ℤ) ≤ p.carry i ad'.1 ad'.2 t.val := by
        have he := congrFun h (e (t, u))
        rwa [htest, htest, decide_eq_decide] at he
      have ht : (t.val : ℤ) < (p.k : ℤ) := by exact_mod_cast t.isLt
      let u : Fin p.k := ⟨(p.carry i ad.1 ad.2 t.val).toNat, by omega⟩
      let u' : Fin p.k := ⟨(p.carry i ad'.1 ad'.2 t.val).toNat, by omega⟩
      have hu : (u.val : ℤ) = p.carry i ad.1 ad.2 t.val := Int.toNat_of_nonneg ha.1
      have hu' : (u'.val : ℤ) = p.carry i ad'.1 ad'.2 t.val := Int.toNat_of_nonneg ha'.1
      have h₁ := hthreshold u
      have h₂ := hthreshold u'
      rw [hu] at h₁
      rw [hu'] at h₂
      exact le_antisymm (h₁.mp le_rfl) (h₂.mpr le_rfl)
    _ ≤ (p.k * p.k + 1)^6 := hcard
    _ ≤ ((p.k + 1)^2)^6 := Nat.pow_le_pow_left (by nlinarith) _
    _ = (p.k + 1)^12 := by rw [← pow_mul]

/-- Once an anchor is chosen, the starting residue is recovered by subtraction modulo `M`. -/
theorem Data.low_start_of_anchor (p : Data) {a d : ℕ} {t : Fin p.k} {l : Fin p.m → ℤ}
    (hl : p.low (a + t.val * d) = l) (i : Fin p.m) :
    (l i - ((t.val : ℤ) * p.low d i + p.carry i.val a d t.val)) % (p.M : ℤ) = p.low a i := by
  let q : ℤ := (t.val : ℤ) * p.low d i + p.carry i.val a d t.val
  have hmod : l i ≡ p.low a i + q [ZMOD (p.M : ℤ)] := by
    rw [← hl, p.low_at, add_assoc]
    exact Int.mod_modEq _ _
  have hs := hmod.sub (Int.ModEq.rfl (a := q))
  simpa only [q, Int.ModEq, add_sub_cancel_right, Data.low, Data.L, Int.emod_emod] using hs

/-- The number of distinct low data incident to a fixed low label is at most `LowBound`.
No fitting hypothesis or restriction to data with repeated labels is needed. -/
theorem low_card (hc : AffineCounting) (p : Data) (hk : 32 ≤ p.k) (hM : 0 < p.M)
    (hR : 0 < p.R) (E : Finset (ℕ × ℕ)) (l : Fin p.m → ℤ)
    (hanchor : ∀ ad ∈ E, ∃ t : Fin p.k, p.low (ad.1 + t.val * ad.2) = l) :
    (E.image (fun ad => p.datum ad.1 ad.2)).card ≤ p.LowBound := by
  classical
  have hB : 0 < p.B := Nat.mul_pos hM hR
  let slopes := Fintype.piFinset (fun _ : Fin p.m => Finset.Ico (0 : ℤ) (p.M : ℤ))
  let carries := Fintype.piFinset (fun i : Fin p.m =>
    E.image (fun ad (t : Fin p.k) => p.carry i.val ad.1 ad.2 t.val))
  let codes := (Finset.univ : Finset (Fin p.k)) ×ˢ (slopes ×ˢ carries)
  let decode (z : Fin p.k × ((Fin p.m → ℤ) × (Fin p.m → Fin p.k → ℤ))) :=
    (fun i => (l i - ((z.1.val : ℤ) * z.2.1 i + z.2.2 i z.1)) % (p.M : ℤ), z.2.1, z.2.2)
  have hs : Set.SurjOn decode ↑codes ↑(E.image (fun ad => p.datum ad.1 ad.2)) := by
    intro y hy
    obtain ⟨⟨a, d⟩, had, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨t, ht⟩ := hanchor (a, d) had
    refine ⟨(t, p.low d, fun i u => p.carry i.val a d u.val), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · apply Fintype.mem_piFinset.mpr
        intro i
        have hM' : 0 < (p.M : ℤ) := by exact_mod_cast hM
        exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩
      · exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ had)
    · have hρ := funext (p.low_start_of_anchor ht)
      exact congrArg (fun ρ => (ρ, p.low d, fun (i : Fin p.m) (u : Fin p.k) =>
        p.carry i.val a d u.val)) hρ
  have hslopes : slopes.card = p.M ^ p.m := by
    simp [slopes, Int.card_Ico]
  have hcarries : carries.card ≤ (p.k + 1) ^ (50 * p.m) := by
    dsimp only [carries]
    rw [Fintype.card_piFinset, pow_mul]
    calc
      _ ≤ ∏ _ : Fin p.m, (p.k + 1)^50 := Finset.prod_le_prod' (fun i _ =>
        (carry_word_card hc p hB E i.val).trans
          (Nat.pow_le_pow_right (by omega) (by decide)))
      _ = _ := by simp
  calc
    _ ≤ codes.card := Finset.card_le_card_of_surjOn decode hs
    _ = p.k * (p.M ^ p.m * carries.card) := by simp [codes, hslopes]
    _ ≤ p.LowBound := by
      rw [Data.LowBound, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcarries)

end Erdos138Construction
