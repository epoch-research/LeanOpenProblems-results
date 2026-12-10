import Mathlib

/-!
# Transfer of double and long macro exceptions

There are three charges for an input with no good lift: the input is missing, a lift
lies over a bad double, or a lift lies over a good double but fails its own test.
Only the second charge uses the fibre bound. Frame multiplicities, in contrast, are
measured on the **input** domain. No injectivity of either projection is required.
-/

namespace Erdos713.WireMacro

open Finset Filter Asymptotics
open scoped Topology

variable {D M I : Type*}

/-- The input has no *single* macro passing both tests. -/
def NoGoodLift (double : M → D) (input : M → I) (goodD : D → Prop) (goodM : M → Prop)
    (i : I) : Prop := ¬ ∃ a, input a = i ∧ goodD (double a) ∧ goodM a

/-- Subtype counted on the input side of the transfer. -/
abbrev BadInput (double : M → D) (input : M → I) (goodD : D → Prop) (goodM : M → Prop) :=
  {i : I // NoGoodLift double input goodD goodM i}

/-- Missing means outside the range of the *unrestricted* macro projection. -/
abbrev MissingInput (input : M → I) := {i : I // i ∉ Set.range input}

/-- Failed first-stage tests. -/
abbrev BadDouble (goodD : D → Prop) := {z : D // ¬ goodD z}

/-- These bad long macros have *already passed* the double test. -/
abbrev BadLiftedMacro (double : M → D) (goodD : D → Prop) (goodM : M → Prop) :=
  {a : M // goodD (double a) ∧ ¬ goodM a}

section Counting

variable [Finite D] [Finite M] [Finite I]
variable (double : M → D) (input : M → I) (goodD : D → Prop) (goodM : M → Prop)

/-- Charge each bad input once. A bound on every `double` fibre suffices; nothing
is assumed about the size, uniqueness or homogeneity of the `input` fibres. -/
theorem badInput_card_le {u q d m : ℕ}
    (hu : Nat.card (MissingInput input) ≤ u)
    (hf : ∀ z, Nat.card {a : M // double a = z} ≤ q)
    (hd : Nat.card (BadDouble goodD) ≤ d)
    (hm : Nat.card (BadLiftedMacro double goodD goodM) ≤ m) :
    Nat.card (BadInput double input goodD goodM) ≤ u + q * d + m := by
  classical
  let P := (z : BadDouble goodD) × {a : M // double a = z.val}
  let S := MissingInput input ⊕ P ⊕ BadLiftedMacro double goodD goodM
  let read : S → I := Sum.elim Subtype.val
    (Sum.elim (fun p : P => input p.2.val) (fun a => input a.val))
  have covers (i : BadInput double input goodD goodM) : ∃ s : S, read s = i.val := by
    by_cases hit : i.val ∈ Set.range input
    · obtain ⟨a, ha⟩ := hit
      by_cases h : goodD (double a)
      · exact ⟨.inr (.inr ⟨a, h, fun h' => i.property ⟨a, ha, h, h'⟩⟩), ha⟩
      · exact ⟨.inr (.inl ⟨⟨double a, h⟩, ⟨a, rfl⟩⟩), ha⟩
    · exact ⟨.inl ⟨i.val, hit⟩, rfl⟩
  choose charge hcharge using covers
  have hinj : Function.Injective charge := fun i j h =>
    Subtype.ext <| (hcharge i).symm.trans ((congrArg read h).trans (hcharge j))
  let _ : Fintype (BadDouble goodD) := Fintype.ofFinite _
  have hP : Nat.card P ≤ q * d := calc
    Nat.card P = ∑ z : BadDouble goodD, Nat.card {a : M // double a = z.val} := Nat.card_sigma
    _ ≤ ∑ _z : BadDouble goodD, q := sum_le_sum fun z _ => hf z.val
    _ = q * Nat.card (BadDouble goodD) := by simp [Nat.card_eq_fintype_card, mul_comm]
    _ ≤ q * d := Nat.mul_le_mul_left q hd
  calc
    Nat.card (BadInput double input goodD goodM) ≤ Nat.card S :=
      Nat.card_le_card_of_injective charge hinj
    _ = Nat.card (MissingInput input) + Nat.card P + Nat.card (BadLiftedMacro double goodD goodM) :=
      by simp only [S, Nat.card_sum, Nat.add_assoc]
    _ ≤ u + q * d + m := Nat.add_le_add (Nat.add_le_add hu hP) hm

/-- Real-valued fibre caps (e.g. `2 * √n`) need not be rounded by the caller. -/
theorem badInput_card_le_real {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ z, (Nat.card {a : M // double a = z} : ℝ) ≤ t) :
    (Nat.card (BadInput double input goodD goodM) : ℝ) ≤
      Nat.card (MissingInput input) + t * Nat.card (BadDouble goodD) +
        Nat.card (BadLiftedMacro double goodD goodM) := by
  have H := badInput_card_le double input goodD goodM le_rfl (fun z => Nat.le_floor (hf z))
    le_rfl le_rfl
  calc
    (Nat.card (BadInput double input goodD goodM) : ℝ) ≤
        Nat.card (MissingInput input) + (⌊t⌋₊ : ℝ) * Nat.card (BadDouble goodD) +
          Nat.card (BadLiftedMacro double goodD goodM) := by exact_mod_cast H
    _ ≤ _ := by gcongr; exact Nat.floor_le ht

end Counting

section Frames

variable [Fintype I]

/-- Cauchy–Schwarz for arbitrary natural weights on an exceptional set. The energy
sums over *all inputs*, not over macros or over witnesses of exceptionality. -/
theorem weight_mass_sq_le (s : Finset I) (w : I → ℕ) :
    (∑ i ∈ s, w i) ^ 2 ≤ s.card * ∑ i : I, w i ^ 2 :=
  sq_sum_le_card_mul_sum_sq.trans <| Nat.mul_le_mul_left _ <|
    sum_le_sum_of_subset (subset_univ s)

/-- The same input-side estimate for real weights, with no sign constraint. -/
theorem weight_mass_sq_le_real (s : Finset I) (w : I → ℝ) :
    (∑ i ∈ s, w i) ^ 2 ≤ (s.card : ℝ) * ∑ i : I, w i ^ 2 :=
  sq_sum_le_card_mul_sum_sq.trans <| mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => sq_nonneg (w i)))
    s.card.cast_nonneg

/-- Dependent-family version: `Frame i` is the finite type of choices over `i`. -/
theorem frameChoices_card_sq_le (P : I → Prop) (Frame : I → Type*) [∀ i, Finite (Frame i)] :
    Nat.card ((i : {i : I // P i}) × Frame i.val) ^ 2 ≤
      Nat.card {i : I // P i} * ∑ i : I, Nat.card (Frame i) ^ 2 := by
  classical
  let s := univ.filter P
  have hmass := s.sum_subtype (p := P) (F := inferInstance) (fun i => by simp [s])
    (fun i => Nat.card (Frame i))
  rw [Nat.card_sigma, ← hmass, Nat.card_eq_fintype_card (α := {i : I // P i}), Fintype.card_subtype]
  exact weight_mass_sq_le s _

/-- Fibre-square energy of a finite frame projection, indexed by the input type. -/
noncomputable def frameEnergy {F : Type*} [Finite F] (frameInput : F → I) : ℕ :=
  ∑ i : I, Nat.card {f : F // frameInput f = i} ^ 2

/-- The mass above `P` counts actual frame choices, including all multiplicities. -/
theorem frame_mass_sq_le {F : Type*} [Finite F] (frameInput : F → I) (P : I → Prop) :
    Nat.card {f : F // P (frameInput f)} ^ 2 ≤ Nat.card {i : I // P i} * frameEnergy frameInput := by
  classical
  let _ := Fintype.ofFinite F
  let s := univ.filter P
  let w (i : I) := Nat.card {f : F // frameInput f = i}
  have hmass : Nat.card {f : F // P (frameInput f)} = ∑ i ∈ s, w i := by
    simpa [s, w, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      (sum_card_fiberwise_eq_card_filter (univ : Finset F) s frameInput).symm
  rw [hmass, Nat.card_eq_fintype_card (α := {i : I // P i}), Fintype.card_subtype]
  exact weight_mass_sq_le s w

/-- The combined budget when `e` bounds total input-fibre-square energy. In
particular `F` can be the sigma type of a dependent family of frame choices. -/
theorem badFrame_card_sq_le [Finite D] [Finite M] {F : Type*} [Finite F]
    (double : M → D) (input : M → I) (goodD : D → Prop) (goodM : M → Prop)
    (frameInput : F → I) {u q d m e : ℕ}
    (hu : Nat.card (MissingInput input) ≤ u)
    (hf : ∀ z, Nat.card {a : M // double a = z} ≤ q)
    (hd : Nat.card (BadDouble goodD) ≤ d)
    (hm : Nat.card (BadLiftedMacro double goodD goodM) ≤ m)
    (he : frameEnergy frameInput ≤ e) :
    Nat.card {f : F // NoGoodLift double input goodD goodM (frameInput f)} ^ 2 ≤
      (u + q * d + m) * e :=
  (frame_mass_sq_le frameInput _).trans <| Nat.mul_le_mul
    (badInput_card_le double input goodD goodM hu hf hd hm) he

end Frames

/-- Pointwise assumptions for the double/long application. `K` is the constant in
the double fibre cap (`1` or `2`, for example); `C` is uniform in the two fourth
moments and the missing-input bound. All four inequalities use actual counts. -/
structure DoubleLongBounds (double : M → D) (input : M → I) (goodD : D → Prop) (goodM : M → Prop)
    (q h K C : ℝ) : Prop where
  fibre (z : D) : (Nat.card {a : M // double a = z} : ℝ) ≤ K * q
  doubleMoment : (Nat.card (BadDouble goodD) : ℝ) ^ 4 * q ≤ C * (q ^ 10) ^ 4
  longMoment : (Nat.card (BadLiftedMacro double goodD goodM) : ℝ) ^ 4 * q ≤ C * (q ^ 11) ^ 4
  missing : (Nat.card (MissingInput input) : ℝ) ≤ C * (h * q ^ 7 + q ^ 10)

/-- A fourth-moment tail at scale `s`, divided by that scale. -/
private theorem fourth_div_le {a s q C : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hq : 0 < q)
    (hC : 0 ≤ C) (H : a ^ 4 * q ≤ C * s ^ 4) : a / s ≤ (C / q) ^ (4 : ℝ)⁻¹ := by
  apply (Real.le_rpow_inv_iff_of_pos (div_nonneg ha hs.le) (div_nonneg hC hq.le)
    (by norm_num : (0 : ℝ) < 4)).2
  rw [Real.rpow_ofNat, div_pow]
  exact (div_le_div_iff₀ (pow_pos hs _) hq).2 H

section Quantitative

variable [Finite D] [Finite M] [Finite I]
variable {double : M → D} {input : M → I} {goodD : D → Prop} {goodM : M → Prop}
variable {q h K C : ℝ}

/-- Normalized finite transfer. The same fourth-root loss applies to `q` times
the bad-double count and to the bad-long count. -/
theorem DoubleLongBounds.badInput_div_le (B : DoubleLongBounds double input goodD goodM q h K C)
    (hq : 1 ≤ q) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    (Nat.card (BadInput double input goodD goodM) : ℝ) / q ^ 11 ≤
      C * (h / q ^ 4 + 1 / q) + (K + 1) * (C / q) ^ (4 : ℝ)⁻¹ := by
  have hq0 := zero_lt_one.trans_le hq
  have H := badInput_card_le_real double input goodD goodM (mul_nonneg hK hq0.le) B.fibre
  have Hd := fourth_div_le (Nat.cast_nonneg _) (pow_pos hq0 _) hq0 hC B.doubleMoment
  have Hm := fourth_div_le (Nat.cast_nonneg _) (pow_pos hq0 _) hq0 hC B.longMoment
  calc
    _ ≤ (C * (h * q ^ 7 + q ^ 10) + K * q * Nat.card (BadDouble goodD) +
          Nat.card (BadLiftedMacro double goodD goodM)) / q ^ 11 :=
      div_le_div_of_nonneg_right (H.trans (by gcongr; exact B.missing)) (pow_nonneg hq0.le _)
    _ = C * (h / q ^ 4 + 1 / q) + K * (Nat.card (BadDouble goodD) / q ^ 10) +
          Nat.card (BadLiftedMacro double goodD goodM) / q ^ 11 := by field_simp
    _ ≤ C * (h / q ^ 4 + 1 / q) + K * ((C / q) ^ (4 : ℝ)⁻¹) + (C / q) ^ (4 : ℝ)⁻¹ := by
      gcongr
    _ = _ := by ring

/-- Unnormalized form: each of the two moment terms costs `O(q^(43/4))`,
strictly smaller than the input scale `q^11`. -/
theorem DoubleLongBounds.badInput_le (B : DoubleLongBounds double input goodD goodM q h K C)
    (hq : 1 ≤ q) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    (Nat.card (BadInput double input goodD goodM) : ℝ) ≤ C * (h * q ^ 7 + q ^ 10) +
      (K + 1) * C ^ (4 : ℝ)⁻¹ * q ^ (43 / 4 : ℝ) := by
  have hq0 := zero_lt_one.trans_le hq
  refine ((div_le_iff₀ (pow_pos hq0 11)).1 (B.badInput_div_le hq hK hC)).trans_eq ?_
  have hpow : q ^ (43 / 4 : ℝ) * q ^ (4 : ℝ)⁻¹ = q ^ 11 := by
    rw [← Real.rpow_add hq0]; norm_num
  have htail : (C / q) ^ (4 : ℝ)⁻¹ * q ^ 11 = C ^ (4 : ℝ)⁻¹ * q ^ (43 / 4 : ℝ) := by
    rw [Real.div_rpow hC hq0.le, ← hpow]
    field_simp
  rw [add_mul, mul_assoc (K + 1), htail, ← mul_assoc (K + 1)]
  congr 1
  field_simp

end Quantitative

/-- Along any sequence (more generally, any filter) with `q → ∞` and
`h = o(q^4)`, the bad-input count divided by `q^11` tends to zero.
The three finite types may all vary with the index; the budgets need only hold
eventually, and `K,C` need not be positive, just nonnegative. -/
theorem doubleLong_badInput_isLittleO {J : Type*} {l : Filter J}
    {D M I : J → Type*} [∀ n, Finite (D n)] [∀ n, Finite (M n)] [∀ n, Finite (I n)]
    {double : ∀ n, M n → D n} {input : ∀ n, M n → I n}
    {goodD : ∀ n, D n → Prop} {goodM : ∀ n, M n → Prop}
    {q h : J → ℝ} {K C : ℝ} (hq : Tendsto q l atTop) (hh : h =o[l] fun n => q n ^ 4)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hB : ∀ᶠ n in l, DoubleLongBounds (double n) (input n) (goodD n) (goodM n) (q n) (h n) K C) :
    (fun n => (Nat.card (BadInput (double n) (input n) (goodD n) (goodM n)) : ℝ)) =o[l]
      fun n => q n ^ 11 := by
  have h1 := hq.eventually_ge_atTop 1
  apply (isLittleO_iff_tendsto' (h1.mono fun n hn hz =>
    ((pow_ne_zero 11 (zero_lt_one.trans_le hn).ne') hz).elim)).2
  apply squeeze_zero'
    (h1.mono fun n hn => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hn) _))
    ((h1.and hB).mono fun n ⟨hn, B⟩ => B.badInput_div_le hn hK hC)
  have ht : Tendsto (fun n => (C / q n) ^ (4 : ℝ)⁻¹) l (𝓝 0) := by
    simpa using (hq.const_div_atTop C).rpow_const (p := (4 : ℝ)⁻¹) (Or.inr (by norm_num))
  simpa using (((hh.tendsto_div_nhds_zero.add (hq.const_div_atTop 1)).const_mul C).add
    (ht.const_mul (K + 1)))

/-- Terminal-frame specialization: total input-fibre-square energy `O(q^17)`
transfers `o(q^11)` exceptional inputs to `o(q^14)` exceptional frame choices.
Here `P` can be `NoGoodLift` with the preceding theorem as the bad-input bound. -/
theorem frame_mass_isLittleO {J : Type*} {l : Filter J}
    {I F : J → Type*} [∀ n, Fintype (I n)] [∀ n, Finite (F n)]
    {frameInput : ∀ n, F n → I n} {P : ∀ n, I n → Prop} {q : J → ℝ} {E : ℝ}
    (hq : Tendsto q l atTop)
    (hb : (fun n => (Nat.card {i : I n // P n i} : ℝ)) =o[l] fun n => q n ^ 11)
    (he : ∀ᶠ n in l, (frameEnergy (frameInput n) : ℝ) ≤ E * q n ^ 17) :
    (fun n => (Nat.card {f : F n // P n (frameInput n f)} : ℝ)) =o[l] fun n => q n ^ 14 := by
  have hpos := hq.eventually_gt_atTop 0
  apply (isLittleO_iff_tendsto' (hpos.mono fun n hn hz => ((pow_ne_zero 14 hn.ne') hz).elim)).2
  apply squeeze_zero' (hpos.mono fun n hn => div_nonneg (Nat.cast_nonneg _) (pow_nonneg hn.le _))
    (g := fun n => Real.sqrt ((Nat.card {i : I n // P n i} / q n ^ 11) * E))
  · filter_upwards [hpos, he] with n hn hen
    have H : (Nat.card {f : F n // P n (frameInput n f)} : ℝ) ^ 2 ≤
        Nat.card {i : I n // P n i} * (frameEnergy (frameInput n) : ℝ) := by
      exact_mod_cast frame_mass_sq_le (frameInput n) (P n)
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hn _) _)]
    calc
      _ ≤ Nat.card {i : I n // P n i} * (E * q n ^ 17) := H.trans (by gcongr)
      _ = _ := by field_simp
  · simpa using (hb.tendsto_div_nhds_zero.mul_const E).sqrt

end Erdos713.WireMacro
