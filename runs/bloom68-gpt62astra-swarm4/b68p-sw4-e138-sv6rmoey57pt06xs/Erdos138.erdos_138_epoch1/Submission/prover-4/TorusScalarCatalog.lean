import Submission.TorusCuts

/-!
# Scalar catalogs for torus clocks and flat quadratic tracks

A normalized circle rotation is specified by two reals. At each observed time,
integer cuts determine the floor of its lift, and two closed cuts at each
translated threshold recover both comparisons of its fractional part (including
exact ties). A bounded quadratic floor word needs only three real parameters.
The `cutCatalog` estimate therefore gives exponents two and three respectively.
-/

namespace Torus138

noncomputable section

variable {J L : Type*}

/-- The value of `σ` on `[0,1)` is determined by the two comparisons to every
threshold. Both weak inequalities are used so a label can distinguish a tie
from either open side. There is no order or spacing assumption on the thresholds. -/
def ThresholdDetermines (z : J → ℝ) (σ : ℝ → L) : Prop :=
  ∀ ⦃x y : ℝ⦄, x ∈ Set.Ico 0 1 → y ∈ Set.Ico 0 1 →
    (∀ j, z j ≤ x ↔ z j ≤ y) → (∀ j, x ≤ z j ↔ y ≤ z j) → σ x = σ y

/-- Canonical threshold label: the first set records `z j ≤ x`, the second `x ≤ z j`. -/
def thresholdSignature [Fintype J] (z : J → ℝ) (x : ℝ) : Finset J × Finset J := by
  classical
  exact (Finset.univ.filter fun j => z j ≤ x, Finset.univ.filter fun j => x ≤ z j)

theorem thresholdSignature_eq_iff [Fintype J] (z : J → ℝ) (x y : ℝ) :
    thresholdSignature z x = thresholdSignature z y ↔
      (∀ j, z j ≤ x ↔ z j ≤ y) ∧ (∀ j, x ≤ z j ↔ y ≤ z j) := by
  classical
  constructor
  · intro h
    exact ⟨fun j => by simpa [thresholdSignature] using
      Finset.ext_iff.mp (congrArg Prod.fst h) j,
      fun j => by simpa [thresholdSignature] using Finset.ext_iff.mp (congrArg Prod.snd h) j⟩
  · rintro ⟨h₁, h₂⟩
    apply Prod.ext <;> ext j <;> simp [thresholdSignature, h₁ j, h₂ j]

theorem thresholdDetermines_signature [Fintype J] (z : J → ℝ) :
    ThresholdDetermines z (thresholdSignature z) :=
  fun {_ _} _ _ h₁ h₂ => (thresholdSignature_eq_iff z _ _).2 ⟨h₁, h₂⟩

/-- The length-`k` scalar label word of a rotation, with unrestricted intercept and slope. -/
def thresholdWord1 (k : ℕ) (σ : ℝ → L) (u v : ℝ) (t : Fin k) : L :=
  σ (Int.fract (u + (t.val : ℝ) * v))

/-- At integer times both parameters may be reduced modulo one. -/
theorem thresholdWord1_normalize (k : ℕ) (σ : ℝ → L) (u v : ℝ) :
    thresholdWord1 k σ (Int.fract u) (Int.fract v) = thresholdWord1 k σ u v := by
  funext t
  have heq : Int.fract u + (t.val : ℝ) * Int.fract v =
      u + (t.val : ℝ) * v - ((⌊u⌋ + (t.val : ℤ) * ⌊v⌋ : ℤ) : ℝ) := by
    push_cast
    rw [Int.fract, Int.fract]
    ring
  simp only [thresholdWord1, heq, Int.fract_sub_intCast]

/-- Read the largest included level in `0, …, M` (default zero). -/
private def readLevel {M : ℕ} (p : Fin (M + 1) → Prop) : Fin (M + 1) := by
  classical
  exact (Finset.univ.filter p).sup id

private theorem readLevel_spec {M : ℕ} {r : ℝ} (p : Fin (M + 1) → Prop)
    (hlo : 0 ≤ ⌊r⌋) (hhi : ⌊r⌋ ≤ (M : ℤ)) (hp : ∀ j, p j ↔ (j.val : ℝ) ≤ r) :
    ((readLevel p).val : ℤ) = ⌊r⌋ := by
  classical
  let m : Fin (M + 1) := ⟨⌊r⌋.toNat, by omega⟩
  have hm : (m.val : ℤ) = ⌊r⌋ := Int.toNat_of_nonneg hlo
  have hpm (j : Fin (M + 1)) : p j ↔ j ≤ m := calc
    p j ↔ (j.val : ℝ) ≤ r := hp j
    _ ↔ (j.val : ℤ) ≤ ⌊r⌋ := by simp only [Int.le_floor, Int.cast_natCast]
    _ ↔ j ≤ m := by rw [← hm]; exact_mod_cast Iff.rfl
  have hs : readLevel p = m := by
    apply le_antisymm
    · exact Finset.sup_le fun j hj => (hpm j).1 (Finset.mem_filter.mp hj).2
    · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ m, (hpm m).2 le_rfl⟩)
  rwa [hs]

private abbrev ClockCut (k : ℕ) (J : Type*) := Fin k × Fin (k + 1) × Option (J × Bool)

private def clockNormals {k : ℕ} (i : ClockCut k J) : Fin 2 → ℝ :=
  match i.2.2 with
  | some (_, true) => ![-1, -(i.1.val : ℝ)]
  | _ => ![1, (i.1.val : ℝ)]

private def clockBounds {k : ℕ} (z : J → ℝ) (i : ClockCut k J) : ℝ :=
  match i.2.2 with
  | none => (i.2.1.val : ℝ)
  | some (j, false) => (i.2.1.val : ℝ) + z j
  | some (j, true) => -((i.2.1.val : ℝ) + z j)

private def clockTrace [Fintype J] (k : ℕ) (z : J → ℝ) (u v : ℝ) : Finset (ClockCut k J) :=
  Finset.univ.filter fun i => clockBounds z i ≤ ∑ j, clockNormals i j * ![u, v] j

private theorem mem_clockTrace [Fintype J] {k : ℕ} (z : J → ℝ) (u v : ℝ)
    (t : Fin k) (n : Fin (k + 1)) :
    (t, n, none) ∈ clockTrace k z u v ↔ (n.val : ℝ) ≤ u + (t.val : ℝ) * v := by
  simp [clockTrace, clockBounds, clockNormals, Fin.sum_univ_two]

private theorem mem_clockTrace_lower [Fintype J] {k : ℕ} (z : J → ℝ) (u v : ℝ)
    (t : Fin k) (n : Fin (k + 1)) (j : J) :
    (t, n, some (j, false)) ∈ clockTrace k z u v ↔ (n.val : ℝ) + z j ≤ u + (t.val : ℝ) * v := by
  simp [clockTrace, clockBounds, clockNormals, Fin.sum_univ_two]

private theorem mem_clockTrace_upper [Fintype J] {k : ℕ} (z : J → ℝ) (u v : ℝ)
    (t : Fin k) (n : Fin (k + 1)) (j : J) :
    (t, n, some (j, true)) ∈ clockTrace k z u v ↔ u + (t.val : ℝ) * v ≤ (n.val : ℝ) + z j := by
  simp [clockTrace, clockBounds, clockNormals, Fin.sum_univ_two]
  constructor <;> intro h <;> linarith

private def readSignature [Fintype J] {k : ℕ} (s : Finset (ClockCut k J)) (t : Fin k) :
    Finset J × Finset J := by
  classical
  let n := readLevel fun j => (t, j, none) ∈ s
  exact (Finset.univ.filter fun j => (t, n, some (j, false)) ∈ s,
    Finset.univ.filter fun j => (t, n, some (j, true)) ∈ s)

private theorem readSignature_at [Fintype J] {k : ℕ} (z : J → ℝ) {u v : ℝ}
    (hu : u ∈ Set.Ico 0 1) (hv : v ∈ Set.Ico 0 1) (t : Fin k) :
    readSignature (clockTrace k z u v) t = thresholdSignature z (Int.fract (u + (t.val : ℝ) * v)) := by
  classical
  let r := u + (t.val : ℝ) * v
  have hr : 0 ≤ r := add_nonneg hu.1 (mul_nonneg (Nat.cast_nonneg _) hv.1)
  have ht : (t.val : ℝ) ≤ k := by exact_mod_cast t.isLt.le
  have hhi : ⌊r⌋ ≤ (k : ℤ) := by
    rw [Int.floor_le_iff, Int.cast_natCast]
    have hmul := mul_le_mul_of_nonneg_left hv.2.le (Nat.cast_nonneg (α := ℝ) t.val)
    dsimp only [r]
    linarith [hu.2]
  let s := clockTrace k z u v
  let n := readLevel fun j => (t, j, none) ∈ s
  have hn : (n.val : ℤ) = ⌊r⌋ :=
    readLevel_spec _ (Int.floor_nonneg.mpr hr) hhi (mem_clockTrace z u v t)
  have hnr : (n.val : ℝ) = (⌊r⌋ : ℝ) := by exact_mod_cast hn
  apply Prod.ext
  · ext j
    simp only [readSignature, thresholdSignature, Finset.mem_filter, Finset.mem_univ, true_and]
    change (t, n, some (j, false)) ∈ clockTrace k z u v ↔ z j ≤ Int.fract r
    rw [mem_clockTrace_lower, Int.fract, hnr]
    change (⌊r⌋ : ℝ) + z j ≤ r ↔ z j ≤ r - ⌊r⌋
    constructor <;> intro h <;> linarith
  · ext j
    simp only [readSignature, thresholdSignature, Finset.mem_filter, Finset.mem_univ, true_and]
    change (t, n, some (j, true)) ∈ clockTrace k z u v ↔ Int.fract r ≤ z j
    rw [mem_clockTrace_upper, Int.fract, hnr]
    change r ≤ (⌊r⌋ : ℝ) + z j ↔ r - ⌊r⌋ ≤ z j
    constructor <;> intro h <;> linarith

/-- Pick any representative in `[0,1)` for a realized signature. -/
private def readLabel [Fintype J] (z : J → ℝ) (σ : ℝ → L) (s : Finset J × Finset J) : L := by
  classical
  exact if h : ∃ x : ℝ, x ∈ Set.Ico 0 1 ∧ thresholdSignature z x = s then σ h.choose else σ 0

private theorem readLabel_at [Fintype J] {z : J → ℝ} {σ : ℝ → L} (hσ : ThresholdDetermines z σ)
    {x : ℝ} (hx : x ∈ Set.Ico 0 1) : readLabel z σ (thresholdSignature z x) = σ x := by
  classical
  have h : ∃ a : ℝ, a ∈ Set.Ico 0 1 ∧ thresholdSignature z a = thresholdSignature z x := ⟨x, hx, rfl⟩
  rw [readLabel, dif_pos h]
  obtain ⟨h₁, h₂⟩ := (thresholdSignature_eq_iff z _ _).1 h.choose_spec.2
  exact hσ h.choose_spec.1 hx h₁ h₂

/-- Catalog of label words, taking a finite image of the cut catalog and retaining
only words coming from actual rotations. No finiteness assumption is made on `L`. -/
def thresholdCatalog1 [Fintype J] (k : ℕ) (z : J → ℝ) (σ : ℝ → L) : Finset (Fin k → L) := by
  classical
  exact ((cutCatalog 2 (clockNormals (k := k)) (clockBounds z)).image
    (fun s t => readLabel z σ (readSignature s t))).filter fun w => ∃ u v, w = thresholdWord1 k σ u v

/-- Coverage for arbitrary (even negative) real parameters. -/
theorem mem_thresholdCatalog1 [Fintype J] {k : ℕ} {z : J → ℝ} {σ : ℝ → L}
    (hσ : ThresholdDetermines z σ) (u v : ℝ) : thresholdWord1 k σ u v ∈ thresholdCatalog1 k z σ := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨?_, u, v, rfl⟩
  rw [← thresholdWord1_normalize k σ u v]
  let a := Int.fract u
  let b := Int.fract v
  refine Finset.mem_image.mpr ⟨clockTrace k z a b,
    mem_cutCatalog 2 (clockNormals (k := k)) (clockBounds z) ![a, b], ?_⟩
  funext t
  change readLabel z σ (readSignature (clockTrace k z a b) t) = σ (Int.fract (a + (t.val : ℝ) * b))
  rw [readSignature_at z ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
  exact readLabel_at hσ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem mem_thresholdCatalog1_iff [Fintype J] {k : ℕ} {z : J → ℝ} {σ : ℝ → L}
    (hσ : ThresholdDetermines z σ) {w : Fin k → L} :
    w ∈ thresholdCatalog1 k z σ ↔ ∃ u v : ℝ, w = thresholdWord1 k σ u v := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨u, v, rfl⟩
    exact mem_thresholdCatalog1 hσ u v

/-- Version for a natural `q` times a circle orbit, as used in the torus height labels. -/
theorem mem_thresholdCatalog1_natScale [Fintype J] {k : ℕ} {z : J → ℝ} {σ : ℝ → L}
    (hσ : ThresholdDetermines z σ) (q : ℕ) (u v : ℝ) :
    (fun t : Fin k => σ (Int.fract ((q : ℝ) * Int.fract (u + (t.val : ℝ) * v)))) ∈
      thresholdCatalog1 k z σ := by
  have h (t : Fin k) : (q : ℝ) * Int.fract (u + (t.val : ℝ) * v) =
      (q : ℝ) * u + (t.val : ℝ) * ((q : ℝ) * v) - (((q : ℤ) * ⌊u + (t.val : ℝ) * v⌋ : ℤ) : ℝ) := by
    push_cast
    rw [Int.fract]
    ring
  simp only [h, Int.fract_sub_intCast]
  exact mem_thresholdCatalog1 hσ ((q : ℝ) * u) ((q : ℝ) * v)

/-- There is one floor cut and two cuts per threshold for each time and level;
the two real parameters give exponent two. -/
theorem card_thresholdCatalog1 [Fintype J] (k : ℕ) (z : J → ℝ) (σ : ℝ → L) :
    (thresholdCatalog1 k z σ).card ≤ (k * ((k + 1) * (Fintype.card J * 2 + 1)) + 1) ^ 2 := by
  classical
  apply (Finset.card_filter_le ..).trans
  apply Finset.card_image_le.trans
  simpa [ClockCut] using card_cutCatalog_le_pow_dim 2 (clockNormals (k := k)) (clockBounds z)

/-- A bound solely in the product of the word length and the number of thresholds.
For an empty threshold family, determinacy makes all realized words identical. -/
theorem card_thresholdCatalog1_le_poly [Fintype J] (k : ℕ) {z : J → ℝ} {σ : ℝ → L}
    (hσ : ThresholdDetermines z σ) :
    (thresholdCatalog1 k z σ).card ≤ (k * Fintype.card J + 1) ^ 6 := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h =>
    have hs : thresholdCatalog1 k z σ ⊆ {fun _ => σ 0} := by
      intro w hw
      obtain ⟨u, v, rfl⟩ := (mem_thresholdCatalog1_iff hσ).1 hw
      apply Finset.mem_singleton.mpr
      funext t
      exact hσ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨le_rfl, zero_lt_one⟩
        (fun j => h.elim j) (fun j => h.elim j)
    simpa using Finset.card_le_card hs
  | inr h =>
    let B := Fintype.card J
    have hB : 0 < B := Fintype.card_pos
    have hk : k ≤ k * B := Nat.le_mul_of_pos_right k hB
    calc
      _ ≤ (k * ((k + 1) * (B * 2 + 1)) + 1) ^ 2 := card_thresholdCatalog1 k z σ
      _ ≤ ((k * B + 1) ^ 3) ^ 2 := by
        apply Nat.pow_le_pow_left
        calc
          _ ≤ k * ((k * B + 1) * (B * 3)) + 1 := by
            gcongr
            omega
          _ = 3 * (k * B) * (k * B + 1) + 1 := by ring
          _ ≤ (k * B + 1) ^ 3 := by nlinarith [Nat.zero_le ((k * B) ^ 3)]
      _ = _ := by rw [← pow_mul]

/-- The integer word obtained by flooring a real polynomial of degree at most two. -/
def quadraticFloorWord (k : ℕ) (A B C : ℝ) (t : Fin k) : ℤ :=
  ⌊A + B * (t.val : ℝ) + C * (t.val : ℝ) ^ 2⌋

private abbrev QuadCut (k G : ℕ) := Fin k × Fin (G + 1)

private def quadraticNormals {k G : ℕ} (i : QuadCut k G) : Fin 3 → ℝ :=
  ![1, (i.1.val : ℝ), (i.1.val : ℝ) ^ 2]

private def quadraticBounds {k G : ℕ} (i : QuadCut k G) : ℝ := (i.2.val : ℝ)

private def readQuadratic {k G : ℕ} (s : Finset (QuadCut k G)) (t : Fin k) : ℤ :=
  ((readLevel fun j => (t, j) ∈ s).val : ℤ)

/-- Exactly the quadratic floor words whose integer entries all belong to `[0,G]`.
There is no bound on the three coefficients. -/
def quadraticCatalog (k G : ℕ) : Finset (Fin k → ℤ) := by
  classical
  exact ((cutCatalog 3 (quadraticNormals (k := k) (G := G)) quadraticBounds).image
    readQuadratic).filter fun w =>
      (∃ A B C : ℝ, w = quadraticFloorWord k A B C) ∧ ∀ t, 0 ≤ w t ∧ w t ≤ (G : ℤ)

theorem mem_quadraticCatalog {k G : ℕ} {A B C : ℝ}
    (hb : ∀ t, 0 ≤ quadraticFloorWord k A B C t ∧ quadraticFloorWord k A B C t ≤ (G : ℤ)) :
    quadraticFloorWord k A B C ∈ quadraticCatalog k G := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨?_, ⟨A, B, C, rfl⟩, hb⟩
  apply Finset.mem_image.mpr
  refine ⟨_, mem_cutCatalog 3 (quadraticNormals (k := k) (G := G)) quadraticBounds ![A, B, C], ?_⟩
  funext t
  apply readLevel_spec _ (hb t).1 (hb t).2
  intro j
  simp [quadraticNormals, quadraticBounds, Fin.sum_univ_three, mul_comm]

theorem mem_quadraticCatalog_iff {k G : ℕ} {w : Fin k → ℤ} :
    w ∈ quadraticCatalog k G ↔
      (∃ A B C : ℝ, w = quadraticFloorWord k A B C) ∧ ∀ t, 0 ≤ w t ∧ w t ≤ (G : ℤ) := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨⟨A, B, C, rfl⟩, hb⟩
    exact mem_quadraticCatalog hb

/-- Direct interface to a scaled quadratic representation, as for a flat `V`-track.
Even `e = 0` needs no special convention beyond usual real division in Lean. -/
theorem mem_quadraticCatalog_of_scaled {k G : ℕ} {w : Fin k → ℤ} {A B C e : ℝ}
    (hw : ∀ t, w t = ⌊(A + B * (t.val : ℝ) + C * (t.val : ℝ) ^ 2) / e⌋)
    (hb : ∀ t, 0 ≤ w t ∧ w t ≤ (G : ℤ)) : w ∈ quadraticCatalog k G := by
  apply mem_quadraticCatalog_iff.mpr
  refine ⟨⟨A / e, B / e, C / e, ?_⟩, hb⟩
  funext t
  rw [hw, quadraticFloorWord]
  congr 1
  ring

/-- Sharp dimension exponent and only `G+1` integer cuts per time. -/
theorem card_quadraticCatalog_le_cuts (k G : ℕ) :
    (quadraticCatalog k G).card ≤ (k * (G + 1) + 1) ^ 3 := by
  classical
  apply (Finset.card_filter_le ..).trans
  apply Finset.card_image_le.trans
  simpa [QuadCut] using card_cutCatalog_le_pow_dim 3
    (quadraticNormals (k := k) (G := G)) quadraticBounds

theorem card_quadraticCatalog (k G : ℕ) :
    (quadraticCatalog k G).card ≤ (k * (G + 2) + 1) ^ 3 := by
  apply (card_quadraticCatalog_le_cuts k G).trans
  gcongr
  omega

end

end Torus138
