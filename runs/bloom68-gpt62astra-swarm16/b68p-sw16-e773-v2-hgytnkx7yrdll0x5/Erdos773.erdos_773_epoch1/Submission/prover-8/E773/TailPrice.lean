import Mathlib

/-!
# Global price of the two overlap sectors

The first three signed gaps are independent summation variables. Their fourth
corner is `h₂ + h₃ - h₁` and must also lie in `I`. This file only uses the
stated one-row gcd count; in particular it has no local Fourier/CRT inputs.
All cardinalities and sums in the conclusions are **unnormalized**.
-/

noncomputable section

namespace E773.TailPrice

open Finset
open scoped BigOperators

abbrev Triple := ℤ × ℤ × ℤ

/-- The dependent corner of the parallelogram of gaps. -/
def fourth (t : Triple) : ℤ := t.2.1 + t.2.2 - t.1

/-- Three independent choices, before imposing any restriction on the fourth. -/
def cube (I : Finset ℤ) : Finset Triple := I ×ˢ (I ×ˢ I)

/-- Eligible triples: all four gaps lie in the window. -/
def triples (I : Finset ℤ) : Finset Triple := (cube I).filter (fun t => fourth t ∈ I)

lemma mem_triples {I : Finset ℤ} {t : Triple} : t ∈ triples I ↔
    t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I ∧ fourth t ∈ I := by
  simp [triples, cube, and_assoc]

/-- The only fixed moduli against which we require the rare-count input. -/
def Admissible {α : Type*} (I : Finset α) (q : α → ℕ) (B : ℕ) : Prop :=
  (∃ a ∈ I, B = q a) ∨ (∃ a ∈ I, ∃ b ∈ I, B = q a * q b)

/-- A single-row rare count with an ambient size budget `M`. The support
can be sparse and can consist of either labels or already-selected gaps. -/
def RareOn {α : Type*} (I : Finset α) (q : α → ℕ) (C : ℝ) (M Y : ℕ) : Prop :=
  ∀ B, Admissible I q B → ∀ k : ℕ, 0 < k →
    ((I.filter fun h => k < Nat.gcd (q h) B).card : ℝ) ≤
      C * (M : ℝ) * (1 / (k : ℝ) + 1 / (Y : ℝ))

/-- Rare count for a gap window in its own cardinality normalization.
The selected table `q` need not be injective. -/
def Rare (I : Finset ℤ) (q : ℤ → ℕ) (C : ℝ) (Y : ℕ) : Prop :=
  RareOn I q C I.card Y

/-- The six actual pairs of gaps; there is no distinctness assumption. -/
inductive Pair where
  | p12 | p13 | p14 | p23 | p24 | p34
  deriving DecidableEq

instance : Fintype Pair := ⟨{.p12,.p13,.p14,.p23,.p24,.p34}, by
  intro p; cases p <;> decide⟩

@[simp] lemma card_pair : Fintype.card Pair = 6 := by decide

/-- Put the indicated pair in the first two coordinates and retain a third
coordinate which determines the entire original triple. -/
def coordinates (p : Pair) (t : Triple) : Triple :=
  match p with
  | .p12 => t
  | .p13 => (t.1, t.2.2, t.2.1)
  | .p14 => (t.1, fourth t, t.2.1)
  | .p23 => (t.2.1, t.2.2, t.1)
  | .p24 => (t.2.1, fourth t, t.1)
  | .p34 => (t.2.2, fourth t, t.1)

theorem coordinates_injective (p : Pair) : Function.Injective (coordinates p) := by
  cases p <;> rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h <;>
    simp only [coordinates, fourth, Prod.mk.injEq] at h ⊢ <;> omega

lemma coordinates_mem_cube {I : Finset ℤ} {t : Triple} (ht : t ∈ triples I) (p : Pair) :
    coordinates p t ∈ cube I := by
  obtain ⟨h1,h2,h3,h4⟩ := mem_triples.mp ht
  cases p <;> simp [cube, coordinates, h1, h2, h3, h4]

def pairGcd (q : ℤ → ℕ) (p : Pair) (t : Triple) : ℕ :=
  Nat.gcd (q (coordinates p t).1) (q (coordinates p t).2.1)

/-- Maximum of all six pair gcds, including all three involving `fourth t`. -/
def maxPair (q : ℤ → ℕ) (t : Triple) : ℕ := univ.sup (fun p => pairGcd q p t)

lemma pairGcd_le_maxPair (q : ℤ → ℕ) (t : Triple) (p : Pair) :
    pairGcd q p t ≤ maxPair q t := le_sup (f := fun p => pairGcd q p t) (mem_univ p)

lemma lt_maxPair_iff {q : ℤ → ℕ} {t : Triple} {k : ℕ} :
    k < maxPair q t ↔ ∃ p : Pair, k < pairGcd q p t := by
  simp [maxPair]

lemma maxPair_le_iff {q : ℤ → ℕ} {t : Triple} {k : ℕ} :
    maxPair q t ≤ k ↔ ∀ p : Pair, pairGcd q p t ≤ k := by
  simp [maxPair]

/-- At least one of the six pair gcds exceeds the threshold. -/
def huge (I : Finset ℤ) (q : ℤ → ℕ) (G : ℕ) : Finset Triple :=
  (triples I).filter (fun t => G < maxPair q t)

/-- The intermediate sector: there is a pair above `D`, but none above `G`. -/
def middle (I : Finset ℤ) (q : ℤ → ℕ) (D G : ℕ) : Finset Triple :=
  (triples I).filter (fun t => D < maxPair q t ∧ maxPair q t ≤ G)

/-- The precise price from the first three moduli. -/
def price (q : ℤ → ℕ) (t : Triple) : ℝ :=
  Real.sqrt ((Nat.gcd (q t.1) (q t.2.1) : ℝ) *
    Nat.gcd (Nat.lcm (q t.1) (q t.2.1)) (q t.2.2))

lemma price_nonneg (q : ℤ → ℕ) (t : Triple) : 0 ≤ price q t := Real.sqrt_nonneg _

lemma price_sq (q : ℤ → ℕ) (t : Triple) :
    price q t ^ 2 = (Nat.gcd (q t.1) (q t.2.1) : ℝ) *
      Nat.gcd (Nat.lcm (q t.1) (q t.2.1)) (q t.2.2) := Real.sq_sqrt (by positivity)

lemma middle_subset_huge (I : Finset ℤ) (q : ℤ → ℕ) (D G : ℕ) :
    middle I q D G ⊆ huge I q D := by
  intro t ht
  obtain ⟨ht, h, _⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht,h⟩

private def onePair (I : Finset ℤ) (q : ℤ → ℕ) (G : ℕ) : Finset Triple :=
  (cube I).filter fun t => G < Nat.gcd (q t.1) (q t.2.1)

private lemma onePair_card_le {I : Finset ℤ} {q : ℤ → ℕ} {G : ℕ} {R : ℝ}
    (hr : ∀ a ∈ I, ((I.filter fun b => G < Nat.gcd (q b) (q a)).card : ℝ) ≤ R) :
    ((onePair I q G).card : ℝ) ≤ (I.card : ℝ)^2 * R := by
  calc
    ((onePair I q G).card : ℝ) = ∑ a ∈ I, ∑ bc ∈ I ×ˢ I,
          if G < Nat.gcd (q a) (q bc.1) then (1 : ℝ) else 0 := by
      unfold onePair cube
      rw [← sum_boole, sum_product]
    _ = ∑ a ∈ I, ((I.filter fun b => G < Nat.gcd (q b) (q a)).card : ℝ) * I.card := by
      apply sum_congr rfl
      intro a _
      rw [sum_boole, filter_product_left (fun b => G < Nat.gcd (q a) (q b)), card_product, Nat.cast_mul]
      simp only [Nat.gcd_comm (q a)]
    _ ≤ ∑ _a ∈ I, R * (I.card : ℝ) := by
      exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hr a ha) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

/-- Pure six-pair union bound with an arbitrary real single-row budget.
The three pairs involving the dependent fourth gap cost no extra factor. -/
theorem huge_card_le_of_rows {I : Finset ℤ} {q : ℤ → ℕ} {G : ℕ} {R : ℝ}
    (hr : ∀ a ∈ I, ((I.filter fun b => G < Nat.gcd (q b) (q a)).card : ℝ) ≤ R) :
    ((huge I q G).card : ℝ) ≤ 6 * (I.card : ℝ)^2 * R := by
  let S (p : Pair) := (triples I).filter fun t => G < pairGcd q p t
  have hcover : huge I q G ⊆ univ.biUnion S := by
    intro t ht
    obtain ⟨ht,h⟩ := mem_filter.mp ht
    obtain ⟨p,hp⟩ := lt_maxPair_iff.mp h
    exact mem_biUnion.mpr ⟨p, mem_univ _, mem_filter.mpr ⟨ht,hp⟩⟩
  have hinj (p : Pair) : (S p).card ≤ (onePair I q G).card := by
    apply card_le_card_of_injOn (coordinates p) _ (coordinates_injective p).injOn
    intro t ht
    obtain ⟨ht,h⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨coordinates_mem_cube ht p,h⟩
  have hcount : (huge I q G).card ≤ 6 * (onePair I q G).card := calc
    _ ≤ _ := card_le_card hcover
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _p : Pair, (onePair I q G).card := sum_le_sum fun p _ => hinj p
    _ = _ := by simp
  calc
    _ ≤ 6 * ((onePair I q G).card : ℝ) := by exact_mod_cast hcount
    _ ≤ 6 * ((I.card : ℝ)^2 * R) := by gcongr; exact onePair_card_le hr
    _ = _ := by ring

/-- Unnormalized huge-sector count. No upper bound on `G` is required. -/
theorem huge_card_le {I : Finset ℤ} {q : ℤ → ℕ} {C : ℝ} {Y G : ℕ}
    (hr : Rare I q C Y) (hG : 0 < G) :
    ((huge I q G).card : ℝ) ≤ 6 * C * (I.card : ℝ)^3 * (1 / (G : ℝ) + 1 / (Y : ℝ)) := by
  calc
    _ ≤ 6 * (I.card : ℝ)^2 * (C * (I.card : ℝ) * (1 / (G : ℝ) + 1 / (Y : ℝ))) :=
      huge_card_le_of_rows fun a ha => hr (q a) (Or.inl ⟨a,ha,rfl⟩) G hG
    _ = _ := by ring

/-- The elementary finite layer-cake identity, including the zero layer. -/
lemma sum_min_eq_sum_layers {α : Type*} (S : Finset α) (g : α → ℕ) (Y : ℕ) :
    (∑ h ∈ S, (min (g h) Y : ℕ)) = ∑ k ∈ range Y, (S.filter fun h => k < g h).card := by
  have he (h : α) : (range Y).filter (fun k => k < g h) = range (min (g h) Y) := by
    ext k
    simp [and_comm]
  calc
    _ = ∑ h ∈ S, ∑ k ∈ range Y, if k < g h then 1 else 0 := by simp [he]
    _ = _ := by rw [sum_comm]; simp

/-- A one-row logarithmic bound for the first moment truncated at `Y`.
Only positive natural thresholds have to be supplied. -/
theorem sum_min_le_of_rare {α : Type*} {I : Finset α} {g : α → ℕ} {C : ℝ} {Y : ℕ}
    (hC : 1 ≤ C) (hY : 0 < Y)
    (hr : ∀ k : ℕ, 0 < k → k ≤ Y → ((I.filter fun h => k < g h).card : ℝ) ≤
      C * (I.card : ℝ) * (1 / (k : ℝ) + 1 / (Y : ℝ))) :
    ∑ h ∈ I, ((min (g h) Y : ℕ) : ℝ) ≤ C * (I.card : ℝ) * (3 + Real.log Y) := by
  let n := (I.card : ℝ)
  let layer (k : ℕ) : ℝ := (I.filter fun h => k < g h).card
  have hzero : layer 0 ≤ C*n := calc
    _ ≤ n := by dsimp [layer, n]; exact_mod_cast card_filter_le I (fun h => 0 < g h)
    _ ≤ _ := le_mul_of_one_le_left (Nat.cast_nonneg _) hC
  have hCn : 0 ≤ C*n := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hhar : (∑ k ∈ range Y, 1 / ((k+1 : ℕ) : ℝ)) ≤ 1 + Real.log Y := by
    simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
      harmonic_le_one_add_log Y
  have hYY : (∑ _k ∈ range Y, 1 / (Y : ℝ)) = 1 := by
    simp [hY.ne']
  calc
    _ = ∑ k ∈ range Y, layer k := by dsimp [layer]; exact_mod_cast sum_min_eq_sum_layers I g Y
    _ ≤ ∑ k ∈ range (Y+1), layer k := sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega)) (fun _ _ _ => Nat.cast_nonneg _)
    _ = (∑ k ∈ range Y, layer (k+1)) + layer 0 := sum_range_succ' ..
    _ ≤ (∑ k ∈ range Y, C*n*(1 / ((k+1 : ℕ) : ℝ) + 1 / (Y : ℝ))) + C*n := by
      apply add_le_add _ hzero
      exact sum_le_sum fun k hk => hr (k+1) (by omega) (mem_range.mp hk)
    _ = C*n*((∑ k ∈ range Y, 1 / ((k+1 : ℕ) : ℝ)) + 1) + C*n := by
      rw [← mul_sum, sum_add_distrib, hYY]
    _ ≤ C*n*((1 + Real.log Y) + 1) + C*n := by gcongr
    _ = _ := by dsimp [n]; ring

/-- Real-valued truncated gcd, with the modulus depending on the free gap
in the *first* argument, as in `Rare`. -/
def capGcd (Y a B : ℕ) : ℝ := (min (Nat.gcd a B) Y : ℕ)

lemma capGcd_nonneg (Y a B : ℕ) : 0 ≤ capGcd Y a B := Nat.cast_nonneg _

lemma sum_capGcd_le {I : Finset ℤ} {q : ℤ → ℕ} {C : ℝ} {Y B : ℕ}
    (hr : Rare I q C Y) (hC : 1 ≤ C) (hY : 0 < Y) (hB : Admissible I q B) :
    ∑ h ∈ I, capGcd Y (q h) B ≤ C * (I.card : ℝ) * (3 + Real.log Y) :=
  sum_min_le_of_rare hC hY (fun k hk _ => hr B hB k hk)

/-- Independent nonnegative majorant for the squared price on the sector
where all pair gcds are at most `G` and `G² ≤ Y`. In the second factor the
comparison modulus is a product, not a third freely chosen modulus. -/
def cappedProduct (q : ℤ → ℕ) (Y : ℕ) (t : Triple) : ℝ :=
  capGcd Y (q t.2.1) (q t.1) * capGcd Y (q t.2.2) (q t.1 * q t.2.1)

lemma cappedProduct_nonneg (q : ℤ → ℕ) (Y : ℕ) (t : Triple) : 0 ≤ cappedProduct q Y t :=
  mul_nonneg (capGcd_nonneg ..) (capGcd_nonneg ..)

/-- Two successive conditionings in the *independent* cube `I³`. -/
theorem sum_cappedProduct_le_of_rows {I : Finset ℤ} {q : ℤ → ℕ} {Y : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (h₁ : ∀ a ∈ I, ∑ b ∈ I, capGcd Y (q b) (q a) ≤ R)
    (h₂ : ∀ a ∈ I, ∀ b ∈ I, ∑ c ∈ I, capGcd Y (q c) (q a * q b) ≤ R) :
    ∑ t ∈ cube I, cappedProduct q Y t ≤ (I.card : ℝ) * R^2 := by
  unfold cube cappedProduct
  simp only [sum_product]
  calc
    _ = ∑ a ∈ I, ∑ b ∈ I, capGcd Y (q b) (q a) * (∑ c ∈ I, capGcd Y (q c) (q a*q b)) := by
      simp only [mul_sum]
    _ ≤ ∑ a ∈ I, ∑ b ∈ I, capGcd Y (q b) (q a) * R := by
      exact sum_le_sum fun a ha => sum_le_sum fun b hb =>
        mul_le_mul_of_nonneg_left (h₂ a ha b hb) (capGcd_nonneg ..)
    _ = ∑ a ∈ I, (∑ b ∈ I, capGcd Y (q b) (q a)) * R := by simp only [sum_mul]
    _ ≤ ∑ _a ∈ I, R * R := sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (h₁ a ha) hR
    _ = _ := by simp [sq]

/-- Unrestricted truncated product moment. No fourth-gap independence is used. -/
theorem sum_cappedProduct_le {I : Finset ℤ} {q : ℤ → ℕ} {C : ℝ} {Y : ℕ}
    (hr : Rare I q C Y) (hC : 1 ≤ C) (hY : 0 < Y) :
    ∑ t ∈ cube I, cappedProduct q Y t ≤ C^2 * (I.card : ℝ)^3 * (3 + Real.log Y)^2 := by
  have hlog : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast hY)
  have h₁ (a : ℤ) (ha : a ∈ I) := sum_capGcd_le hr hC hY (Or.inl ⟨a,ha,rfl⟩)
  have h₂ (a : ℤ) (ha : a ∈ I) (b : ℤ) (hb : b ∈ I) :=
    sum_capGcd_le hr hC hY (Or.inr ⟨a,ha,b,hb,rfl⟩)
  calc
    _ ≤ (I.card : ℝ) * (C * (I.card : ℝ) * (3 + Real.log Y))^2 :=
      sum_cappedProduct_le_of_rows (by positivity) h₁ h₂
    _ = _ := by ring

/-- Gcd with an lcm is at most gcd with the product. -/
lemma gcd_lcm_le_prod (a b : ℕ) {c : ℕ} (hc : 0 < c) :
    Nat.gcd (Nat.lcm a b) c ≤ Nat.gcd c (a*b) := by
  rw [Nat.gcd_comm (Nat.lcm a b)]
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hc)
    (Nat.gcd_dvd_gcd_of_dvd_right c (Nat.lcm_dvd_mul a b))

/-- Thus even the comparison with the full product costs at most `G²`
when the two pairs involving `c` have gcd at most `G`. -/
lemma gcd_prod_le_pair_prod (a b : ℕ) {c : ℕ} (hc : 0 < c) :
    Nat.gcd c (a*b) ≤ Nat.gcd a c * Nat.gcd b c := by
  rw [Nat.gcd_comm a c, Nat.gcd_comm b c]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hc) (Nat.gcd_pos_of_pos_left _ hc))
    (gcd_mul_dvd_mul_gcd c a b)

lemma price_sq_le_cappedProduct {q : ℤ → ℕ} {t : Triple} {G Y : ℕ}
    (hc : 0 < q t.2.2) (hmax : maxPair q t ≤ G) (hGY : G^2 ≤ Y) :
    price q t ^ 2 ≤ cappedProduct q Y t := by
  let a := q t.1
  let b := q t.2.1
  let c := q t.2.2
  have h₁₂ : Nat.gcd a b ≤ G := maxPair_le_iff.mp hmax .p12
  have h₁₃ : Nat.gcd a c ≤ G := maxPair_le_iff.mp hmax .p13
  have h₂₃ : Nat.gcd b c ≤ G := maxPair_le_iff.mp hmax .p23
  have h₁₂Y : Nat.gcd a b ≤ Y := h₁₂.trans ((Nat.le_self_pow (by decide : 2≠0) G).trans hGY)
  have hprod : Nat.gcd c (a*b) ≤ Y := calc
    _ ≤ Nat.gcd a c * Nat.gcd b c := gcd_prod_le_pair_prod a b hc
    _ ≤ G*G := Nat.mul_le_mul h₁₃ h₂₃
    _ ≤ Y := by simpa only [sq] using hGY
  rw [price_sq]
  change (Nat.gcd a b : ℝ) * Nat.gcd (Nat.lcm a b) c ≤
    ((min (Nat.gcd b a) Y : ℕ) : ℝ) * ((min (Nat.gcd c (a*b)) Y : ℕ) : ℝ)
  rw [Nat.gcd_comm b a, min_eq_left h₁₂Y, min_eq_left hprod]
  exact_mod_cast Nat.mul_le_mul_left (Nat.gcd a b) (gcd_lcm_le_prod a b hc)

/-- An L² bound on any eligible sector on which all pair gcds are at most
`G`, with `G² ≤ Y`. In particular the input to Cauchy is independent of `D`. -/
theorem sum_price_sq_le {I : Finset ℤ} {q : ℤ → ℕ} {C : ℝ} {Y G : ℕ} {S : Finset Triple}
    (hr : Rare I q C Y) (hC : 1 ≤ C) (hY : 0 < Y) (hq : ∀ h ∈ I, 0 < q h)
    (hGY : G^2 ≤ Y) (hS : S ⊆ cube I) (hmax : ∀ t ∈ S, maxPair q t ≤ G) :
    ∑ t ∈ S, price q t ^ 2 ≤ C^2 * (I.card : ℝ)^3 * (3 + Real.log Y)^2 := by
  calc
    _ ≤ ∑ t ∈ S, cappedProduct q Y t := by
      apply sum_le_sum
      intro t ht
      exact price_sq_le_cappedProduct (hq _ (mem_product.mp (mem_product.mp (hS ht)).2).2)
        (hmax t ht) hGY
    _ ≤ ∑ t ∈ cube I, cappedProduct q Y t :=
      sum_le_sum_of_subset_of_nonneg hS (fun t _ _ => cappedProduct_nonneg ..)
    _ ≤ _ := sum_cappedProduct_le hr hC hY

/-- Main intermediate price. Restrict the second moment to `middle` but use
the six-pair rare count for its support. Only `G² ≤ Y` is needed, so this
applies in particular to `G⁸ ≤ Y`. No normalization by `#I` or by `#middle`. -/
theorem middle_sum_le {I : Finset ℤ} {q : ℤ → ℕ} {C : ℝ} {Y D G : ℕ}
    (hr : Rare I q C Y) (hC : 1 ≤ C) (hq : ∀ h ∈ I, 0 < q h)
    (hD : 0 < D) (hDG : D ≤ G) (hGY : G^2 ≤ Y) :
    ∑ t ∈ middle I q D G, price q t ≤
      4 * C^2 * (I.card : ℝ)^3 * (3 + Real.log Y) / Real.sqrt D := by
  let S := middle I q D G
  let n := (I.card : ℝ)
  let L := 3 + Real.log Y
  have hDY : D ≤ Y := hDG.trans ((Nat.le_self_pow (by decide : 2≠0) G).trans hGY)
  have hY : 0 < Y := lt_of_lt_of_le hD hDY
  have hL : 0 ≤ L := by
    have := Real.log_nonneg (x := (Y : ℝ)) (by exact_mod_cast hY)
    dsimp [L]; linarith
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hC0 : 0 ≤ C := by linarith
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hcard : (S.card : ℝ) ≤ 12 * C * n^3 / D := calc
    _ ≤ ((huge I q D).card : ℝ) := by
      exact_mod_cast card_le_card (middle_subset_huge I q D G)
    _ ≤ 6 * C * n^3 * (1 / (D : ℝ) + 1 / (Y : ℝ)) := huge_card_le hr hD
    _ ≤ 6 * C * n^3 * (1 / (D : ℝ) + 1 / (D : ℝ)) := by
      gcongr
    _ = _ := by ring
  have hs : S ⊆ cube I := fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1
  have hm : ∀ t ∈ S, maxPair q t ≤ G := fun _ ht => (mem_filter.mp ht).2.2
  have hsq : (∑ t ∈ S, price q t)^2 ≤ (12*C*n^3 / D) * (C^2*n^3*L^2) :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul hcard
      (sum_price_sq_le hr hC hY hq hGY hs hm) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hcst : 12*C^3 ≤ 16*C^4 := mul_le_mul (by norm_num) (pow_le_pow_right₀ hC (by decide))
    (by positivity) (by norm_num)
  apply (le_div_iff₀ (Real.sqrt_pos_of_pos hDr)).2
  apply le_of_sq_le_sq _ (by change 0 ≤ 4 * C^2 * n^3 * L; positivity)
  calc
    ((∑ t ∈ S, price q t) * Real.sqrt D)^2 = (∑ t ∈ S, price q t)^2 * D := by
      rw [mul_pow, Real.sq_sqrt hDr.le]
    _ ≤ ((12*C*n^3 / D) * (C^2*n^3*L^2)) * D := mul_le_mul_of_nonneg_right hsq hDr.le
    _ = (12*C^3) * n^6 * L^2 := by field_simp
    _ ≤ (16*C^4) * n^6 * L^2 := by gcongr
    _ = (4 * C^2 * n^3 * L)^2 := by ring

/-- Direct natural eighth-power interface for the intermediate cutoff. -/
theorem middle_sum_le_eighth {I : Finset ℤ} {q : ℤ → ℕ} {C : ℝ} {Y D G : ℕ}
    (hr : Rare I q C Y) (hC : 1 ≤ C) (hq : ∀ h ∈ I, 0 < q h)
    (hD : 0 < D) (hDG : D ≤ G) (hGY : G^8 ≤ Y) :
    ∑ t ∈ middle I q D G, price q t ≤
      4 * C^2 * (I.card : ℝ)^3 * (3 + Real.log Y) / Real.sqrt D :=
  middle_sum_le hr hC hq hD hDG
    ((Nat.pow_le_pow_right (lt_of_lt_of_le hD hDG) (by decide : 2 ≤ 8)).trans hGY)

/-- Any further restrictions on the selected triples only decrease their price. -/
theorem middle_sum_le_of_subset {I : Finset ℤ} {q : ℤ → ℕ} {C : ℝ} {Y D G : ℕ}
    {S : Finset Triple} (hS : S ⊆ middle I q D G)
    (hr : Rare I q C Y) (hC : 1 ≤ C) (hq : ∀ h ∈ I, 0 < q h)
    (hD : 0 < D) (hDG : D ≤ G) (hGY : G^2 ≤ Y) :
    ∑ t ∈ S, price q t ≤ 4 * C^2 * (I.card : ℝ)^3 * (3 + Real.log Y) / Real.sqrt D :=
  (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => price_nonneg ..)).trans
    (middle_sum_le hr hC hq hD hDG hGY)

/-- A uniform row estimate survives any injective selection into the original
records. Comparison moduli are transported from genuine selected records. -/
theorem RareOn.pullback {α β : Type*} {S : Finset α} {T : Finset β} {q : β → ℕ}
    {C : ℝ} {M Y : ℕ} (hr : RareOn T q C M Y) {f : α → β}
    (hf : ∀ h ∈ S, f h ∈ T) (hinj : Set.InjOn f (↑S : Set α)) :
    RareOn S (fun h => q (f h)) C M Y := by
  intro B hB k hk
  have hB' : Admissible T q B := by
    obtain ⟨a,ha,h⟩ | ⟨a,ha,b,hb,h⟩ := hB
    · exact Or.inl ⟨f a,hf a ha,h⟩
    · exact Or.inr ⟨f a,hf a ha,f b,hf b hb,h⟩
  refine le_trans (b := ((T.filter fun a => k < Nat.gcd (q a) B).card : ℝ)) ?_
    (hr B hB' k hk)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn f
  · intro h hh
    obtain ⟨hh,hg⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨hf h hh,hg⟩
  · exact hinj.mono (by intro h hh; exact (mem_filter.mp hh).1)

/-- In particular `pick` can be chosen adaptively (e.g. maximize a tail on
each physical gap). Only actual label membership and the gap equation enter. -/
theorem rareOn_of_pick {β : Type*} {S : Finset ℤ} {T : Finset β} {q : β → ℕ}
    {C : ℝ} {M Y : ℕ} (hr : RareOn T q C M Y) (gap : β → ℤ) (pick : ℤ → β)
    (hpick : ∀ h ∈ S, pick h ∈ T ∧ gap (pick h) = h) :
    RareOn S (fun h => q (pick h)) C M Y := by
  apply hr.pullback (fun h hh => (hpick h hh).1)
  intro x hx y hy hxy
  exact (hpick x hx).2.symm.trans ((congrArg gap hxy).trans (hpick y hy).2)

/-- Cast-free sufficient input for integer arithmetic budgets. All products
and the entire inequality in the hypothesis live in `ℕ`; no floor errors. -/
theorem rareOn_of_nat {α : Type*} {I : Finset α} {q : α → ℕ} {K M Y : ℕ}
    (hY : 0 < Y) (hr : ∀ B, Admissible I q B → ∀ k : ℕ, 0 < k →
      (I.filter fun h => k < Nat.gcd (q h) B).card * k * Y ≤ K*M*(Y+k)) :
    RareOn I q (K : ℝ) M Y := by
  intro B hB k hk
  calc
    _ ≤ (K : ℝ)*M*((Y : ℝ)+k) / ((k : ℝ)*Y) := by
      apply (le_div_iff₀ (by positivity)).2
      rw [← mul_assoc]
      exact_mod_cast hr B hB k hk
    _ = _ := by field_simp

/-- Huge-sector count with an absolute one-row budget `C*M`, useful on a
sparse active gap set. The two genuinely free choices still cost `#I²`. -/
theorem huge_card_le_budget {I : Finset ℤ} {q : ℤ → ℕ} {C : ℝ} {M Y G : ℕ}
    (hr : RareOn I q C M Y) (hG : 0 < G) :
    ((huge I q G).card : ℝ) ≤ 6*C*(I.card : ℝ)^2*M*(1/(G : ℝ)+1/(Y : ℝ)) := by
  calc
    _ ≤ 6*(I.card : ℝ)^2 * (C*(M : ℝ)*(1/(G : ℝ)+1/(Y : ℝ))) :=
      huge_card_le_of_rows fun a ha => hr (q a) (Or.inl ⟨a,ha,rfl⟩) G hG
    _ = _ := by ring

/-- Intermediate price for an arbitrary active gap set of size at most `M`,
assuming only the rare estimate on that active set at budget `C*M`. Empty
active sets are allowed and `q` is unrestricted off `I`. -/
theorem middle_sum_le_budget {I : Finset ℤ} {q : ℤ → ℕ} {C : ℝ} {M Y D G : ℕ}
    (hr : RareOn I q C M Y) (hC : 1 ≤ C) (hI : I.card ≤ M) (hq : ∀ h ∈ I, 0 < q h)
    (hD : 0 < D) (hDG : D ≤ G) (hGY : G^2 ≤ Y) :
    ∑ t ∈ middle I q D G, price q t ≤
      4*C^2*(I.card : ℝ)*(M : ℝ)^2*(3 + Real.log Y) / Real.sqrt D := by
  by_cases h0 : I = ∅
  · simp [h0, middle, triples]
  have hn : 0 < (I.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  have hCn : 1 ≤ C*M/(I.card : ℝ) := by
    apply (le_div_iff₀ hn).2
    rw [one_mul]
    exact (Nat.cast_le.mpr hI).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hC)
  have hnrare : Rare I q (C*M/(I.card : ℝ)) Y := by
    intro B hB k hk
    rw [div_mul_cancel₀ _ hn.ne']
    exact hr B hB k hk
  calc
    _ ≤ 4*(C*M/(I.card : ℝ))^2*(I.card : ℝ)^3*(3 + Real.log Y)/Real.sqrt D :=
      middle_sum_le hnrare hCn hq hD hDG hGY
    _ = _ := by
      congr 2
      field_simp

/-- Literal real eighth-root cutoff, without rounding a real threshold. -/
theorem middle_sum_le_rpow {I : Finset ℤ} {q : ℤ → ℕ} {C : ℝ} {Y D G : ℕ}
    (hr : Rare I q C Y) (hC : 1 ≤ C) (hq : ∀ h ∈ I, 0 < q h)
    (hD : 0 < D) (hDG : D ≤ G) (hGY : (G : ℝ) ≤ (Y : ℝ)^(1/8 : ℝ)) :
    ∑ t ∈ middle I q D G, price q t ≤
      4*C^2*(I.card : ℝ)^3*(3 + Real.log Y) / Real.sqrt D := by
  apply middle_sum_le_eighth hr hC hq hD hDG
  have hg := pow_le_pow_left₀ (Nat.cast_nonneg G : 0 ≤ (G : ℝ)) hGY 8
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Y)] at hg
  norm_num at hg
  exact_mod_cast hg

/-- Literal sum with a sector indicator on the eligible triples. -/
theorem middle_indicator_sum_le {I : Finset ℤ} {q : ℤ → ℕ} {C : ℝ} {Y D G : ℕ}
    (hr : Rare I q C Y) (hC : 1 ≤ C) (hq : ∀ h ∈ I, 0 < q h)
    (hD : 0 < D) (hDG : D ≤ G) (hGY : G^2 ≤ Y) :
    (∑ t ∈ triples I, if D < maxPair q t ∧ maxPair q t ≤ G then price q t else 0) ≤
      4*C^2*(I.card : ℝ)^3*(3 + Real.log Y) / Real.sqrt D := by
  simpa only [middle, sum_filter] using middle_sum_le hr hC hq hD hDG hGY

lemma maxPair_le_iff_six {q : ℤ → ℕ} {t : Triple} {k : ℕ} :
    maxPair q t ≤ k ↔
      Nat.gcd (q t.1) (q t.2.1) ≤ k ∧ Nat.gcd (q t.1) (q t.2.2) ≤ k ∧
      Nat.gcd (q t.1) (q (fourth t)) ≤ k ∧ Nat.gcd (q t.2.1) (q t.2.2) ≤ k ∧
      Nat.gcd (q t.2.1) (q (fourth t)) ≤ k ∧ Nat.gcd (q t.2.2) (q (fourth t)) ≤ k := by
  rw [maxPair_le_iff]
  constructor
  · intro h
    exact ⟨h .p12,h .p13,h .p14,h .p23,h .p24,h .p34⟩
  · rintro ⟨h₁₂,h₁₃,h₁₄,h₂₃,h₂₄,h₃₄⟩ p
    cases p <;> assumption

lemma lt_maxPair_iff_six {q : ℤ → ℕ} {t : Triple} {k : ℕ} :
    k < maxPair q t ↔
      k < Nat.gcd (q t.1) (q t.2.1) ∨ k < Nat.gcd (q t.1) (q t.2.2) ∨
      k < Nat.gcd (q t.1) (q (fourth t)) ∨ k < Nat.gcd (q t.2.1) (q t.2.2) ∨
      k < Nat.gcd (q t.2.1) (q (fourth t)) ∨ k < Nat.gcd (q t.2.2) (q (fourth t)) := by
  rw [← not_le, maxPair_le_iff_six]
  omega

/-- Converts a uniform count for all positive moduli of polynomially bounded
height to our input: selecting one or two row moduli at most `H` costs `H²`. -/
lemma Admissible.pos_and_le_sq {α : Type*} {I : Finset α} {q : α → ℕ} {B H : ℕ}
    (hB : Admissible I q B) (hq : ∀ h ∈ I, 0 < q h ∧ q h ≤ H) : 0 < B ∧ B ≤ H^2 := by
  obtain ⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,rfl⟩ := hB
  · exact ⟨(hq a ha).1,(hq a ha).2.trans (Nat.le_self_pow (by decide) _)⟩
  · exact ⟨Nat.mul_pos (hq a ha).1 (hq b hb).1, by
      rw [sq]; exact Nat.mul_le_mul (hq a ha).2 (hq b hb).2⟩

end E773.TailPrice
