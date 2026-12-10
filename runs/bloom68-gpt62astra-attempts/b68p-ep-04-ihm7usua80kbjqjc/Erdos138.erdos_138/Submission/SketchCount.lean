import Mathlib

/-!
# Counting digit-residue words on a progression

The carry in a single digit is a row of floors of a rational affine function
of time. Such a row is determined by just two natural numbers: its sum and
its time-weighted sum. This avoids both a denominator bound and an enumeration
of cells in a line arrangement.

* `digitWord_mem_wordCover`: one finite cover for all bases divisible by a
  fixed positive `P`, and all natural starts and steps, without range bounds.
* `wordCover_card_le`: at most `(P^2 * (k^2 + 1) * (k^3 + 1))^r` words in
  this cover, by `momentCode_injective` for each carry and two residues per digit.
* `realizableWords_ncard_le_four_mul_add_one`: for `P = 4*k+1`, the exact
  set of realizable words has at most `(k+2)^(9*r)` elements.
-/

namespace E138Sketch

/-- A rational affine function sampled at times `0, …, k-1` and rounded down
(to naturals; the inputs of interest are nonnegative). -/
def floorRow (k : ℕ) (α β : ℚ) (t : Fin k) : ℕ := ⌊α + (t.val : ℚ) * β⌋₊

/-- Zeroth and first time moments of a row. -/
def moments {k : ℕ} (u : Fin k → ℕ) : ℕ × ℕ :=
  (∑ t, u t, ∑ t, t.val * u t)

/-- Equal moments force equal floor rows. The product of the difference of the
unrounded inputs with the difference of their floors is nonnegative at every
time. Its sum vanishes by affineness and the two moment identities. -/
theorem floorRow_eq_of_moments_eq {k : ℕ} {α β γ η : ℚ}
    (h : moments (floorRow k α β) = moments (floorRow k γ η)) :
    floorRow k α β = floorRow k γ η := by
  let u := floorRow k α β
  let v := floorRow k γ η
  let δ (t : Fin k) : ℚ := (u t : ℚ) - v t
  let x (t : Fin k) : ℚ := α + t.val * β
  let y (t : Fin k) : ℚ := γ + t.val * η
  have h₀ : (∑ t, (u t : ℚ)) = ∑ t, (v t : ℚ) := by
    exact_mod_cast (congrArg Prod.fst h : (∑ t, u t) = ∑ t, v t)
  have h₁ : (∑ t : Fin k, (t.val : ℚ) * u t) = ∑ t : Fin k, (t.val : ℚ) * v t := by
    exact_mod_cast (congrArg Prod.snd h : (∑ t, t.val * u t) = ∑ t, t.val * v t)
  have hz₀ : ∑ t, δ t = 0 := by simp only [δ, Finset.sum_sub_distrib, h₀, sub_self]
  have hz₁ : (∑ t : Fin k, (t.val : ℚ) * δ t) = 0 := by
    simp only [δ, mul_sub, Finset.sum_sub_distrib, h₁, sub_self]
  have hdot : (∑ t, (x t - y t) * δ t) = 0 := calc
    _ = ∑ t : Fin k, ((α - γ) * δ t + (β - η) * ((t.val : ℚ) * δ t)) := by
      apply Finset.sum_congr rfl
      intro t _
      dsimp only [x, y]
      ring
    _ = 0 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz₀, hz₁]; ring
  have hnn (t : Fin k) : 0 ≤ (x t - y t) * δ t := by
    rcases le_total (x t) (y t) with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
        (sub_nonpos.mpr (Nat.cast_le.mpr (Nat.floor_mono hxy)))
    · exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.floor_mono hyx)))
  have he := (Fintype.sum_eq_zero_iff_of_nonneg hnn).mp hdot
  funext t
  rcases mul_eq_zero.mp (congrFun he t) with e | e
  · exact congrArg Nat.floor (sub_eq_zero.mp e)
  · exact Nat.cast_injective (R := ℚ) (sub_eq_zero.mp e)

/-- The set of possible carry rows, independently of any digit base. -/
def floorRows (k : ℕ) : Set (Fin k → ℕ) :=
  {u | ∃ α ∈ Set.Ico (0 : ℚ) 1, ∃ β ∈ Set.Ico (0 : ℚ) 1, u = floorRow k α β}

private theorem floorRows_le_time {k : ℕ} {u : Fin k → ℕ} (hu : u ∈ floorRows k) (t : Fin k) :
    u t ≤ t.val := by
  rcases hu with ⟨α, hα, β, hβ, rfl⟩
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt' (Nat.succ_ne_zero _)).mpr
  push_cast
  have hmul := mul_le_mul_of_nonneg_left hβ.2.le (Nat.cast_nonneg (α := ℚ) t.val)
  linarith [hα.2]

/-- Bounds on the two certificate fields; in particular they are independent
of the denominators of the affine parameters. -/
theorem moments_le {k : ℕ} {u : Fin k → ℕ} (hu : u ∈ floorRows k) :
    (moments u).1 ≤ k ^ 2 ∧ (moments u).2 ≤ k ^ 3 := by
  have hb (t : Fin k) : u t ≤ k := (floorRows_le_time hu t).trans t.isLt.le
  constructor
  · calc (∑ t, u t) ≤ ∑ _ : Fin k, k := Finset.sum_le_sum fun t _ => hb t
         _ = k ^ 2 := by simp [pow_two]
  · calc (∑ t : Fin k, t.val * u t) ≤ ∑ _ : Fin k, k * k :=
           Finset.sum_le_sum fun t _ => Nat.mul_le_mul t.isLt.le (hb t)
         _ = k ^ 3 := by simp [pow_succ, mul_assoc]

/-- A polynomial-size certificate for a carry row. -/
def momentCode {k : ℕ} (u : floorRows k) : Fin (k ^ 2 + 1) × Fin (k ^ 3 + 1) :=
  (⟨(moments u.val).1, Nat.lt_succ_of_le (moments_le u.property).1⟩,
   ⟨(moments u.val).2, Nat.lt_succ_of_le (moments_le u.property).2⟩)

theorem momentCode_injective (k : ℕ) : Function.Injective (momentCode (k := k)) := by
  intro u v h
  have hm : moments u.val = moments v.val := Prod.ext
    (congrArg (fun c => c.1.val) h) (congrArg (fun c => c.2.val) h)
  rcases u.property with ⟨α, _, β, _, hu⟩
  rcases v.property with ⟨γ, _, η, _, hv⟩
  exact Subtype.ext (hu.trans ((floorRow_eq_of_moments_eq (hu ▸ hv ▸ hm)).trans hv.symm))

noncomputable instance (k : ℕ) : Fintype (floorRows k) :=
  Fintype.ofInjective _ (momentCode_injective k)

theorem card_floorRows_le (k : ℕ) : Fintype.card (floorRows k) ≤ (k ^ 2 + 1) * (k ^ 3 + 1) := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective _ (momentCode_injective k)

/-- The two residues of the integral parts of the affine function, and its
fractional-part carry row. -/
abbrev RowSketch (k P : ℕ) := Fin P × Fin P × floorRows k

/-- Words are indexed by time first, then by digit (least significant first). -/
abbrev Word (k r : ℕ) := Fin k → Fin r → ℕ

def readRow {k P : ℕ} (s : RowSketch k P) (t : Fin k) : ℕ :=
  (s.1.val + t.val * s.2.1.val + s.2.2.val t) % P

def readWord {k r P : ℕ} (s : Fin r → RowSketch k P) : Word k r :=
  fun t i => readRow (s i) t

/-- Finite cover of the words, allowing each coordinate to choose its own
sketch independently. The cover is uniform even in the base. -/
noncomputable def wordCover (k r P : ℕ) : Finset (Word k r) :=
  Finset.univ.image (readWord (k := k) (r := r) (P := P))

theorem wordCover_card_le (k r P : ℕ) :
    (wordCover k r P).card ≤ (P ^ 2 * (k ^ 2 + 1) * (k ^ 3 + 1)) ^ r := calc
  _ ≤ Fintype.card (Fin r → RowSketch k P) := Finset.card_image_le
  _ = (P ^ 2 * Fintype.card (floorRows k)) ^ r := by
    simp [RowSketch, pow_two, mul_assoc]
  _ ≤ _ := by
    apply Nat.pow_le_pow_left
    simpa only [mul_assoc] using Nat.mul_le_mul_left (P ^ 2) (card_floorRows_le k)

/-- In particular this applies to `P = 4*k+1`. -/
theorem wordCover_card_le_poly {k r P : ℕ} (hP : P ≤ (k + 2) ^ 2) :
    (wordCover k r P).card ≤ (k + 2) ^ (9 * r) := by
  rw [pow_mul]
  refine (wordCover_card_le k r P).trans (Nat.pow_le_pow_left ?_ r)
  have h₂ : k ^ 2 + 1 ≤ (k + 2) ^ 2 := by nlinarith [Nat.zero_le k]
  have h₃ : k ^ 3 + 1 ≤ (k + 2) ^ 3 := by nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2)]
  calc
    _ ≤ ((k + 2) ^ 2) ^ 2 * (k + 2) ^ 2 * (k + 2) ^ 3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hP 2) h₂) h₃
    _ = (k + 2) ^ 9 := by ring

/-- The rational fractional part of natural-number division by `B`, with
value zero for `B = 0`. -/
def residueFrac (v B : ℕ) : ℚ := ((v % B : ℕ) : ℚ) / B

theorem residueFrac_mem_Ico (v B : ℕ) : residueFrac v B ∈ Set.Ico (0 : ℚ) 1 := by
  rcases B.eq_zero_or_pos with rfl | hB
  · simp [residueFrac]
  · constructor
    · unfold residueFrac
      positivity
    · exact (div_lt_one (by exact_mod_cast hB : 0 < (B : ℚ))).mpr (by exact_mod_cast Nat.mod_lt v hB)

/-- Euclidean division splits the progression quotient into integral-affine
and floor-affine parts. No bound on `a` or `d` is needed. -/
theorem quotient_eq_floorRow {k : ℕ} (a d B : ℕ) (t : Fin k) :
    (a + t.val * d) / B = a / B + t.val * (d / B) +
      floorRow k (residueFrac a B) (residueFrac d B) t := by
  have hf : floorRow k (residueFrac a B) (residueFrac d B) t =
      (a % B + t.val * (d % B)) / B := by
    simpa only [floorRow, residueFrac, ← mul_div_assoc, ← add_div, Nat.cast_add, Nat.cast_mul] using
      Nat.floor_div_eq_div (K := ℚ) (a % B + t.val * (d % B)) B
  rw [hf]
  rcases B.eq_zero_or_pos with rfl | hB
  · simp
  · have hx : a + t.val * d = B * (a / B + t.val * (d / B)) + (a % B + t.val * (d % B)) := calc
      _ = (B * (a / B) + a % B) + t.val * (B * (d / B) + d % B) := by rw [Nat.div_add_mod, Nat.div_add_mod]
      _ = _ := by ring
    rw [hx, Nat.mul_add_div hB]

private def quotientSketch (k P a d B : ℕ) (hP : 0 < P) : RowSketch k P :=
  (⟨a / B % P, Nat.mod_lt _ hP⟩, ⟨d / B % P, Nat.mod_lt _ hP⟩,
   ⟨floorRow k (residueFrac a B) (residueFrac d B), residueFrac a B, residueFrac_mem_Ico a B,
    residueFrac d B, residueFrac_mem_Ico d B, rfl⟩)

private theorem read_quotientSketch {k P : ℕ} (a d B : ℕ) (hP : 0 < P) (t : Fin k) :
    readRow (quotientSketch k P a d B hP) t = (a + t.val * d) / B % P := by
  rw [quotient_eq_floorRow a d B t]
  exact ((Nat.mod_modEq (a / B) P).add ((Nat.mod_modEq (d / B) P).mul_left t.val)).add_right _

/-- The actual digit-modulus word of a progression with natural start and step. -/
def digitWord (k r b P a d : ℕ) : Word k r :=
  fun t i => (a + t.val * d) / b ^ i.val % b % P

/-- All progressions, over **any** base divisible by `P`, land in the same
finite cover. This also handles empty time or coordinate types. -/
theorem digitWord_mem_wordCover {k r b P : ℕ} (a d : ℕ) (hP : 0 < P) (hb : P ∣ b) :
    digitWord k r b P a d ∈ wordCover k r P := by
  refine Finset.mem_image.mpr ⟨fun i => quotientSketch k P a d (b ^ i.val) hP, Finset.mem_univ _, ?_⟩
  funext t i
  change readRow _ t = (a + t.val * d) / b ^ i.val % b % P
  rw [Nat.mod_mod_of_dvd _ hb]
  exact read_quotientSketch a d (b ^ i.val) hP t

/-- The exact set at one base, with arbitrary natural starts and steps. -/
def realizableWords (k r b P : ℕ) : Set (Word k r) :=
  {w | ∃ a d : ℕ, digitWord k r b P a d = w}

theorem realizableWords_subset_wordCover {k r b P : ℕ} (hP : 0 < P) (hb : P ∣ b) :
    realizableWords k r b P ⊆ (wordCover k r P : Set (Word k r)) := by
  rintro _ ⟨a, d, rfl⟩
  exact digitWord_mem_wordCover a d hP hb

theorem realizableWords_finite {k r b P : ℕ} (hP : 0 < P) (hb : P ∣ b) :
    (realizableWords k r b P).Finite :=
  (wordCover k r P).finite_toSet.subset (realizableWords_subset_wordCover hP hb)

theorem realizableWords_ncard_le_cover {k r b P : ℕ} (hP : 0 < P) (hb : P ∣ b) :
    (realizableWords k r b P).ncard ≤ (wordCover k r P).card := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (realizableWords_subset_wordCover hP hb) (wordCover k r P).finite_toSet

theorem realizableWords_ncard_le {k r b P : ℕ} (hP : 0 < P) (hb : P ∣ b) :
    (realizableWords k r b P).ncard ≤ (P ^ 2 * (k ^ 2 + 1) * (k ^ 3 + 1)) ^ r :=
  (realizableWords_ncard_le_cover hP hb).trans (wordCover_card_le k r P)

/-- Polynomial bound at the modulus `4*k+1`, with no range restrictions at all. -/
theorem realizableWords_ncard_le_four_mul_add_one {k r b : ℕ} (hb : 4 * k + 1 ∣ b) :
    (realizableWords k r b (4 * k + 1)).ncard ≤ (k + 2) ^ (9 * r) :=
  (realizableWords_ncard_le_cover (by omega) hb).trans (wordCover_card_le_poly (by nlinarith))

end E138Sketch
