import Submission.Research.AntiWitness
import Submission.Research.Trim
import Submission.Research.FanoLowerOrig
import Submission.Research.RigidityNums

/-!
# Extremal incidence profile for the rectangle and oriented anti-Fano family

`z n` is the largest number of incidences on `n` points and `n` lines avoiding
both forbidden patterns. The point and line labels are separate, even when the
underlying types coincide. The anti-Fano prohibition asks only for the positive
edges, not for the absence of any other incidences among the images.
-/

namespace Erdos713.FamilyProfile

open FanoChart Trim

variable {P L P' L' : Type*}

/-- An oriented, positive copy: one embedding on each side and all prescribed incidences. -/
def PositiveOccurrence (I : P → L → Prop) : Prop :=
  ∃ (p : Fin 7 ↪ P) (l : Fin 8 ↪ L), ∀ i j, AntiWitness.Edge i j → I (p i) (l j)

/-- Forbids a positive anti-Fano copy, not merely an induced copy. -/
def AntiFree (I : P → L → Prop) : Prop := ¬ PositiveOccurrence I

theorem positive_of_occurrence {I : P → L → Prop} (F : AntiWitness.Occurrence I) :
    PositiveOccurrence I := ⟨F.pts, F.lines, fun _ _ ↦ F.incident⟩

/-- Positive and exact copies are different notions: the complete relation realizes
every required edge but cannot realize even the nonedge `(0,1)` of the exact table. -/
theorem positive_without_exact :
    ∃ I : Fin 8 → Fin 8 → Prop, PositiveOccurrence I ∧ ¬ Nonempty (AntiWitness.Occurrence I) := by
  refine ⟨fun _ _ ↦ True, ⟨Fin.castSuccEmb, Function.Embedding.refl _, fun _ _ _ ↦ trivial⟩, ?_⟩
  rintro ⟨F⟩
  exact (by decide : ¬ AntiWitness.Edge 0 1) ((F.incident_iff 0 1).mp trivial)

theorem PositiveOccurrence.mono {I J : P → L → Prop} (h : PositiveOccurrence I) (hIJ : I ≤ J) :
    PositiveOccurrence J := by
  obtain ⟨p, l, hp⟩ := h
  exact ⟨p, l, fun i j e ↦ hIJ _ _ (hp i j e)⟩

theorem AntiFree.mono {I J : P → L → Prop} (h : AntiFree I) (hJI : J ≤ I) : AntiFree J :=
  fun hJ ↦ h (hJ.mono hJI)

theorem AntiFree.comap {I : P → L → Prop} (h : AntiFree I) (p : P' ↪ P) (l : L' ↪ L) :
    AntiFree (fun a b ↦ I (p a) (l b)) := by
  rintro ⟨a, b, hE⟩
  exact h ⟨a.trans p, b.trans l, hE⟩

/-- The set of edge counts of admissible, balanced systems. -/
def counts (n : ℕ) : Set ℕ :=
  {e | ∃ I : Fin n → Fin n → Prop, NoC4 I ∧ AntiFree I ∧ incidences I = e}

private theorem counts_nonempty (n : ℕ) : (counts n).Nonempty := by
  refine ⟨_, (fun _ _ ↦ False), ?_, ?_, rfl⟩
  · exact fun _ _ _ _ h ↦ h.elim
  · rintro ⟨p, l, h⟩
    exact h 0 0 (by decide)

private theorem counts_bddAbove (n : ℕ) : BddAbove (counts n) := by
  classical
  refine ⟨n * n, ?_⟩
  rintro _ ⟨I, _, _, rfl⟩
  rw [incidences_eq_card]
  exact (Finset.card_le_univ _).trans_eq (by simp)

/-- Maximum number of edges of a balanced rectangle-free, positive-anti-Fano-free relation. -/
noncomputable def z (n : ℕ) : ℕ := sSup (counts n)

theorem incidences_le_z {n : ℕ} {I : Fin n → Fin n → Prop} (hI : NoC4 I) (hF : AntiFree I) :
    incidences I ≤ z n := le_csSup (counts_bddAbove n) ⟨I, hI, hF, rfl⟩

theorem z_attained (n : ℕ) :
    ∃ I : Fin n → Fin n → Prop, NoC4 I ∧ AntiFree I ∧ incidences I = z n :=
  Nat.sSup_mem (counts_nonempty n) (counts_bddAbove n)

/-- Reindexing either side bijectively preserves the incidence count. -/
theorem incidences_relabel [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
    (I : P → L → Prop) (p : P' ≃ P) (l : L' ≃ L) :
    incidences (fun a b ↦ I (p a) (l b)) = incidences I := by
  classical
  apply Fintype.sum_equiv p
  intro a
  simp only [degree, neighbors, Finset.card_filter]
  exact l.sum_comp (fun b ↦ if I (p a) b then (1 : ℕ) else 0)

/-- One can give the candidate system on arbitrary finite point and line types. -/
theorem incidences_le_z_of_card [Fintype P] [Fintype L] {n : ℕ} {I : P → L → Prop}
    (hP : Fintype.card P = n) (hL : Fintype.card L = n) (hI : NoC4 I) (hF : AntiFree I) :
    incidences I ≤ z n := by
  let p := (Fintype.equivFinOfCardEq hP).symm
  let l := (Fintype.equivFinOfCardEq hL).symm
  rw [← incidences_relabel I p l]
  apply incidences_le_z (hF := hF.comap p.toEmbedding l.toEmbedding)
  intro a b c d h₁ h₂ h₃ h₄
  exact (hI h₁ h₂ h₃ h₄).imp (fun e ↦ p.injective e) (fun e ↦ l.injective e)

/-- The C4 star bound on any system with `q²` points and `q²` lines. Applying the
completed-square estimate with the *signed* deficit avoids any degree-cap assumption. -/
theorem incidences_le_cube_add_sq [Fintype P] [Fintype L] {I : P → L → Prop} {q : ℕ}
    (hI : NoC4 I) (hP : Fintype.card P = q ^ 2) (hL : Fintype.card L = q ^ 2) :
    incidences I ≤ q ^ 3 + q ^ 2 := by
  by_cases hq : q = 0
  · subst q
    have : IsEmpty P := Fintype.card_eq_zero_iff.mp (by simpa using hP)
    simp [incidences]
  have hdev := (degree_deviations_le (E := (q : ℝ) ^ 3 - incidences I) hI hP hL
    (by rw [sub_sub_cancel])).1
  have hpos : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * (q : ℝ) by positivity)).mp
  linarith only [sqDeviation_nonneg I q, hdev, pow_nonneg hpos.le 3]

theorem z_square_upper (q : ℕ) : z (q ^ 2) ≤ q ^ 3 + q ^ 2 := by
  obtain ⟨I, hI, _, h⟩ := z_attained (q ^ 2)
  exact h ▸ incidences_le_cube_add_sq hI (Fintype.card_fin _) (Fintype.card_fin _)

/-- Strict bounds transfer to the maximum because the maximum is attained. -/
theorem z_lt_of_forall {n : ℕ} {B : ℝ}
    (h : ∀ I : Fin n → Fin n → Prop, NoC4 I → AntiFree I → (incidences I : ℝ) < B) :
    (z n : ℝ) < B := by
  obtain ⟨I, hI, hF, hcount⟩ := z_attained n
  simpa only [hcount] using h I hI hF

/-- Interface for an upper bound at the lacunary orders `3 * 2^(k+200)`. -/
theorem z_lacunary_upper (k : ℕ) (h : let q := 3 * 2 ^ (k + 200)
    ∀ I : Fin (q ^ 2) → Fin (q ^ 2) → Prop, NoC4 I → AntiFree I →
      (incidences I : ℝ) < (1 - 1 / (2 : ℝ) ^ 200) * (q : ℝ) ^ 3) :
    let q := 3 * 2 ^ (k + 200)
    (z (q ^ 2) : ℝ) < (1 - 1 / (2 : ℝ) ^ 200) * (q : ℝ) ^ 3 := z_lt_of_forall h

/-- Alternatively, it suffices to rule out density `1-2⁻⁵⁰` *after* capping both
degrees at `q`. The loss from `2⁻⁵⁰` to `2⁻²⁰⁰` pays for trimming. -/
theorem z_square_lt_of_capped {q : ℕ} (hq : 2 ^ 200 ≤ q)
    (hcap : ∀ J : Fin (q ^ 2) → Fin (q ^ 2) → Prop, NoC4 J → AntiFree J →
      (∀ p, degree J p ≤ q) → (∀ l, degree (transpose J) l ≤ q) →
      (incidences J : ℝ) < (1 - 1 / (2 : ℝ) ^ 50) * (q : ℝ) ^ 3) :
    (z (q ^ 2) : ℝ) < (1 - 1 / (2 : ℝ) ^ 200) * (q : ℝ) ^ 3 := by
  apply z_lt_of_forall
  intro I hI hF
  by_contra! hd
  obtain ⟨_, _, J, hJI, hJ, hp, hl, hret, _⟩ :=
    trim (E := (q : ℝ) ^ 3 - incidences I) hI (Fintype.card_fin _) (Fintype.card_fin _)
      (by rw [sub_sub_cancel])
  exact (hcap J hJ (hF.mono hJI) hp hl).not_ge <|
    RigidityNums.trimmed_density (by exact_mod_cast hq) hd (by simpa only [sub_sub_cancel] using hret)

section Affine

open Fano Matrix
open scoped Matrix

variable {K : Type*} [Field K]

/-- Two distinct affine points with two common lines force the lines to coincide. -/
theorem affine_noC4 (K : Type*) [Field K] : NoC4 (inc (K := K)) := by
  intro p r l m hpl hpm hrl hrm
  by_cases h : p = r
  · exact Or.inl h
  · exact Or.inr (line_unique h hpl hrl hpm hrm)

/-- In characteristic two the three diagonal points of a quadrangle are collinear.
Only prescribed edges and inequalities *within* a role type are used. -/
theorem affine_antiFree (K : Type*) [Field K] [CharP K 2] : AntiFree (inc (K := K)) := by
  rintro ⟨p, l, hE⟩
  have diag (a b c d x : Fin 7) (s t : Fin 8) (h : a ≠ b ∧ c ≠ d ∧ s ≠ t ∧
      AntiWitness.Edge a s ∧ AntiWitness.Edge b s ∧ AntiWitness.Edge c t ∧ AntiWitness.Edge d t ∧
      AntiWitness.Edge x s ∧ AntiWitness.Edge x t) :
      ∃ u : K, u ≠ 0 ∧ (point (p a) ⨯₃ point (p b)) ⨯₃ (point (p c) ⨯₃ point (p d)) =
        u • point (p x) := by
    obtain ⟨hab, hcd, hst, ha, hb, hc, hd, hxs, hxt⟩ := h
    exact diag_scale (p.injective.ne hab) (p.injective.ne hcd) (l.injective.ne hst)
      (hE a s ha) (hE b s hb) (hE c t hc) (hE d t hd) (hE x s hxs) (hE x t hxt)
  -- The three terms of the characteristic-two identity represent X, Y, and z.
  obtain ⟨u, _, hu⟩ := diag 0 1 2 3 4 0 1 (by decide)
  obtain ⟨v, _, hv⟩ := diag 0 2 1 3 5 2 3 (by decide)
  obtain ⟨w, hw, hwz⟩ := diag 0 3 1 2 6 4 5 (by decide)
  have h := fano_identity (point (p 0)) (point (p 1)) (point (p 2)) (point (p 3))
  rw [hu, hv, hwz] at h
  -- Pair with XY: its dot products with X and Y vanish, so the one with z must too.
  have hx := hE 4 6 (by decide)
  have hy := hE 5 6 (by decide)
  have hz := congrArg (fun z ↦ line (l 6) ⬝ᵥ z) h
  simp only [dotProduct_add, dotProduct_smul, (dot_line_point ..).2 hx, (dot_line_point ..).2 hy,
    mul_zero, dotProduct_zero, zero_add, smul_eq_mul, mul_eq_zero, hw, false_or] at hz
  apply l.injective.ne (show (6 : Fin 8) ≠ 7 by decide)
  exact line_unique (p.injective.ne (show 4 ≠ 6 by decide)) hx ((dot_line_point ..).1 hz)
    (hE 4 7 (by decide)) (hE 6 7 (by decide))

/-- Through a fixed point there is exactly one affine line of each slope. -/
theorem affine_degree [Fintype K] (p : K × K) : degree inc p = Fintype.card K := by
  classical
  let f : K ↪ K × K := ⟨fun s ↦ (s, p.1 * s - p.2),
    Function.LeftInverse.injective (g := Prod.fst) (fun _ ↦ rfl)⟩
  have hs : neighbors inc p = Finset.univ.map f := by
    ext l
    constructor
    · intro hl
      have he : p.2 + l.2 = p.1 * l.1 := (mem_neighbors (I := inc)).mp hl
      refine Finset.mem_map.mpr ⟨l.1, Finset.mem_univ _, Prod.ext rfl ?_⟩
      change p.1 * l.1 - p.2 = l.2
      linear_combination -he
    · intro hl
      obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hl
      apply mem_neighbors.mpr
      change p.2 + (p.1 * s - p.2) = p.1 * s
      ring
  simp [degree, hs]

theorem affine_incidences (K : Type*) [Field K] [Fintype K] :
    incidences (inc (K := K)) = Fintype.card K ^ 3 := by
  simp [incidences, affine_degree, pow_succ]

/-- A characteristic-two field of size `q` supplies the full `q³` incidences;
there is no diagonal deletion or division by two in this bipartite count. -/
theorem z_field_lower (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    Fintype.card K ^ 3 ≤ z (Fintype.card K ^ 2) := by
  rw [← affine_incidences K]
  exact incidences_le_z_of_card (by simp [pow_two]) (by simp [pow_two])
    (affine_noC4 K) (affine_antiFree K)

/-- The dyadic orders for the lower subsequence. -/
theorem z_dyadic_lower (k : ℕ) (hk : 0 < k) : (2 ^ k) ^ 3 ≤ z ((2 ^ k) ^ 2) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := Fintype.ofFinite (GaloisField 2 k)
  simpa [← Nat.card_eq_fintype_card, GaloisField.card 2 k hk.ne'] using z_field_lower (GaloisField 2 k)

end Affine

end Erdos713.FamilyProfile
