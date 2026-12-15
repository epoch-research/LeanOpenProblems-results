import Submission.HereditaryBounds

/-!
# 1D Sign Intervals and Diagonal-Chain Box-Slab Bound

This file develops the combinatorial and real-analytic machinery for polynomial sign cells on the
Cayley `(d - 1)`-flats `Flat a p` in `ℝ^m × ℝ^(m + 1)`:

1. **1D Interval Index (`intervalIdxD`)**:
   Given a finite set of cut points `B ⊆ ℝ` with `#B ≤ D`, `intervalIdxD D B hB t : Fin (D + 1)`
   counts how many points of `B` are strictly less than `t`.
   - It is monotone in `t` (`intervalIdxD_mono`), so `intervalIdxD D B hB t₁ < intervalIdxD D B hB t₂`
     implies `t₁ < t₂` (`lt_of_intervalIdxD_lt`).
   - If `t₁, t₂ ∉ B` have the same `intervalIdxD`, no element of `B` lies between `t₁` and `t₂`, so
     by the Intermediate Value Theorem any continuous function `f : ℝ → ℝ` whose zeros in `ℝ` lie
     in `B` has the exact same strict sign at `t₁` and `t₂` (`pos_iff_pos_of_intervalIdxD_eq`,
     `neg_iff_neg_of_intervalIdxD_eq`).
2. **Diagonal-Chain Box-Slab Bound (`card_monotone_box_slabs_le`, `card_flat_box_slabs_le`)**:
   If `W ⊆ (Fin (n + 1) → Fin (D + 1)) × Fin (D + 1)` satisfies the coordinatewise monotonicity
   condition `(∀ i, k i < k' i) → j ≤ j'`, decomposing `W` into `(2 * (D + 1)) ^ n` diagonal fibers
   by `diagOffset` shows `#W ≤ (2 * (D + 1)) ^ (n + 1)`.
   Applying this via `orientedIdxD` to `Flat a p` proves that for any cut sets `Bx i` (`#(Bx i) ≤ D`)
   and `By` (`#By ≤ D`), `Flat a p` visits at most `(2 * (D + 1)) ^ (n + 1)` of the
   `(D + 1) ^ (n + 2)` box-slabs!
-/

suppress_compilation

namespace Erdos1083

open scoped EuclideanGeometry Finset InnerProductSpace
open Finset

/-
## Section 1: 1D Cut-Set Interval Index and Sign Preservation
-/

open Classical in
/-- Given a finite cut set `B ⊆ ℝ` with `#B ≤ D`, `intervalIdxD D B hB t : Fin (D + 1)` is the
number of elements of `B` strictly less than `t`. -/
noncomputable def intervalIdxD (D : ℕ) (B : Finset ℝ) (hB : #B ≤ D) (t : ℝ) : Fin (D + 1) :=
  ⟨#{b ∈ B | b < t}, Nat.lt_succ_of_le ((Finset.card_filter_le B _).trans hB)⟩

open Classical in
theorem intervalIdxD_mono (D : ℕ) (B : Finset ℝ) (hB : #B ≤ D) :
    Monotone (intervalIdxD D B hB) := by
  intro t₁ t₂ hle
  change #{b ∈ B | b < t₁} ≤ #{b ∈ B | b < t₂}
  refine Finset.card_le_card fun b hb ↦ ?_
  simp only [Finset.mem_filter] at hb ⊢
  exact ⟨hb.1, lt_of_lt_of_le hb.2 hle⟩

theorem lt_of_intervalIdxD_lt {D : ℕ} {B : Finset ℝ} {hB : #B ≤ D} {t₁ t₂ : ℝ}
    (h : intervalIdxD D B hB t₁ < intervalIdxD D B hB t₂) : t₁ < t₂ :=
  lt_of_not_ge fun hle ↦ not_le_of_gt h (intervalIdxD_mono D B hB hle)

open Classical in
theorem filter_lt_eq_of_intervalIdxD_eq {D : ℕ} {B : Finset ℝ} {hB : #B ≤ D} {t₁ t₂ : ℝ}
    (h : intervalIdxD D B hB t₁ = intervalIdxD D B hB t₂) :
    {b ∈ B | b < t₁} = {b ∈ B | b < t₂} := by
  have hcard : #{b ∈ B | b < t₁} = #{b ∈ B | b < t₂} := congr_arg Fin.val h
  rcases le_total t₁ t₂ with hle | hle
  · refine Finset.eq_of_subset_of_card_le (fun b hb ↦ ?_) hcard.ge
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, lt_of_lt_of_le hb.2 hle⟩
  · refine (Finset.eq_of_subset_of_card_le (fun b hb ↦ ?_) hcard.le).symm
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, lt_of_lt_of_le hb.2 hle⟩

theorem not_mem_Icc_of_intervalIdxD_eq {D : ℕ} {B : Finset ℝ} {hB : #B ≤ D} {t₁ t₂ : ℝ}
    (h : intervalIdxD D B hB t₁ = intervalIdxD D B hB t₂)
    (ht₂ : t₂ ∉ B) {b : ℝ} (hb : b ∈ B) :
    b ∉ Set.Icc t₁ t₂ := by
  classical
  rintro ⟨h1, h2⟩
  have hlt : b < t₂ := lt_of_le_of_ne h2 (fun heq ↦ ht₂ (heq ▸ hb))
  have hmem₂ : b ∈ {x ∈ B | x < t₂} := Finset.mem_filter.mpr ⟨hb, hlt⟩
  rw [← filter_lt_eq_of_intervalIdxD_eq h] at hmem₂
  exact not_lt_of_ge h1 (Finset.mem_filter.mp hmem₂).2

/-- By the Intermediate Value Theorem, if `f : ℝ → ℝ` is continuous and all its zeros lie in `B`,
then any `t₁, t₂ ∉ B` with the same `intervalIdxD` cannot have opposite signs. -/
theorem not_pos_and_neg_of_intervalIdxD_eq {D : ℕ} {B : Finset ℝ} {hB : #B ≤ D}
    {f : ℝ → ℝ} (hf : Continuous f) (hroots : ∀ x, f x = 0 → x ∈ B)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∉ B) (ht₂ : t₂ ∉ B)
    (h : intervalIdxD D B hB t₁ = intervalIdxD D B hB t₂)
    (hpos : 0 < f t₁) (hneg : f t₂ < 0) : False := by
  rcases le_total t₁ t₂ with hle | hle
  · have h0 : (0 : ℝ) ∈ Set.Icc (f t₂) (f t₁) := ⟨hneg.le, hpos.le⟩
    have hsub := intermediate_value_Icc' hle hf.continuousOn h0
    rcases hsub with ⟨c, hcIcc, hfc⟩
    exact not_mem_Icc_of_intervalIdxD_eq h ht₂ (hroots c hfc) hcIcc
  · have h0 : (0 : ℝ) ∈ Set.Icc (f t₂) (f t₁) := ⟨hneg.le, hpos.le⟩
    have hsub := intermediate_value_Icc hle hf.continuousOn h0
    rcases hsub with ⟨c, hcIcc, hfc⟩
    exact not_mem_Icc_of_intervalIdxD_eq h.symm ht₁ (hroots c hfc) hcIcc

theorem pos_iff_pos_of_intervalIdxD_eq {D : ℕ} {B : Finset ℝ} {hB : #B ≤ D}
    {f : ℝ → ℝ} (hf : Continuous f) (hroots : ∀ x, f x = 0 → x ∈ B)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∉ B) (ht₂ : t₂ ∉ B)
    (h : intervalIdxD D B hB t₁ = intervalIdxD D B hB t₂) :
    0 < f t₁ ↔ 0 < f t₂ := by
  constructor
  · intro hpos
    rcases lt_trichotomy 0 (f t₂) with h2 | h2 | h2
    · exact h2
    · exfalso; exact ht₂ (hroots t₂ h2.symm)
    · exfalso; exact not_pos_and_neg_of_intervalIdxD_eq hf hroots ht₁ ht₂ h hpos h2
  · intro hpos
    rcases lt_trichotomy 0 (f t₁) with h1 | h1 | h1
    · exact h1
    · exfalso; exact ht₁ (hroots t₁ h1.symm)
    · exfalso; exact not_pos_and_neg_of_intervalIdxD_eq hf hroots ht₂ ht₁ h.symm hpos h1

theorem neg_iff_neg_of_intervalIdxD_eq {D : ℕ} {B : Finset ℝ} {hB : #B ≤ D}
    {f : ℝ → ℝ} (hf : Continuous f) (hroots : ∀ x, f x = 0 → x ∈ B)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∉ B) (ht₂ : t₂ ∉ B)
    (h : intervalIdxD D B hB t₁ = intervalIdxD D B hB t₂) :
    f t₁ < 0 ↔ f t₂ < 0 := by
  have hneg_cont : Continuous (fun x ↦ -f x) := hf.neg
  have hneg_roots : ∀ x, -f x = 0 → x ∈ B := fun x hx ↦ hroots x (neg_eq_zero.mp hx)
  simpa only [neg_pos] using
    pos_iff_pos_of_intervalIdxD_eq hneg_cont hneg_roots ht₁ ht₂ h

/-
## Section 2: Sign-Oriented Interval Index
-/

/-- Orientation-adjusted interval index: flips `Fin (D + 1)` via `Fin.rev` when `0 < u` so that
increasing `orientedIdxD` always increases `-u * t`. -/
noncomputable def orientedIdxD (D : ℕ) (B : Finset ℝ) (hB : #B ≤ D) (u : ℝ) (t : ℝ) :
    Fin (D + 1) :=
  if u ≤ 0 then intervalIdxD D B hB t else (intervalIdxD D B hB t).rev

/-- Reversing the orientation adjustment on `Fin (D + 1)` recovers `intervalIdxD`. -/
def unorientIdxD (D : ℕ) (u : ℝ) (k : Fin (D + 1)) : Fin (D + 1) :=
  if u ≤ 0 then k else k.rev

@[simp]
theorem unorientIdxD_orientedIdxD (D : ℕ) (B : Finset ℝ) (hB : #B ≤ D) (u : ℝ) (t : ℝ) :
    unorientIdxD D u (orientedIdxD D B hB u t) = intervalIdxD D B hB t := by
  dsimp [unorientIdxD, orientedIdxD]
  split_ifs
  · rfl
  · exact Fin.rev_rev _

theorem neg_mul_le_neg_mul_of_orientedIdxD_lt {D : ℕ} {B : Finset ℝ} {hB : #B ≤ D}
    {u t₁ t₂ : ℝ} (h : orientedIdxD D B hB u t₁ < orientedIdxD D B hB u t₂) :
    -u * t₁ ≤ -u * t₂ := by
  dsimp [orientedIdxD] at h
  split_ifs at h with hu
  · have hlt : t₁ < t₂ := lt_of_intervalIdxD_lt h
    nlinarith
  · have hrev : intervalIdxD D B hB t₂ < intervalIdxD D B hB t₁ := Fin.rev_lt_rev.mp h
    have hlt : t₂ < t₁ := lt_of_intervalIdxD_lt hrev
    nlinarith

/-
## Section 3: Diagonal-Chain Box-Slab Bound
-/

/-- If `U ⊆ Fin A × Fin B` satisfies `p.1 < q.1 → p.2 ≤ q.2`, then `p ↦ p.1 + p.2` is injective on
`U`, so `#U ≤ A + B`. -/
theorem card_le_add_of_lt_imp_le {A B : ℕ} (U : Finset (Fin A × Fin B))
    (hmono : ∀ p ∈ U, ∀ q ∈ U, p.1 < q.1 → p.2 ≤ q.2) :
    #U ≤ A + B := by
  let f : Fin A × Fin B → Fin (A + B) := fun p ↦ ⟨p.1.1 + p.2.1, by omega⟩
  have hinj : Set.InjOn f (U : Set (Fin A × Fin B)) := by
    intro p hp q hq hfpq
    simp only [Finset.mem_coe] at hp hq
    have hsum : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congr_arg Fin.val hfpq
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · have hle : p.2.1 ≤ q.2.1 := hmono p hp q hq hlt
      have hlt_val : p.1.1 < q.1.1 := hlt
      omega
    · have heq1 : p.1.1 = q.1.1 := congr_arg Fin.val heq
      have heq2 : p.2 = q.2 := Fin.ext (by omega)
      exact Prod.ext heq heq2
    · have hle : q.2.1 ≤ p.2.1 := hmono q hq p hp hgt
      have hgt_val : q.1.1 < p.1.1 := hgt
      omega
  calc #U = #(U.image f) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Finset.univ : Finset (Fin (A + B))) := Finset.card_le_univ _
    _ = A + B := by simp

/-- Diagonal offset vector of `k : Fin (n + 1) → Fin A` relative to `k 0`. -/
def diagOffset {n A : ℕ} (k : Fin (n + 1) → Fin A) : Fin n → Fin (2 * A) :=
  fun i ↦ ⟨(k i.succ).1 + A - (k 0).1, by omega⟩

open Classical in
/-- **Diagonal-Chain Box-Slab Bound**: If `W ⊆ (Fin (n + 1) → Fin (D + 1)) × Fin (D + 1)` satisfies
the coordinatewise monotonicity condition `(∀ i, w.1 i < w'.1 i) → w.2 ≤ w'.2`, then
`#W ≤ (2 * (D + 1)) ^ (n + 1)`. -/
theorem card_monotone_box_slabs_le {n D : ℕ}
    (W : Finset ((Fin (n + 1) → Fin (D + 1)) × Fin (D + 1)))
    (hmono : ∀ w ∈ W, ∀ w' ∈ W, (∀ i : Fin (n + 1), w.1 i < w'.1 i) → w.2 ≤ w'.2) :
    #W ≤ (2 * (D + 1)) ^ (n + 1) := by
  let A := D + 1
  let B := (Finset.univ : Finset (Fin n → Fin (2 * A)))
  have hsub : W ⊆ B.biUnion (fun d ↦ {w ∈ W | diagOffset w.1 = d}) := by
    intro w hw
    rw [Finset.mem_biUnion]
    exact ⟨diagOffset w.1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
  have hfiber : ∀ d ∈ B, #{w ∈ W | diagOffset w.1 = d} ≤ 2 * A := by
    intro d _
    let F := {w ∈ W | diagOffset w.1 = d}
    let proj : (Fin (n + 1) → Fin A) × Fin A → Fin A × Fin A := fun w ↦ (w.1 0, w.2)
    have hinj : Set.InjOn proj (F : Set ((Fin (n + 1) → Fin A) × Fin A)) := by
      intro w₁ hw₁ w₂ hw₂ hproj
      simp only [F, Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
      have h0 : w₁.1 0 = w₂.1 0 := (Prod.ext_iff.mp hproj).1
      have h2 : w₁.2 = w₂.2 := (Prod.ext_iff.mp hproj).2
      refine Prod.ext ?_ h2
      ext idx
      refine Fin.cases ?_ (fun i ↦ ?_) idx
      · exact congr_arg Fin.val h0
      · have hd1 : (diagOffset w₁.1 i).1 = (d i).1 := congr_arg (fun f ↦ (f i).1) hw₁.2
        have hd2 : (diagOffset w₂.1 i).1 = (d i).1 := congr_arg (fun f ↦ (f i).1) hw₂.2
        simp only [diagOffset] at hd1 hd2
        have h0_val : (w₁.1 0).1 = (w₂.1 0).1 := congr_arg Fin.val h0
        have hi_lt1 : (w₁.1 i.succ).1 < A := (w₁.1 i.succ).2
        have hi_lt2 : (w₂.1 i.succ).1 < A := (w₂.1 i.succ).2
        have h0_lt1 : (w₁.1 0).1 < A := (w₁.1 0).2
        omega
    have hU_mono : ∀ p ∈ F.image proj, ∀ q ∈ F.image proj, p.1 < q.1 → p.2 ≤ q.2 := by
      intro p hp q hq hlt
      rcases Finset.mem_image.mp hp with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨w₂, hw₂, rfl⟩
      simp only [F, Finset.mem_filter] at hw₁ hw₂
      refine hmono w₁ hw₁.1 w₂ hw₂.1 fun idx ↦ ?_
      refine Fin.cases hlt (fun i ↦ ?_) idx
      have hd1 : (diagOffset w₁.1 i).1 = (d i).1 := congr_arg (fun f ↦ (f i).1) hw₁.2
      have hd2 : (diagOffset w₂.1 i).1 = (d i).1 := congr_arg (fun f ↦ (f i).1) hw₂.2
      simp only [diagOffset] at hd1 hd2
      have hlt_val : (w₁.1 0).1 < (w₂.1 0).1 := hlt
      have hi_lt1 : (w₁.1 i.succ).1 < A := (w₁.1 i.succ).2
      have hi_lt2 : (w₂.1 i.succ).1 < A := (w₂.1 i.succ).2
      have h0_lt1 : (w₁.1 0).1 < A := (w₁.1 0).2
      have h0_lt2 : (w₂.1 0).1 < A := (w₂.1 0).2
      change (w₁.1 i.succ).1 < (w₂.1 i.succ).1
      omega
    calc #F = #(F.image proj) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ A + A := card_le_add_of_lt_imp_le (F.image proj) hU_mono
      _ = 2 * A := ( two_mul A ).symm
  calc #W ≤ #(B.biUnion (fun d ↦ {w ∈ W | diagOffset w.1 = d})) := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ B, #{w ∈ W | diagOffset w.1 = d} := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ B, (2 * A) := Finset.sum_le_sum hfiber
    _ = #B * (2 * A) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (2 * (D + 1)) ^ (n + 1) := by
        simp only [B, A, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
          pow_succ]

open Classical in
/-- **Flat Box-Slab Bound**: For any flat `Flat a p` in `ℝ^(n + 1) × ℝ^(n + 2)`, any family of
coordinate cut sets `Bx : Fin (n + 1) → Finset ℝ` with `∀ i, #(Bx i) ≤ D`, and any cut set
`By : Finset ℝ` with `#By ≤ D`, any finite set of points `Z` on `Flat a p` visits at most
`(2 * (D + 1)) ^ (n + 1)` box-slabs under the `(x_0, ..., x_n, y_{n+1})` interval index map. -/
theorem card_flat_box_slabs_le {n D : ℕ} (a p : ℝ^(n + 2))
    (Bx : Fin (n + 1) → Finset ℝ) (hBx : ∀ i, #(Bx i) ≤ D)
    (By : Finset ℝ) (hBy : #By ≤ D)
    (Z : Finset (ℝ^(n + 1) × ℝ^(n + 2))) (hZ : ∀ z ∈ Z, z ∈ Flat a p) :
    #(Z.image (fun z ↦ (fun i : Fin (n + 1) ↦ intervalIdxD D (Bx i) (hBx i) (z.1.ofLp i),
        intervalIdxD D By hBy (z.2.ofLp (Fin.last (n + 1)))))) ≤
      (2 * (D + 1)) ^ (n + 1) := by
  let cellMap : ℝ^(n + 1) × ℝ^(n + 2) → (Fin (n + 1) → Fin (D + 1)) × Fin (D + 1) :=
    fun z ↦ (fun i ↦ intervalIdxD D (Bx i) (hBx i) (z.1.ofLp i),
      intervalIdxD D By hBy (z.2.ofLp (Fin.last (n + 1))))
  let orientMap : ℝ^(n + 1) × ℝ^(n + 2) → (Fin (n + 1) → Fin (D + 1)) × Fin (D + 1) :=
    fun z ↦ (fun i ↦ orientedIdxD D (Bx i) (hBx i) ((p - a).ofLp i.castSucc) (z.1.ofLp i),
      intervalIdxD D By hBy (z.2.ofLp (Fin.last (n + 1))))
  let unorient : (Fin (n + 1) → Fin (D + 1)) × Fin (D + 1) →
      (Fin (n + 1) → Fin (D + 1)) × Fin (D + 1) :=
    fun w ↦ (fun i ↦ unorientIdxD D ((p - a).ofLp i.castSucc) (w.1 i), w.2)
  have hcomp : ∀ z, unorient (orientMap z) = cellMap z := by
    intro z
    refine Prod.ext (funext fun i ↦ ?_) rfl
    exact unorientIdxD_orientedIdxD D (Bx i) (hBx i) ((p - a).ofLp i.castSucc) (z.1.ofLp i)
  have himg_eq : Z.image cellMap = (Z.image orientMap).image unorient := by
    rw [Finset.image_image]
    refine Finset.image_congr fun z _ ↦ (hcomp z).symm
  have hmono : ∀ w ∈ Z.image orientMap, ∀ w' ∈ Z.image orientMap,
      (∀ i : Fin (n + 1), w.1 i < w'.1 i) → w.2 ≤ w'.2 := by
    intro w hw w' hw' hlt
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hw' with ⟨z', hz', rfl⟩
    have hz_flat : z ∈ Flat a p := hZ z hz
    have hz'_flat : z' ∈ Flat a p := hZ z' hz'
    have hy : z.2.ofLp (Fin.last (n + 1)) ≤ z'.2.ofLp (Fin.last (n + 1)) := by
      have hy1 := congr_fun (congr_arg WithLp.ofLp hz_flat) (Fin.last (n + 1))
      have hy2 := congr_fun (congr_arg WithLp.ofLp hz'_flat) (Fin.last (n + 1))
      rw [PiLp.sub_apply, skewAct_ofLp_last] at hy1 hy2
      rw [hy1, hy2]
      have hsum_le :
          ∑ i : Fin (n + 1), -(p - a).ofLp i.castSucc * z.1.ofLp i ≤
            ∑ i : Fin (n + 1), -(p - a).ofLp i.castSucc * z'.1.ofLp i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact neg_mul_le_neg_mul_of_orientedIdxD_lt (hlt i)
      have hsum_eq1 :
          ∑ i : Fin (n + 1), (p - a).ofLp i.castSucc * z.1.ofLp i =
            -∑ i : Fin (n + 1), -(p - a).ofLp i.castSucc * z.1.ofLp i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hsum_eq2 :
          ∑ i : Fin (n + 1), (p - a).ofLp i.castSucc * z'.1.ofLp i =
            -∑ i : Fin (n + 1), -(p - a).ofLp i.castSucc * z'.1.ofLp i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    exact intervalIdxD_mono D By hBy hy
  calc #(Z.image cellMap)
      = #((Z.image orientMap).image unorient) := by rw [himg_eq]
    _ ≤ #(Z.image orientMap) := Finset.card_image_le
    _ ≤ (2 * (D + 1)) ^ (n + 1) := card_monotone_box_slabs_le (Z.image orientMap) hmono

/-
## Section 4: Pure Linear-Algebra Power-Reduction Bound (`#Y ≤ (E + 1) ^ m`)
-/

/-- The monomial function `y ↦ ∏ i, (y i) ^ (α i)` restricted to a finite point set `Y ⊆ ℝ^m`. -/
def monomOn {m : ℕ} (Y : Finset (Fin m → ℝ)) (α : Fin m → ℕ) (y : Y) : ℝ :=
  ∏ i : Fin m, (y.1 i) ^ (α i)

/-- The cube monomial `y ↦ ∏ i, (y i) ^ (β i)` with `β i < E + 1` on `Y ⊆ ℝ^m`. -/
def cubeMonomOn {m : ℕ} (Y : Finset (Fin m → ℝ)) (E : ℕ) (β : Fin m → Fin (E + 1)) (y : Y) : ℝ :=
  monomOn Y (fun i ↦ (β i).1) y

/-- The subspace of `Y → ℝ` spanned by cube monomials of coordinate degree `≤ E`. -/
noncomputable def cubeSpan {m : ℕ} (Y : Finset (Fin m → ℝ)) (E : ℕ) : Submodule ℝ (Y → ℝ) :=
  Submodule.span ℝ (Set.range (cubeMonomOn Y E))

/-- The subspace of `Y → ℝ` spanned by monomials of total degree `≤ k`. -/
noncomputable def lowDegSpan {m : ℕ} (Y : Finset (Fin m → ℝ)) (k : ℕ) : Submodule ℝ (Y → ℝ) :=
  Submodule.span ℝ {f : Y → ℝ | ∃ α : Fin m → ℕ, (∑ i : Fin m, α i ≤ k) ∧ f = monomOn Y α}

lemma monomOn_zero {m : ℕ} (Y : Finset (Fin m → ℝ)) :
    monomOn Y 0 = 1 := by
  ext y
  simp [monomOn]

lemma monomOn_mul {m : ℕ} (Y : Finset (Fin m → ℝ)) (α β : Fin m → ℕ) :
    monomOn Y α * monomOn Y β = monomOn Y (α + β) := by
  ext y
  simp only [Pi.mul_apply, Pi.add_apply, monomOn, ← Finset.prod_mul_distrib, ← pow_add]

lemma monomOn_mem_lowDegSpan {m : ℕ} (Y : Finset (Fin m → ℝ)) {k : ℕ} {α : Fin m → ℕ}
    (h : ∑ i : Fin m, α i ≤ k) :
    monomOn Y α ∈ lowDegSpan Y k :=
  Submodule.subset_span ⟨α, h, rfl⟩

lemma mul_mem_lowDegSpan {m : ℕ} (Y : Finset (Fin m → ℝ)) {c E : ℕ} {γ : Fin m → ℕ}
    (hγ : ∑ i : Fin m, γ i ≤ c) {g : Y → ℝ} (hg : g ∈ lowDegSpan Y E) :
    monomOn Y γ * g ∈ lowDegSpan Y (c + E) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨β, hβ, rfl⟩
    rw [monomOn_mul]
    refine monomOn_mem_lowDegSpan Y ?_
    calc ∑ i : Fin m, (γ + β) i
        = ∑ i : Fin m, γ i + ∑ i : Fin m, β i := Finset.sum_add_distrib
      _ ≤ c + E := Nat.add_le_add hγ hβ
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ hf₁ hf₂
    rw [mul_add]
    exact Submodule.add_mem _ hf₁ hf₂
  · intro a f _ hf
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ a hf

open Classical in
/-- If every `(E + 1)`-st coordinate power `(y j) ^ (E + 1)` on `Y` lies in `lowDegSpan Y E`, then
every monomial of any degree lies in `cubeSpan Y E`. -/
theorem monomOn_mem_cubeSpan {m E : ℕ} (Y : Finset (Fin m → ℝ))
    (hpow : ∀ j : Fin m, (fun y : Y ↦ (y.1 j) ^ (E + 1)) ∈ lowDegSpan Y E) :
    ∀ k : ℕ, lowDegSpan Y k ≤ cubeSpan Y E := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [lowDegSpan, Submodule.span_le]
    rintro _ ⟨α, hα, rfl⟩
    by_cases hlt : ∀ i : Fin m, α i < E + 1
    · exact Submodule.subset_span ⟨fun i ↦ ⟨α i, hlt i⟩, rfl⟩
    · push Not at hlt
      rcases hlt with ⟨j, hj⟩
      let γ : Fin m → ℕ := Function.update α j (α j - (E + 1))
      have hα_eq : α = γ + Pi.single j (E + 1) := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp only [γ, Pi.add_apply, Function.update_self, Pi.single_eq_same]
          omega
        · simp [γ, hij]
      have hsingle : monomOn Y (Pi.single j (E + 1)) = fun y : Y ↦ (y.1 j) ^ (E + 1) := by
        ext y
        simp only [monomOn]
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      have hγ_sum : ∑ i : Fin m, γ i + (E + 1) = ∑ i : Fin m, α i := by
        have h1 : ∑ i : Fin m, α i = ∑ i : Fin m, γ i + ∑ i : Fin m, (Pi.single j (E + 1) : Fin m → ℕ) i := by
          conv_lhs => rw [hα_eq]
          exact Finset.sum_add_distrib
        have h2 : ∑ i : Fin m, (Pi.single j (E + 1) : Fin m → ℕ) i = E + 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij]
          · intro hj'; exact absurd (Finset.mem_univ j) hj'
        omega
      have h_in_low : monomOn Y α ∈ lowDegSpan Y ((∑ i : Fin m, γ i) + E) := by
        rw [hα_eq, ← monomOn_mul, hsingle]
        exact mul_mem_lowDegSpan Y le_rfl (hpow j)
      have hdeg_lt : (∑ i : Fin m, γ i) + E < k := by omega
      exact ih ((∑ i : Fin m, γ i) + E) hdeg_lt h_in_low

/-- **Pure Linear-Algebra Power-Reduction Bound**: If `Y ⊆ ℝ^m` is a finite set of points on which
each `(E + 1)`-st coordinate power `(y j) ^ (E + 1)` is a linear combination of monomials of total
degree `≤ E`, then `#Y ≤ (E + 1) ^ m`. -/
theorem card_le_pow_of_pow_mem_span_low_deg {m E : ℕ} (Y : Finset (Fin m → ℝ))
    (hpow : ∀ j : Fin m, (fun y : Y ↦ (y.1 j) ^ (E + 1)) ∈ lowDegSpan Y E) :
    #Y ≤ (E + 1) ^ m := by
  have hall : ∀ α : Fin m → ℕ, monomOn Y α ∈ cubeSpan Y E := fun α ↦
    monomOn_mem_cubeSpan Y hpow (∑ i, α i) (monomOn_mem_lowDegSpan Y le_rfl)
  have hspan_eq : Submodule.span ℝ (Set.range (monomOn Y)) = cubeSpan Y E := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨α, rfl⟩; exact hall α
    · rw [cubeSpan, Submodule.span_le]
      rintro _ ⟨β, rfl⟩
      exact Submodule.subset_span ⟨fun i ↦ (β i).1, rfl⟩
  have hmul : ∀ {f g : Y → ℝ}, f ∈ cubeSpan Y E → g ∈ cubeSpan Y E → f * g ∈ cubeSpan Y E := by
    intro f g hf hg
    rw [← hspan_eq] at hf hg ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨α, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨β, rfl⟩
        rw [monomOn_mul]
        exact Submodule.subset_span ⟨α + β, rfl⟩
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro g₁ g₂ _ _ hg₁ hg₂; rw [mul_add]; exact Submodule.add_mem _ hg₁ hg₂
      · intro a g₁ _ hg₁; rw [mul_smul_comm]; exact Submodule.smul_mem _ a hg₁
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro f₁ f₂ _ _ hf₁ hf₂; rw [add_mul]; exact Submodule.add_mem _ hf₁ hf₂
    · intro a f₁ _ hf₁; rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hf₁
  have hone : (1 : Y → ℝ) ∈ cubeSpan Y E := by
    rw [← monomOn_zero Y]
    exact hall 0
  have hcoord : ∀ j : Fin m, (fun y : Y ↦ y.1 j) ∈ cubeSpan Y E := by
    intro j
    classical
    have h1 : (fun y : Y ↦ y.1 j) = monomOn Y (Pi.single j 1) := by
      ext y
      simp only [monomOn]
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [h1]
    exact hall (Pi.single j 1)
  have htop : cubeSpan Y E = ⊤ := by
    classical
    rw [eq_top_iff]
    intro f _
    have hf_sum : f = ∑ y₀ : Y, f y₀ • Pi.single y₀ (1 : ℝ) := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_boole]
      rw [Finset.sum_eq_single y]
      · simp
      · intro y₀ _ hy₀; simp [hy₀.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    rw [hf_sum]
    refine Submodule.sum_mem _ fun y₀ _ ↦ Submodule.smul_mem _ (f y₀) ?_
    have hsep : ∀ z : Y, ∃ g ∈ cubeSpan Y E, z ≠ y₀ → g y₀ = 1 ∧ g z = 0 := by
      intro z
      by_cases hz : z = y₀
      · exact ⟨1, hone, fun h ↦ absurd hz h⟩
      · have hne : z.1 ≠ y₀.1 := Subtype.coe_ne_coe.mpr hz
        obtain ⟨j, hj⟩ : ∃ j : Fin m, z.1 j ≠ y₀.1 j := Function.ne_iff.mp hne
        have hdiff_ne : y₀.1 j - z.1 j ≠ 0 := sub_ne_zero.mpr hj.symm
        let g : Y → ℝ := (y₀.1 j - z.1 j)⁻¹ • ((fun y : Y ↦ y.1 j) - z.1 j • (1 : Y → ℝ))
        refine ⟨g, Submodule.smul_mem _ _ (Submodule.sub_mem _ (hcoord j) (Submodule.smul_mem _ _ hone)),
          fun _ ↦ ⟨?_, ?_⟩⟩
        · simp [g, inv_mul_cancel₀ hdiff_ne]
        · simp [g]
    choose g hg_mem hg_sep using hsep
    let χ : Y → ℝ := ∏ z ∈ (Finset.univ : Finset Y).erase y₀, g z
    have hχ_mem : χ ∈ cubeSpan Y E := by
      dsimp [χ]
      refine Finset.prod_induction _ (fun h ↦ h ∈ cubeSpan Y E) (fun _ _ ↦ hmul) hone ?_
      intro z _
      exact hg_mem z
    have hχ_eq : χ = Pi.single y₀ (1 : ℝ) := by
      ext y
      simp only [χ, Finset.prod_apply, Pi.single_apply]
      by_cases hy : y = y₀
      · subst hy
        rw [if_pos rfl]
        exact Finset.prod_eq_one fun z hz ↦ (hg_sep z (Finset.mem_erase.mp hz).1).1
      · rw [if_neg hy]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
          (hg_sep y hy).2
    rwa [← hχ_eq]
  have hfinrank_top : Module.finrank ℝ (cubeSpan Y E) = #Y := by
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_coe]
  have hfinrank_le : Module.finrank ℝ (cubeSpan Y E) ≤ (E + 1) ^ m := by
    classical
    rw [cubeSpan]
    refine (finrank_span_le_card (Set.range (cubeMonomOn Y E))).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  omega

/-
## Section 5: Coercive-Penalty Proof of the `(2D + 1) ^ m` Polynomial Sign-Cell Bound
-/

/-- The monomial function `x ↦ ∏ i, (x i) ^ (α i)` on the full space `ℝ^m`. -/
def spaceMonom {m : ℕ} (α : Fin m → ℕ) (x : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, (x i) ^ (α i)

/-- The subspace of `(Fin m → ℝ) → ℝ` spanned by monomials of total degree `≤ k`. -/
noncomputable def polySpan (m k : ℕ) : Submodule ℝ ((Fin m → ℝ) → ℝ) :=
  Submodule.span ℝ {f : (Fin m → ℝ) → ℝ | ∃ α : Fin m → ℕ, (∑ i : Fin m, α i ≤ k) ∧ f = spaceMonom α}

lemma spaceMonom_zero (m : ℕ) : spaceMonom (0 : Fin m → ℕ) = 1 := by
  ext x; simp [spaceMonom]

lemma spaceMonom_mul {m : ℕ} (α β : Fin m → ℕ) :
    spaceMonom α * spaceMonom β = spaceMonom (α + β) := by
  ext x
  simp only [Pi.mul_apply, Pi.add_apply, spaceMonom, ← Finset.prod_mul_distrib, ← pow_add]

lemma one_mem_polySpan (m k : ℕ) : (1 : (Fin m → ℝ) → ℝ) ∈ polySpan m k := by
  rw [← spaceMonom_zero m]
  exact Submodule.subset_span ⟨0, by simp, rfl⟩

lemma polySpan_mono {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : polySpan m k₁ ≤ polySpan m k₂ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨α, hα, rfl⟩
  exact ⟨α, hα.trans hk, rfl⟩

lemma polySpan_mul {m k₁ k₂ : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : f ∈ polySpan m k₁) (hg : g ∈ polySpan m k₂) :
    f * g ∈ polySpan m (k₁ + k₂) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α, hα, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨β, hβ, rfl⟩
      rw [spaceMonom_mul]
      refine Submodule.subset_span ⟨α + β, ?_, rfl⟩
      calc ∑ i : Fin m, (α + β) i
          = ∑ i : Fin m, α i + ∑ i : Fin m, β i := Finset.sum_add_distrib
        _ ≤ k₁ + k₂ := Nat.add_le_add hα hβ
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro g₁ g₂ _ _ hg₁ hg₂; rw [mul_add]; exact Submodule.add_mem _ hg₁ hg₂
    · intro a g₁ _ hg₁; rw [mul_smul_comm]; exact Submodule.smul_mem _ a hg₁
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ hf₁ hf₂; rw [add_mul]; exact Submodule.add_mem _ hf₁ hf₂
  · intro a f₁ _ hf₁; rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hf₁

lemma polySpan_prod {ι : Type*} {m : ℕ} (s : Finset ι) (d : ι → ℕ)
    (h : ι → (Fin m → ℝ) → ℝ) (hh : ∀ c ∈ s, h c ∈ polySpan m (d c)) :
    (∏ c ∈ s, h c) ∈ polySpan m (∑ c ∈ s, d c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_polySpan m 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact polySpan_mul (hh a (Finset.mem_insert_self a s))
      (ih fun c hc ↦ hh c (Finset.mem_insert_of_mem hc))

lemma polySpan_continuous {m k : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : f ∈ polySpan m k) :
    Continuous f := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α, _, rfl⟩
    exact continuous_finsetProd _ fun i _ ↦ (continuous_apply i).pow (α i)
  · exact continuous_zero
  · intro f₁ f₂ _ _ hf₁ hf₂; exact hf₁.add hf₂
  · intro a f₁ _ hf₁; exact continuous_const.smul hf₁

lemma polySpan_restrict_mem_lowDegSpan {m k : ℕ} (Y : Finset (Fin m → ℝ))
    {f : (Fin m → ℝ) → ℝ} (hf : f ∈ polySpan m k) :
    (fun y : Y ↦ f y.1) ∈ lowDegSpan Y k := by
  let restrictLinear : ((Fin m → ℝ) → ℝ) →ₗ[ℝ] (Y → ℝ) :=
    { toFun := fun g y ↦ g y.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change restrictLinear f ∈ lowDegSpan Y k
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α, hα, rfl⟩
    exact monomOn_mem_lowDegSpan Y hα
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ hf₁ hf₂; rw [map_add]; exact Submodule.add_mem _ hf₁ hf₂
  · intro a f₁ _ hf₁; rw [map_smul]; exact Submodule.smul_mem _ a hf₁

open Classical in
lemma spaceMonom_hasDerivAt {m k : ℕ} {α : Fin m → ℕ} (hα : ∑ i : Fin m, α i ≤ k) (j : Fin m) :
    ∃ df ∈ polySpan m k, ∀ x : Fin m → ℝ,
      HasDerivAt (fun t : ℝ ↦ spaceMonom α (Function.update x j t)) (df x) (x j) := by
  let β : Fin m → ℕ := Function.update α j (α j - 1)
  have hβ : ∑ i : Fin m, β i ≤ k := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hα
    by_cases hij : i = j
    · subst hij; simp [β]
    · simp [β, hij]
  refine ⟨(α j : ℝ) • spaceMonom β, Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, hβ, rfl⟩), ?_⟩
  intro x
  let C : ℝ := ∏ i ∈ Finset.univ.erase j, (x i) ^ (α i)
  have hfun : (fun t : ℝ ↦ spaceMonom α (Function.update x j t)) = fun t : ℝ ↦ t ^ (α j) * C := by
    ext t
    simp only [spaceMonom]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hval : ((α j : ℝ) • spaceMonom β) x = ((α j : ℝ) * (x j) ^ (α j - 1)) * C := by
    simp only [Pi.smul_apply, smul_eq_mul, spaceMonom, mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [β, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hfun, hval]
  exact (hasDerivAt_pow (α j) (x j)).mul_const C

lemma polySpan_hasDerivAt {m k : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : f ∈ polySpan m k) (j : Fin m) :
    ∃ df ∈ polySpan m k, ∀ x : Fin m → ℝ,
      HasDerivAt (fun t : ℝ ↦ f (Function.update x j t)) (df x) (x j) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α, hα, rfl⟩
    exact spaceMonom_hasDerivAt hα j
  · refine ⟨0, Submodule.zero_mem _, fun x ↦ ?_⟩
    simpa using hasDerivAt_const (x j) (0 : ℝ)
  · rintro f₁ f₂ _ _ ⟨df₁, hdf₁, h₁⟩ ⟨df₂, hdf₂, h₂⟩
    refine ⟨df₁ + df₂, Submodule.add_mem _ hdf₁ hdf₂, fun x ↦ ?_⟩
    exact (h₁ x).add (h₂ x)
  · rintro a f₁ _ ⟨df₁, hdf₁, h₁⟩
    refine ⟨a • df₁, Submodule.smul_mem _ a hdf₁, fun x ↦ ?_⟩
    exact (h₁ x).const_mul a

lemma polySpan_bound_on_cube {m k : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : f ∈ polySpan m k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Fin m → ℝ, (∀ i : Fin m, |x i| ≤ R) →
      |f x| ≤ C * R ^ k := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α, hα, rfl⟩
    refine ⟨1, zero_le_one, fun R hR x hx ↦ ?_⟩
    rw [one_mul, spaceMonom, Finset.abs_prod]
    calc ∏ i : Fin m, |x i ^ α i|
        = ∏ i : Fin m, |x i| ^ α i := by simp only [abs_pow]
      _ ≤ ∏ i : Fin m, R ^ α i := by
          refine Finset.prod_le_prod (fun i _ ↦ by positivity) (fun i _ ↦ ?_)
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) (α i)
      _ = R ^ (∑ i : Fin m, α i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ R ^ k := pow_le_pow_right₀ hR hα
  · refine ⟨0, le_rfl, fun R _ x _ ↦ by simp⟩
  · rintro f₁ f₂ _ _ ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun R hR x hx ↦ ?_⟩
    calc |f₁ x + f₂ x| ≤ |f₁ x| + |f₂ x| := abs_add_le _ _
      _ ≤ C₁ * R ^ k + C₂ * R ^ k := add_le_add (h₁ R hR x hx) (h₂ R hR x hx)
      _ = (C₁ + C₂) * R ^ k := (add_mul C₁ C₂ (R ^ k)).symm
  · rintro a f₁ _ ⟨C₁, hC₁, h₁⟩
    refine ⟨|a| * C₁, mul_nonneg (abs_nonneg a) hC₁, fun R hR x hx ↦ ?_⟩
    calc |a * f₁ x| = |a| * |f₁ x| := abs_mul a (f₁ x)
      _ ≤ |a| * (C₁ * R ^ k) := mul_le_mul_of_nonneg_left (h₁ R hR x hx) (abs_nonneg a)
      _ = (|a| * C₁) * R ^ k := (mul_assoc _ _ _).symm

/-- Coercive penalty function `∑ i, (x i) ^ (2D + 2) / (2D + 2)` on `ℝ^m`. -/
noncomputable def pen {m : ℕ} (D : ℕ) (x : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (x i) ^ (2 * D + 2) / (2 * (D : ℝ) + 2)

lemma pow_two_mul_add_two_nonneg (D : ℕ) (t : ℝ) : 0 ≤ t ^ (2 * D + 2) := by
  have h : 2 * D + 2 = 2 * (D + 1) := by ring
  rw [h, pow_mul]
  positivity

lemma abs_pow_two_mul_add_two (D : ℕ) (t : ℝ) : |t| ^ (2 * D + 2) = t ^ (2 * D + 2) := by
  have h : 2 * D + 2 = 2 * (D + 1) := by ring
  rw [h, pow_mul, pow_mul, sq_abs]

lemma pen_nonneg {m : ℕ} (D : ℕ) (x : Fin m → ℝ) : 0 ≤ pen D x := by
  refine Finset.sum_nonneg fun i _ ↦ div_nonneg (pow_two_mul_add_two_nonneg D (x i)) (by positivity)

lemma pen_continuous {m : ℕ} (D : ℕ) : Continuous (pen (m := m) D) := by
  unfold pen
  exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).pow _).div_const _

open Classical in
lemma pen_hasDerivAt {m : ℕ} (D : ℕ) (y : Fin m → ℝ) (j : Fin m) :
    HasDerivAt (fun t : ℝ ↦ pen D (Function.update y j t)) ((y j) ^ (2 * D + 1)) (y j) := by
  let C : ℝ := ∑ i ∈ Finset.univ.erase j, (y i) ^ (2 * D + 2) / (2 * (D : ℝ) + 2)
  have hfun : (fun t : ℝ ↦ pen D (Function.update y j t)) =
      fun t : ℝ ↦ t ^ (2 * D + 2) / (2 * (D : ℝ) + 2) + C := by
    ext t
    simp only [pen]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hfun]
  have hpos : (2 * (D : ℝ) + 2) ≠ 0 := by positivity
  have hcast : ((2 * D + 2 : ℕ) : ℝ) = 2 * (D : ℝ) + 2 := by push_cast; ring
  have hsub : 2 * D + 2 - 1 = 2 * D + 1 := by omega
  have hderiv_eq : ((2 * D + 2 : ℕ) : ℝ) * (y j) ^ (2 * D + 2 - 1) / (2 * (D : ℝ) + 2) =
      (y j) ^ (2 * D + 1) := by
    rw [hsub, hcast, mul_div_cancel_left₀ _ hpos]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ (2 * D + 2) / (2 * (D : ℝ) + 2)) ((y j) ^ (2 * D + 1)) (y j) := by
    rw [← hderiv_eq]
    exact (hasDerivAt_pow (2 * D + 2) (y j)).div_const (2 * (D : ℝ) + 2)
  exact hd.add_const C

lemma pen_ge_on_cube_bdry {m : ℕ} (D : ℕ) {R : ℝ} (hR : 0 ≤ R) {x : Fin m → ℝ}
    (j₀ : Fin m) (hj₀ : R ≤ |x j₀|) :
    R ^ (2 * D + 2) / (2 * (D : ℝ) + 2) ≤ pen D x := by
  calc R ^ (2 * D + 2) / (2 * (D : ℝ) + 2)
      ≤ |x j₀| ^ (2 * D + 2) / (2 * (D : ℝ) + 2) := by
        gcongr
    _ = (x j₀) ^ (2 * D + 2) / (2 * (D : ℝ) + 2) := by rw [abs_pow_two_mul_add_two]
    _ ≤ pen D x := by
        unfold pen
        exact Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_two_mul_add_two_nonneg D (x i)) (by positivity))
          (Finset.mem_univ j₀)

open Classical in
/-- **Polynomial Sign-Cell Bound (`#X ≤ (2D + 1) ^ m`)**:
If `h c` (`c ∈ s`) are polynomials on `ℝ^m` of total degrees `d c` with `∑ c ∈ s, d c ≤ D`, and
`X ⊆ ℝ^m` is a finite set of points outside `⋃ c ∈ s, Z(h c)` with pairwise distinct sign patterns
on `s`, then `#X ≤ (2 * D + 1) ^ m`. -/
theorem card_sign_cells_le_pow {ι : Type*} {m D : ℕ} (s : Finset ι) (d : ι → ℕ)
    (h : ι → (Fin m → ℝ) → ℝ) (hh : ∀ c ∈ s, h c ∈ polySpan m (d c))
    (hD : ∑ c ∈ s, d c ≤ D) (X : Finset (Fin m → ℝ))
    (hnz : ∀ x ∈ X, ∀ c ∈ s, h c x ≠ 0)
    (hsep : ∀ x₁ ∈ X, ∀ x₂ ∈ X, (∀ c ∈ s, (0 < h c x₁ ↔ 0 < h c x₂)) → x₁ = x₂) :
    #X ≤ (2 * D + 1) ^ m := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  let P : (Fin m → ℝ) → ℝ := ∏ c ∈ s, h c
  have hP_mem : P ∈ polySpan m D := polySpan_mono hD (polySpan_prod s d h hh)
  let P2 : (Fin m → ℝ) → ℝ := P * P
  have hP2_mem : P2 ∈ polySpan m (2 * D) := by
    have h2D : D + D = 2 * D := (two_mul D).symm
    rw [← h2D]
    exact polySpan_mul hP_mem hP_mem
  have hP2_cont : Continuous P2 := polySpan_continuous hP2_mem
  choose dP2 hdP2_mem hdP2_deriv using polySpan_hasDerivAt hP2_mem
  obtain ⟨C, hC_nonneg, hC_bound⟩ := polySpan_bound_on_cube hP2_mem
  have hP2_pos : ∀ x₀ ∈ X, 0 < P2 x₀ := by
    intro x₀ hx₀
    have hP_nz : P x₀ ≠ 0 := by
      simp only [P, Finset.prod_apply]
      exact Finset.prod_ne_zero_iff.mpr fun c hc ↦ hnz x₀ hx₀ c hc
    exact mul_self_pos.mpr hP_nz
  let εf : (Fin m → ℝ) → ℝ := fun x₀ ↦ P2 x₀ / (2 * (pen D x₀ + 1))
  have hεf_pos : ∀ x₀ ∈ X, 0 < εf x₀ := by
    intro x₀ hx₀
    have h1 : 0 < P2 x₀ := hP2_pos x₀ hx₀
    have h2 : 0 ≤ pen D x₀ := pen_nonneg D x₀
    positivity
  let ε : ℝ := X.inf' hX εf
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hX).mpr hεf_pos
  let Φ : (Fin m → ℝ) → ℝ := fun x ↦ P2 x - ε * pen D x
  have hΦ_cont : Continuous Φ := hP2_cont.sub (continuous_const.mul (pen_continuous D))
  have hΦ_pos : ∀ x₀ ∈ X, 0 < Φ x₀ := by
    intro x₀ hx₀
    have hle : ε ≤ εf x₀ := Finset.inf'_le εf hx₀
    have hpen : 0 ≤ pen D x₀ := pen_nonneg D x₀
    have h1 : ε * pen D x₀ < ε * (pen D x₀ + 1) := by nlinarith
    have h2 : ε * (pen D x₀ + 1) ≤ P2 x₀ / 2 := by
      have hdenom : 0 < 2 * (pen D x₀ + 1) := by positivity
      have := (le_div_iff₀ hdenom).mp hle
      linarith
    have h3 : 0 < P2 x₀ := hP2_pos x₀ hx₀
    dsimp [Φ]
    linarith
  let U : (Fin m → ℝ) → Set (Fin m → ℝ) :=
    fun x₀ ↦ {x : Fin m → ℝ | ∀ c ∈ s, 0 < h c x₀ * h c x}
  have hU_self : ∀ x₀ ∈ X, x₀ ∈ U x₀ := by
    intro x₀ hx₀ c hc
    exact mul_self_pos.mpr (hnz x₀ hx₀ c hc)
  have hU_open : ∀ x₀ : Fin m → ℝ, IsOpen (U x₀) := by
    intro x₀
    have h_eq : U x₀ = ⋂ c ∈ s, {x : Fin m → ℝ | 0 < h c x₀ * h c x} := by
      ext x; simp [U]
    rw [h_eq]
    refine isOpen_biInter_finset fun c hc ↦ ?_
    exact isOpen_lt continuous_const (continuous_const.mul (polySpan_continuous (hh c hc)))
  have hU_closure_le : ∀ x₀ : Fin m → ℝ, ∀ x ∈ closure (U x₀), ∀ c ∈ s, 0 ≤ h c x₀ * h c x := by
    intro x₀ x hx c hc
    have hclosed : IsClosed {z : Fin m → ℝ | 0 ≤ h c x₀ * h c z} :=
      isClosed_le continuous_const (continuous_const.mul (polySpan_continuous (hh c hc)))
    exact (closure_minimal (s := U x₀) (fun z hz ↦ le_of_lt (hz c hc)) hclosed) hx
  have hΦ_le_zero_of_bdry_U : ∀ x₀ ∈ X, ∀ x ∈ closure (U x₀), x ∉ U x₀ → Φ x ≤ 0 := by
    intro x₀ hx₀ x hx_cl hx_not_U
    change ¬ ∀ c ∈ s, 0 < h c x₀ * h c x at hx_not_U
    push Not at hx_not_U
    rcases hx_not_U with ⟨c, hc, hle⟩
    have hge : 0 ≤ h c x₀ * h c x := hU_closure_le x₀ x hx_cl c hc
    have heq : h c x₀ * h c x = 0 := le_antisymm hle hge
    have hcx_zero : h c x = 0 := (mul_eq_zero.mp heq).resolve_left (hnz x₀ hx₀ c hc)
    have hPx_zero : P x = 0 := by
      simp only [P, Finset.prod_apply]
      exact Finset.prod_eq_zero hc hcx_zero
    have hP2x_zero : P2 x = 0 := by simp [P2, hPx_zero]
    have hpen_nonneg : 0 ≤ pen D x := pen_nonneg D x
    dsimp [Φ]
    rw [hP2x_zero]
    nlinarith
  have hU_disj : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y, y ∈ U x₁ → y ∈ U x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ y hy₁ hy₂
    refine hsep x₁ hx₁ x₂ hx₂ fun c hc ↦ ?_
    have h1 : 0 < h c x₁ * h c y := hy₁ c hc
    have h2 : 0 < h c x₂ * h c y := hy₂ c hc
    rw [mul_pos_iff] at h1 h2
    constructor
    · intro hp1
      rcases h1 with ⟨_, hpy⟩ | ⟨_, hny⟩
      · rcases h2 with ⟨hp2, _⟩ | ⟨_, hny2⟩
        · exact hp2
        · linarith
      · linarith
    · intro hp2
      rcases h2 with ⟨_, hpy⟩ | ⟨_, hny⟩
      · rcases h1 with ⟨hp1, _⟩ | ⟨_, hny1⟩
        · exact hp1
        · linarith
      · linarith
  have hcrit : ∀ x₀ : X, ∃ y ∈ U x₀.1, ∀ j : Fin m, (y j) ^ (2 * D + 1) = ε⁻¹ * dP2 j y := by
    rintro ⟨x₀, hx₀⟩
    let R : ℝ := (∑ i : Fin m, |x₀ i|) + (2 * (D : ℝ) + 2) * (C + 1) / ε + 1
    have hR_ge_one : 1 ≤ R := by
      have h1 : 0 ≤ ∑ i : Fin m, |x₀ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      have h2 : 0 ≤ (2 * (D : ℝ) + 2) * (C + 1) / ε := by positivity
      linarith
    let cubeR : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-R) R
    let openCubeR : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (-R) R
    have hcube_compact : IsCompact cubeR := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hopenCube_open : IsOpen openCubeR :=
      isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hx₀_openCube : x₀ ∈ openCubeR := by
      intro i _
      have hi : |x₀ i| ≤ ∑ j : Fin m, |x₀ j| :=
        Finset.single_le_sum (f := fun j ↦ |x₀ j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      have h2 : 0 ≤ (2 * (D : ℝ) + 2) * (C + 1) / ε := by positivity
      have hlt : |x₀ i| < R := by linarith
      exact abs_lt.mp hlt
    have hopen_sub_cube : openCubeR ⊆ cubeR :=
      fun z hz i hi ↦ Set.Ioo_subset_Icc_self (hz i hi)
    let K : Set (Fin m → ℝ) := closure (U x₀) ∩ cubeR
    have hK_compact : IsCompact K := hcube_compact.inter_left isClosed_closure
    have hx₀_K : x₀ ∈ K := ⟨subset_closure (hU_self x₀ hx₀), hopen_sub_cube hx₀_openCube⟩
    obtain ⟨y, hyK, hy_max⟩ := hK_compact.exists_isMaxOn ⟨x₀, hx₀_K⟩ hΦ_cont.continuousOn
    have hΦy_pos : 0 < Φ y := lt_of_lt_of_le (hΦ_pos x₀ hx₀) (hy_max hx₀_K)
    have hy_U : y ∈ U x₀ := by
      by_contra hy_not_U
      have := hΦ_le_zero_of_bdry_U x₀ hx₀ y hyK.1 hy_not_U
      linarith
    have hy_openCube : y ∈ openCubeR := by
      by_contra hy_not_open
      simp only [openCubeR, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_true_left,
        ← abs_lt] at hy_not_open
      push Not at hy_not_open
      rcases hy_not_open with ⟨j₀, hj₀⟩
      have hy_cube : ∀ i : Fin m, |y i| ≤ R := fun i ↦ abs_le.mpr (hyK.2 i (Set.mem_univ i))
      have hP2_le : P2 y ≤ C * R ^ (2 * D) :=
        (le_abs_self _).trans (hC_bound R hR_ge_one y hy_cube)
      have hpen_ge : R ^ (2 * D + 2) / (2 * (D : ℝ) + 2) ≤ pen D y :=
        pen_ge_on_cube_bdry D (by linarith) j₀ hj₀
      have hR_ge_bound : (2 * (D : ℝ) + 2) * (C + 1) / ε ≤ R := by
        have h1 : 0 ≤ ∑ i : Fin m, |x₀ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
        linarith
      have hR_ge_one_sq : R ≤ R ^ 2 := by nlinarith
      have h1 : (C + 1) ≤ ε * R / (2 * (D : ℝ) + 2) := by
        have hposD : 0 < 2 * (D : ℝ) + 2 := by positivity
        have hmul := (div_le_iff₀ hε_pos).mp hR_ge_bound
        exact (le_div_iff₀ hposD).mpr (by linarith)
      have h2 : (C + 1) * R ^ (2 * D) ≤ ε * (R ^ (2 * D + 2) / (2 * (D : ℝ) + 2)) := by
        have hpow_eq : R ^ (2 * D + 2) = R ^ 2 * R ^ (2 * D) := by ring
        have hR2D_nonneg : 0 ≤ R ^ (2 * D) := by positivity
        have h1' : C + 1 ≤ ε * R ^ 2 / (2 * (D : ℝ) + 2) := by
          refine h1.trans ?_
          gcongr
        calc (C + 1) * R ^ (2 * D)
            ≤ (ε * R ^ 2 / (2 * (D : ℝ) + 2)) * R ^ (2 * D) :=
              mul_le_mul_of_nonneg_right h1' hR2D_nonneg
          _ = ε * (R ^ (2 * D + 2) / (2 * (D : ℝ) + 2)) := by rw [hpow_eq]; ring
      have h3 : ε * (R ^ (2 * D + 2) / (2 * (D : ℝ) + 2)) ≤ ε * pen D y :=
        mul_le_mul_of_nonneg_left hpen_ge hε_pos.le
      have hR2D_pos : 0 < R ^ (2 * D) := by positivity
      dsimp [Φ] at hΦy_pos
      linarith
    have hnhds : K ∈ nhds y := by
      refine Filter.mem_of_superset ((hU_open x₀).inter hopenCube_open |>.mem_nhds ⟨hy_U, hy_openCube⟩) ?_
      exact Set.inter_subset_inter subset_closure hopen_sub_cube
    have hloc : IsLocalMax Φ y := hy_max.isLocalMax hnhds
    refine ⟨y, hy_U, fun j ↦ ?_⟩
    let gj : ℝ → (Fin m → ℝ) := fun t ↦ Function.update y j t
    have hgj_cont : Continuous gj := by
      refine continuous_pi fun i ↦ ?_
      by_cases hij : i = j
      · subst hij; simpa [gj] using continuous_id'
      · simpa [gj, hij] using continuous_const
    have hgj_self : gj (y j) = y := Function.update_eq_self j y
    have hloc_1d : IsLocalMax (Φ ∘ gj) (y j) := by
      have hloc' : IsLocalMax Φ (gj (y j)) := by rwa [hgj_self]
      exact hloc'.comp_continuous hgj_cont.continuousAt
    have hderiv_zero : deriv (Φ ∘ gj) (y j) = 0 := hloc_1d.deriv_eq_zero
    have hhasDeriv : HasDerivAt (Φ ∘ gj) (dP2 j y - ε * (y j) ^ (2 * D + 1)) (y j) :=
      (hdP2_deriv j y).sub ((pen_hasDerivAt D y j).const_mul ε)
    have h_eq_zero : dP2 j y - ε * (y j) ^ (2 * D + 1) = 0 := by
      rw [← hhasDeriv.deriv, hderiv_zero]
    have h_eq : ε * (y j) ^ (2 * D + 1) = dP2 j y := by linarith
    exact (eq_inv_mul_iff_mul_eq₀ hε_pos.ne').mpr h_eq
  choose yf hyf_U hyf_pow using hcrit
  let Y : Finset (Fin m → ℝ) := Finset.univ.image yf
  have hyf_inj : Function.Injective yf := by
    intro a b hab
    refine Subtype.ext (hU_disj a.1 a.2 b.1 b.2 (yf a) (hyf_U a) ?_)
    rw [hab]
    exact hyf_U b
  have hcard_eq : #Y = #X := by
    rw [Finset.card_image_of_injective _ hyf_inj, Finset.card_univ, Fintype.card_coe]
  have hY_pow : ∀ j : Fin m, (fun y : Y ↦ (y.1 j) ^ (2 * D + 1)) ∈ lowDegSpan Y (2 * D) := by
    intro j
    have hfun_eq : (fun y : Y ↦ (y.1 j) ^ (2 * D + 1)) =
        ε⁻¹ • (fun y : Y ↦ dP2 j y.1) := by
      ext ⟨y, hy⟩
      rcases Finset.mem_image.mp hy with ⟨x₀, _, rfl⟩
      simp [hyf_pow x₀ j]
    rw [hfun_eq]
    exact Submodule.smul_mem _ ε⁻¹ (polySpan_restrict_mem_lowDegSpan Y (hdP2_mem j))
  rw [← hcard_eq]
  exact card_le_pow_of_pow_mem_span_low_deg Y hY_pow

end Erdos1083
