import Submission.VW.Defs

/-!
# Pricing polynomial words by their fibres

For a word of length `k` with `s` different outputs, use price `m = D*s/k + 1`
(natural-number division). Some `m` outputs carry at least their share `m/s`
of all visits, hence carry more than `D` visits. The code records `D+1` of
those time slots, their labels in `Fin m`, and a table of `m` output pairs.
Distinct slots are distinct field points, so the code determines both polynomials.

Nonconstancy is needed for the price estimate: no single fibre has more than
`D` visits, so `k ≤ D*s` absorbs the rounding in the price.
-/

namespace VW.PolyPrice

open Finset Polynomial

abbrev Word (p k : ℕ) := Fin k → ZMod p × ZMod p

/-- Evaluate a pair of polynomials at the original packet indices `0, …, k-1`. -/
noncomputable def evalWord {p : ℕ} (k : ℕ) (P Q : (ZMod p)[X]) : Word p k :=
  fun t ↦ (P.eval (t.val : ZMod p), Q.eval (t.val : ZMod p))

/-- The straight polynomial words, with nonconstant first coordinate. -/
def IsPolyWord {p k : ℕ} (D : ℕ) (w : Word p k) : Prop :=
  ∃ P Q : (ZMod p)[X], 0 < P.natDegree ∧ P.natDegree ≤ D ∧ Q.natDegree ≤ D ∧
    w = evalWord k P Q

/-- Price computed from the number of distinct (joint) outputs. -/
def price {α : Type*} [DecidableEq α] {k : ℕ} (D : ℕ) (w : Fin k → α) : ℕ :=
  D * (univ.image w).card / k + 1

/-- Discarding a lightest element at each step gives a subset of any prescribed
size whose mean weight is at least the original mean. No division is needed. -/
private theorem exists_dense_subset {α : Type*} (s : Finset α) (f : α → ℕ) {n : ℕ}
    (hn : n ≤ s.card) : ∃ u ⊆ s, u.card = n ∧
      n * (∑ x ∈ s, f x) ≤ s.card * (∑ x ∈ u, f x) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact ⟨s, Subset.rfl, rfl, le_rfl⟩
    obtain ⟨a, ha, hmin⟩ := s.exists_min_image f (card_pos.mp (Nat.zero_lt_of_lt hlt))
    have hsize := card_erase_add_one ha
    obtain ⟨u, hu, hun, hsum⟩ := ih (s.erase a) (erase_ssubset ha) (by omega)
    have hus : u ⊆ s := hu.trans (erase_subset _ _)
    have hadd : n * f a ≤ ∑ x ∈ u, f x := calc
      _ = ∑ _x ∈ u, f a := by simp [hun]
      _ ≤ _ := sum_le_sum fun x hx ↦ hmin x (hus hx)
    refine ⟨u, hus, hun, ?_⟩
    rw [← s.sum_erase_add f ha, Nat.mul_add, ← hsize, Nat.add_one_mul]
    exact Nat.add_le_add hsum hadd

private theorem sum_occ_image {α : Type*} [DecidableEq α] {k : ℕ} (w : Fin k → α) :
    (∑ y ∈ univ.image w, occ w y) = k := by
  classical
  calc
    _ = (univ : Finset (Fin k)).card := by
      unfold occ
      convert! (card_eq_sum_card_image w univ).symm
    _ = k := by simp

theorem price_mem_Icc {α : Type*} [DecidableEq α] {k : ℕ} (D : ℕ) (w : Fin k → α) :
    price D w ∈ Icc 1 (D + 1) := by
  have hs : (univ.image w).card ≤ k := by simpa using (card_image_le (s := univ) (f := w))
  apply mem_Icc.mpr
  unfold price
  refine ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.div_le_of_le_mul ?_)⟩
  simpa only [Nat.mul_comm k D] using Nat.mul_le_mul_left D hs

/-- The heavy subset has more than `D` visits, from which we can select `D+1`
distinct indices. This part is independent of the nature of the outputs. -/
private theorem exists_samples {α : Type*} [DecidableEq α] {k D : ℕ} (hDk : D < k)
    (w : Fin k → α) : ∃ (T : Finset (Fin k)) (B : Finset α),
      T.card = D + 1 ∧ B.card = price D w ∧ ∀ t ∈ T, w t ∈ B := by
  classical
  let S := univ.image w
  have hk : 0 < k := Nat.zero_lt_of_lt hDk
  have hs : 0 < S.card := card_pos.mpr ⟨w ⟨0, hk⟩, mem_image_of_mem w (mem_univ _)⟩
  have hm : price D w ≤ S.card := by
    change D * S.card / k < S.card
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    simpa only [Nat.mul_comm S.card k] using Nat.mul_lt_mul_of_pos_right hDk hs
  obtain ⟨B, _, hB, hmass⟩ := exists_dense_subset S (occ w) hm
  rw [show (∑ y ∈ S, occ w y) = k from sum_occ_image w] at hmass
  have hcross : D * S.card < price D w * k := by
    simpa only [price, Nat.mul_comm k (_ / k + 1), S] using Nat.lt_mul_div_succ (D * S.card) hk
  have hvisits : D < ∑ y ∈ B, occ w y := by
    by_contra! hle
    apply (hcross.trans_le hmass).not_ge
    calc
      _ ≤ S.card * D := Nat.mul_le_mul_left _ hle
      _ = _ := Nat.mul_comm _ _
  have hcount : (∑ y ∈ B, occ w y) = (univ.filter fun t ↦ w t ∈ B).card := by
    unfold occ
    convert! sum_card_fiberwise_eq_card_filter univ B w
  rw [hcount] at hvisits
  obtain ⟨T, hT, hsize⟩ := exists_subset_card_eq hvisits
  exact ⟨T, B, hsize, hB, fun t ht ↦ (mem_filter.mp (hT ht)).2⟩

private theorem time_injective {p k : ℕ} (hkp : k < p) :
    Function.Injective (fun t : Fin k ↦ (t.val : ZMod p)) := by
  intro i j hij
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt (i.isLt.trans hkp), ZMod.val_natCast_of_lt (j.isLt.trans hkp)]
    using congrArg ZMod.val hij

/-- Root-count uniqueness on any family of more than `D` distinct time slots. -/
private theorem poly_ext {p k D : ℕ} [Fact p.Prime] (hkp : k < p) {ι : Type*} [Fintype ι]
    {t : ι → Fin k} (ht : Function.Injective t) (hι : D < Fintype.card ι)
    {P Q : (ZMod p)[X]} (hP : P.natDegree ≤ D) (hQ : Q.natDegree ≤ D)
    (heval : ∀ i, P.eval ((t i).val : ZMod p) = Q.eval ((t i).val : ZMod p)) : P = Q :=
  eq_of_natDegree_lt_card_of_eval_eq P Q ((time_injective hkp).comp ht) heval
    ((max_le hP hQ).trans_lt hι)

/-- `D+1` distinct samples determine a polynomial word, coordinate by coordinate. -/
private theorem eq_of_samples {p k D : ℕ} [Fact p.Prime] (hkp : k < p)
    {t : Fin (D + 1) → Fin k} (ht : Function.Injective t) {u v : Word p k}
    (hu : IsPolyWord D u) (hv : IsPolyWord D v) (h : ∀ i, u (t i) = v (t i)) : u = v := by
  obtain ⟨P, Q, _, hP, hQ, rfl⟩ := hu
  obtain ⟨P', Q', _, hP', hQ', rfl⟩ := hv
  have hι : D < Fintype.card (Fin (D + 1)) := by simp
  have h₁ := poly_ext hkp ht hι hP hP' (fun i ↦ congrArg Prod.fst (h i))
  have h₂ := poly_ext hkp ht hι hQ hQ' (fun i ↦ congrArg Prod.snd (h i))
  rw [h₁, h₂]

/-- A fibre of the joint word is contained in a level set of its first polynomial. -/
theorem occ_le_degree_bound {p k D : ℕ} [Fact p.Prime] (hkp : k < p) {w : Word p k}
    (hw : IsPolyWord D w) (y : ZMod p × ZMod p) : occ w y ≤ D := by
  classical
  obtain ⟨P, Q, hpos, hP, _, rfl⟩ := hw
  let S := univ.filter fun t ↦ evalWord k P Q t = y
  suffices S.card ≤ D by
    unfold occ
    convert! this
  by_contra! h
  have hconst : P = C y.1 := by
    apply poly_ext hkp (t := fun t : S ↦ (t : Fin k)) Subtype.val_injective
      (by simpa only [Fintype.card_coe] using h) hP (by simp)
    intro t
    have hy : evalWord k P Q (t : Fin k) = y := (mem_filter.mp t.property).2
    simpa only [evalWord, eval_C] using congrArg Prod.fst hy
  simp [hconst] at hpos

private theorem length_le {p k D : ℕ} [Fact p.Prime] (hkp : k < p) {w : Word p k}
    (hw : IsPolyWord D w) : k ≤ D * (univ.image w).card := calc
  k = ∑ y ∈ univ.image w, occ w y := (sum_occ_image w).symm
  _ ≤ ∑ _y ∈ univ.image w, D := sum_le_sum fun y _ ↦ occ_le_degree_bound hkp hw y
  _ = _ := by simp [Nat.mul_comm]

theorem two_le_price {p k D : ℕ} [Fact p.Prime] (hkp : k < p) (hk : 0 < k)
    {w : Word p k} (hw : IsPolyWord D w) : 2 ≤ price D w :=
  Nat.succ_le_succ ((Nat.one_le_div_iff hk).mpr (length_le hkp hw))

/-- The support price: rounding up costs at most a factor of two because
there are already at least `k/D` different outputs. -/
theorem price_bound {p k D : ℕ} [Fact p.Prime] (hkp : k < p) {w : Word p k}
    (hw : IsPolyWord D w) : k * price D w ≤ 2 * D * (univ.image w).card := by
  have hlen := length_le hkp hw
  unfold price
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2]
  have hfloor := Nat.mul_div_le (D * (univ.image w).card) k
  omega

/-- Category `m` contains exactly the admissible words of price `m`. -/
noncomputable def cat (p : ℕ) [Fact p.Prime] (k D m : ℕ) : Finset (Word p k) := by
  classical exact univ.filter fun w ↦ IsPolyWord D w ∧ price D w = m

theorem mem_cat {p k D m : ℕ} [Fact p.Prime] {w : Word p k} :
    w ∈ cat p k D m ↔ IsPolyWord D w ∧ price D w = m := by
  classical simp [cat]

/-- The union over the stated finite range is exactly the set of polynomial words. -/
theorem mem_biUnion_cat_iff {p k D : ℕ} [Fact p.Prime] {w : Word p k} :
    w ∈ (Icc 1 (D + 1)).biUnion (cat p k D) ↔ IsPolyWord D w := by
  constructor
  · intro h
    obtain ⟨m, _, hm⟩ := mem_biUnion.mp h
    exact (mem_cat.mp hm).1
  · intro hw
    exact mem_biUnion.mpr ⟨price D w, price_mem_Icc D w, mem_cat.mpr ⟨hw, rfl⟩⟩

theorem support_bound {p k D m : ℕ} [Fact p.Prime] (hkp : k < p) {w : Word p k}
    (hw : w ∈ cat p k D m) : k * m ≤ 2 * D * (univ.image w).card := by
  obtain ⟨hw', rfl⟩ := mem_cat.mp hw
  exact price_bound hkp hw'

/-- Times, a label at each time, and the shared table of output pairs. Only the
last factor costs any powers of `p`. -/
private abbrev Code (p k D m : ℕ) :=
  (Fin (D + 1) → Fin k) × (Fin (D + 1) → Fin m) × (Fin m → ZMod p × ZMod p)

private def Encodes {p k D m : ℕ} (c : Code p k D m) (w : Word p k) : Prop :=
  Function.Injective c.1 ∧ ∀ i, w (c.1 i) = c.2.2 (c.2.1 i)

private theorem exists_code {p k D m : ℕ} (hDk : D < k) {w : Word p k}
    (hm : price D w = m) : ∃ c : Code p k D m, Encodes c w := by
  obtain ⟨T, B, hT, hB, hTB⟩ := exists_samples hDk w
  let t := (equivFinOfCardEq hT).symm
  let e := equivFinOfCardEq (hB.trans hm)
  let b (i : Fin (D + 1)) : B := ⟨w (t i), hTB (t i) (t i).property⟩
  refine ⟨(fun i ↦ ↑(t i), fun i ↦ e (b i), fun j ↦ ↑(e.symm j)),
    Subtype.val_injective.comp t.injective, ?_⟩
  intro i
  change (b i).val = (e.symm (e (b i))).val
  rw [e.symm_apply_apply]

/-- Count codes, not fillings of the entire word or independent values at all
`D+1` slots. Unused or invalid codes only make this upper bound larger. -/
theorem card_cat_le_codes {p k D : ℕ} [Fact p.Prime] (hkp : k < p) (hDk : D < k) (m : ℕ) :
    (cat p k D m).card ≤ k ^ (D + 1) * m ^ (D + 1) * p ^ (2 * m) := by
  classical
  have hex (w : cat p k D m) : ∃ c : Code p k D m, Encodes c w.val :=
    exists_code hDk (mem_cat.mp w.property).2
  choose code hcode using hex
  have hinj : Function.Injective code := by
    intro u v huv
    have hv := hcode v
    rw [← huv] at hv
    apply Subtype.ext
    apply eq_of_samples hkp (hcode u).1 (mem_cat.mp u.property).1 (mem_cat.mp v.property).1
    intro i
    exact ((hcode u).2 i).trans (hv.2 i).symm
  calc
    _ = Fintype.card (cat p k D m) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Code p k D m) := Fintype.card_le_of_injective code hinj
    _ = _ := by
      simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [← pow_two p, ← pow_mul, Nat.mul_assoc]

/-- Uniform overhead independent of `m` and `p`. The bound holds for every `m`
since categories outside `Icc 1 (D+1)` are empty. -/
theorem card_cat_le {p k D : ℕ} [Fact p.Prime] (hkp : k < p) (hDk : D < k) (m : ℕ) :
    (cat p k D m).card ≤ k ^ (D + 1) * (D + 1) ^ (D + 1) * p ^ (2 * m) := by
  rcases (cat p k D m).eq_empty_or_nonempty with h | ⟨w, hw⟩
  · simp [h]
  have hm : m ≤ D + 1 := (mem_cat.mp hw).2 ▸ (mem_Icc.mp (price_mem_Icc D w)).2
  apply (card_cat_le_codes hkp hDk m).trans
  gcongr

/-- Finite polynomial-word pricing, in family form. Positivity of `D` need
not be assumed: for `D = 0` there are no admissible words. -/
theorem exists_price_categories {p k D : ℕ} [Fact p.Prime] (hkp : k < p) (hDk : D < k) :
    ∃ cats : ℕ → Finset (Word p k),
      (∀ w, IsPolyWord D w → w ∈ (Icc 1 (D + 1)).biUnion cats) ∧
      (∀ m, (cats m).card ≤ k ^ (D + 1) * (D + 1) ^ (D + 1) * p ^ (2 * m)) ∧
      ∀ m, ∀ w ∈ cats m, k * m ≤ 4 * (D + 1) * (univ.image w).card := by
  refine ⟨cat p k D, fun _ hw ↦ mem_biUnion_cat_iff.mpr hw, card_cat_le hkp hDk, ?_⟩
  intro m w hw
  exact (support_bound hkp hw).trans (Nat.mul_le_mul_right _ (show 2 * D ≤ 4 * (D + 1) by omega))

end VW.PolyPrice
