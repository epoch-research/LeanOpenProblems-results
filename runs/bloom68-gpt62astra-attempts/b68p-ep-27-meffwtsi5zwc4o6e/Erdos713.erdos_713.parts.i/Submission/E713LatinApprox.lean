import Submission.E713LatinRound
import Submission.E713LatinGroup

/-! # Rounding a separated, approximately closed set of permutations

The row indices `I` need not be the column type `X`. A matching of approximate
left translates is a permutation of `I`, **not** required to be a homomorphic
function of the multiplier. Matchings compose with additive mean error. A
single common test input gives the Hamming gap; a single test input for a
product gives an approximant which is the quotient of two good rows.
-/

namespace E713.Latin

open Equiv
noncomputable section

variable {I X : Type*} [Fintype I] [Fintype X]

/-- Error of one input/near-image pair of the proposed matching `σ`. -/
def matchErr (R : I → Perm X) (g : Perm X) (σ : Perm I) (i : I) := hd (g * R i) (R (σ i))

def matchCost (R : I → Perm X) (g : Perm X) (σ : Perm I) := avg (matchErr R g σ)

def CanMatch (R : I → Perm X) (g : Perm X) (c : ℝ) := ∃ σ, matchCost R g σ ≤ c

omit [Fintype I] in
theorem match_nonneg (R : I → Perm X) (g : Perm X) (σ : Perm I) (i : I) : 0 ≤ matchErr R g σ i := hd_nonneg ..
@[simp] theorem matchCost_one (R : I → Perm X) : matchCost R 1 1 = 0 := by
  change avg (fun i ↦ hd (1 * R i) (R i)) = 0; simp

theorem matchCost_mul (R : I → Perm X) (g h : Perm X) (σ τ : Perm I) :
    matchCost R (g*h) (σ*τ) ≤ matchCost R h τ + matchCost R g σ := calc
  _ ≤ avg (fun i ↦ matchErr R h τ i + matchErr R g σ (τ i)) := by
    apply avg_mono; intro i
    simpa [matchErr, mul_assoc] using hd_tri (g*(h*R i)) (g*R (τ i)) (R (σ (τ i)))
  _ = _ := by rw [avg_add, avg_perm τ (matchErr R g σ)]; rfl

@[simp] theorem matchCost_inv (R : I → Perm X) (g : Perm X) (σ : Perm I) :
    matchCost R g⁻¹ σ⁻¹ = matchCost R g σ := by
  unfold matchCost; rw [← avg_perm σ (matchErr R g⁻¹ σ⁻¹)]
  apply avg_congr; intro i
  have h := hd_left g (g⁻¹ * R (σ i)) (R i)
  simpa [matchErr, ← mul_assoc, hd_symm (R (σ i))] using h.symm

/-- When row labels are given by a completed base column, the ambient
permutation `g` itself provides a candidate matching. -/
def defect (R : X → Perm X) (g : Perm X) := matchCost R g g

theorem defect_nonneg (R : X → Perm X) (g : Perm X) : 0 ≤ defect R g := avg_nonneg (match_nonneg _ _ _)

/-- No matching need be supplied: on a separated set one may choose arbitrary
near-images on the good inputs. They are distinct, so this partial injection
extends to an honest permutation of the row indices. -/
theorem canMatch_of_near_images [Nonempty I] [Nonempty X] (R : I → Perm X)
    (g : Perm X) (ε η : ℝ) (hε : 0 ≤ ε)
    (hsep : ∀ i j, i ≠ j → 2 * ε < hd (R i) (R j))
    (hbad : avg (fun j ↦ bit (¬ ∃ k, hd (g * R j) (R k) ≤ ε)) ≤ η) :
    CanMatch R g (ε + η) := by
  let B := fun j ↦ ∃ k, hd (g * R j) (R k) ≤ ε
  let target := fun j : {j // B j} ↦ j.property.choose
  have ht (j : {j // B j}) : hd (g * R j) (R (target j)) ≤ ε := j.property.choose_spec
  have inj : Function.Injective target := by
    intro i j he; apply Subtype.ext; by_contra hne
    have hi := ht i; rw [he] at hi
    linarith [ht j, hsep i j hne, hd_left g (R i) (R j),
      hd_tri (g*R i) (R (target j)) (g*R j), hd_symm (R (target j)) (g*R j)]
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair (Subtype.val : {j // B j} → I) target Subtype.val_injective inj
  refine ⟨σ, ?_⟩
  have per (j : I) : matchErr R g σ j ≤ ε + bit (¬B j) := by
    by_cases h : B j
    · change hd (g * R j) (R (σ j)) ≤ _
      rw [show σ j = target ⟨j,h⟩ from hσ ⟨j,h⟩]; simpa [bit, h] using ht ⟨j,h⟩
    · have hb : hd (g * R j) (R (σ j)) ≤ 1 := by
        apply le_trans (avg_mono (g := fun _ : X ↦ 1) _) (avg_const 1).le
        intro y; unfold bit; split <;> norm_num
      change hd _ _ ≤ _; simp [bit, h]; linarith
  have hm := avg_mono per
  change avg (fun j ↦ bit (¬ B j)) ≤ η at hbad
  change avg (matchErr R g σ) ≤ _; rw [avg_add, avg_const] at hm; linarith

/-- Sparse exceptions are allowed, but the section error bound is uniform on `S`. -/
structure NearlyClosed (R : I → Perm X) (S : I → Prop) : Prop where
  rare : avg (fun i ↦ bit (¬S i)) ≤ 0.01
  sep : ∀ i j, S i → S j → i ≠ j → 0.9 ≤ hd (R i) (R j)
  closedRow : ∀ i, S i → CanMatch R (R i) 0.000001

namespace NearlyClosed
variable [Nonempty I] {R : I → Perm X} {S : I → Prop} (H : NearlyClosed R S)

/-- The usual near-closure hypothesis on an independently indexed separated set.
For every left factor, almost every product is near *some* row. -/
theorem of_near_images [Nonempty X]
    (hs : ∀ i j, i ≠ j → 0.9 ≤ hd (R i) (R j))
    (hm : ∀ i, avg (fun j ↦ bit (¬ ∃ k, hd (R i * R j) (R k) ≤ 0.0000005)) ≤ 0.0000005) :
    NearlyClosed R (fun _ ↦ True) where
  rare := by simp [bit]; norm_num
  sep := fun i j _ _ ↦ hs i j
  closedRow i _ := by
    have h := canMatch_of_near_images R (R i) _ _ (by norm_num : (0 : ℝ) ≤ 0.0000005)
      (fun j k hjk ↦ by linarith [hs j k hjk]) (hm i)
    convert h using 1; norm_num

include H

private theorem gap {g h : Perm X} (hg : CanMatch R g 0.000002) (hh : CanMatch R h 0.000002)
    (hgh : hd g h < 0.5) : hd g h ≤ 0.03 := by
  obtain ⟨σ, hg⟩ := hg
  obtain ⟨τ, hh⟩ := hh
  let B := fun i ↦ bit (¬S i)
  obtain ⟨i, hi⟩ := exists_le_avg fun i ↦ matchErr R g σ i + matchErr R h τ i + B (σ i) + B (τ i)
  simp only [avg_add, avg_perm σ B, avg_perm τ B] at hi
  change avg (matchErr R g σ) ≤ _ at hg
  change avg (matchErr R h τ) ≤ _ at hh
  have hr : avg B ≤ 0.01 := H.rare
  have nn (j : I) : 0 ≤ B j := bit_nonneg _
  have gi : S (σ i) := not_not.mp (not_of_bit_lt_one (p := ¬S (σ i)) (by
    change B (σ i) < 1; linarith [match_nonneg R g σ i, match_nonneg R h τ i, nn (τ i)]))
  have hi' : S (τ i) := not_not.mp (not_of_bit_lt_one (p := ¬S (τ i)) (by
    change B (τ i) < 1; linarith [match_nonneg R g σ i, match_nonneg R h τ i, nn (σ i)]))
  have small : matchErr R g σ i + matchErr R h τ i ≤ 0.03 := by linarith [nn (σ i), nn (τ i)]
  unfold matchErr at small
  by_cases e : σ i = τ i
  · rw [e] at small
    linarith [hd_tri (g*R i) (R (τ i)) (h*R i), hd_right g h (R i), hd_symm (R (τ i)) (h*R i)]
  · have := H.sep _ _ gi hi' e
    linarith [hd_four (R (σ i)) (g*R i) (h*R i) (R (τ i)), hd_right g h (R i),
      hd_symm (R (σ i)) (g*R i)]

private theorem nearMul {g h : Perm X} (hg : CanMatch R g 0.000002) (hh : CanMatch R h 0.000002) :
    ∃ z, CanMatch R z 0.000002 ∧ hd z (g*h) ≤ 0.03 := by
  obtain ⟨σ, hg⟩ := hg
  obtain ⟨τ, hh⟩ := hh
  let w := g*h
  let μ := σ*τ
  have hw : matchCost R w μ ≤ 0.000004 := by dsimp [w, μ]; linarith [matchCost_mul R g h σ τ]
  let B := fun i ↦ bit (¬S i)
  obtain ⟨i, hi⟩ := exists_le_avg fun i ↦ matchErr R w μ i + B i + B (μ i)
  simp only [avg_add, avg_perm μ B] at hi
  change avg (matchErr R w μ) ≤ _ at hw
  have hr : avg B ≤ 0.01 := H.rare
  have nn (j : I) : 0 ≤ B j := bit_nonneg _
  have si : S i := not_not.mp (not_of_bit_lt_one (p := ¬S i) (by
    change B i < 1; linarith [match_nonneg R w μ i, nn (μ i)]))
  have swi : S (μ i) := not_not.mp (not_of_bit_lt_one (p := ¬S (μ i)) (by
    change B (μ i) < 1; linarith [match_nonneg R w μ i, nn i]))
  refine ⟨R (μ i) * (R i)⁻¹, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := H.closedRow _ si
    obtain ⟨b, hb⟩ := H.closedRow _ swi
    refine ⟨b*a⁻¹, ?_⟩
    have k := matchCost_mul R (R (μ i)) (R i)⁻¹ b a⁻¹
    rw [matchCost_inv] at k; linarith
  · change hd _ w ≤ _; rw [← hd_right _ _ (R i), mul_assoc, inv_mul_cancel, mul_one, hd_symm]
    change matchErr R w μ i ≤ _; linarith [nn i, nn (μ i)]

/-- All low-defect permutations, with products rounded back by one good input/near-image pair. -/
def chunk : Chunk X where
  mem g := CanMatch R g 0.000002
  one_mem := ⟨1, by rw [matchCost_one]; norm_num⟩
  inv_mem g hg := by
    obtain ⟨σ, hσ⟩ := hg; exact ⟨σ⁻¹, by rwa [matchCost_inv]⟩
  gap := H.gap
  nearMul := H.nearMul

def rowClass (i : {x // S x}) : H.chunk.Q :=
  H.chunk.cl ⟨R i, (H.closedRow i i.2).imp fun _ h ↦ h.trans (by norm_num)⟩

theorem rep_rowClass (i : {x // S x}) : hd (H.chunk.rep (H.rowClass i)) (R i) ≤ 0.03 :=
  H.chunk.rep_cl _

/-- Every product close to a good row is represented by its exact group product. -/
theorem rowClass_mul (i j k : {x // S x}) (h : hd (R i * R j) (R k) ≤ 0.1) :
    H.rowClass i * H.rowClass j = H.rowClass k := by
  apply H.chunk.eq_of_close
  let r := fun i : {x // S x} ↦ H.chunk.rep (H.rowClass i)
  have hr (i : {x // S x}) : hd (r i) (R i) ≤ 0.03 := H.rep_rowClass i
  have hp : hd (H.chunk.rep (H.rowClass i * H.rowClass j)) (r i * r j) ≤ 0.06 := H.chunk.rep_mul _ _
  change hd (H.chunk.rep (H.rowClass i * H.rowClass j)) (r k) < _
  linarith [hd_mul (r i) (r j) (R i) (R j), hr i, hr j, hr k, hd_symm (R k) (r k),
    hd_four (H.chunk.rep (H.rowClass i * H.rowClass j)) (r i * r j) (R i * R j) (R k),
    hd_tri (H.chunk.rep (H.rowClass i * H.rowClass j)) (R k) (r k)]

theorem rowClass_injective : Function.Injective H.rowClass := by
  intro i j h
  apply Subtype.ext; by_contra ne
  have hi : hd (H.chunk.rep (H.rowClass i)) (R i) ≤ 0.03 := H.chunk.rep_cl _
  have hj : hd (H.chunk.rep (H.rowClass j)) (R j) ≤ 0.03 := H.chunk.rep_cl _
  rw [h] at hi
  linarith [hd_tri (R i) (H.chunk.rep (H.rowClass j)) (R j), H.sep _ _ i.2 j.2 ne,
    hd_symm (R i) (H.chunk.rep (H.rowClass j))]

theorem rowClass_sq (i : {x // S x}) (hi : hd (R i) (R i)⁻¹ ≤ 0.01) : H.rowClass i ^ 2 = 1 :=
  H.chunk.cl_sq _ hi

/-- Almost all rounded representatives can be distinguished by their image of a single index. -/
theorem upper_card : 0.99 * (Fintype.card H.chunk.Q : ℝ) ≤ Fintype.card I := by
  classical
  let C := H.chunk
  have hMatch (q : C.Q) : CanMatch R (C.rep q) 0.000002 := C.rep_mem q
  let σ := fun q ↦ (hMatch q).choose
  let bad := fun (q : C.Q) i ↦ bit (0.1 < matchErr R (C.rep q) (σ q) i)
  have hrow (q : C.Q) : avg (bad q) ≤ 0.01 := by
    have hq : matchCost R (C.rep q) (σ q) ≤ 0.000002 := (hMatch q).choose_spec
    have h := markov (matchErr R (C.rep q) (σ q)) (match_nonneg _ _ _) 0.1
    change 0.1 * avg (bad q) ≤ matchCost R (C.rep q) (σ q) at h
    linarith
  obtain ⟨i, hi⟩ := exists_le_avg fun i ↦ avg (fun q ↦ bad q i)
  rw [← avg_swap bad] at hi
  have hr := avg_mono hrow
  rw [avg_const] at hr
  let P := fun q : C.Q ↦ ¬(0.1 < matchErr R (C.rep q) (σ q) i)
  have hP : 0.99 ≤ avg (fun q ↦ bit (P q)) := by
    dsimp only [P]; rw [avg_bit_not]; change 0.99 ≤ 1 - avg (fun q ↦ bad q i); linarith
  have hinj : Function.Injective (fun q : {q // P q} ↦ σ q i) := by
    intro q r e
    apply Subtype.ext; apply C.eq_of_close
    have hq : hd (C.rep q * R i) (R (σ q i)) ≤ 0.1 := le_of_not_gt q.2
    have hrr : hd (C.rep r * R i) (R (σ r i)) ≤ 0.1 := le_of_not_gt r.2
    dsimp only at e; rw [e] at hq
    linarith [hd_tri (C.rep q * R i) (R (σ r i)) (C.rep r * R i),
      hd_symm (R (σ r i)) (C.rep r * R i), hd_right (C.rep q) (C.rep r) (R i)]
  calc
    _ ≤ (Fintype.card C.Q : ℝ) * avg (fun q ↦ bit (P q)) := by rw [mul_comm 0.99]; gcongr
    _ = Nat.card {q // P q} := card_mul_avg_bit P
    _ ≤ (Nat.card I : ℝ) := by exact_mod_cast Nat.card_le_card_of_injective _ hinj
    _ = _ := by rw [Nat.card_eq_fintype_card]

/-- Binary order from a separated, approximately closed table of near-involutions. -/
theorem binary_order (hi : ∀ i, S i → hd (R i) (R i)⁻¹ ≤ 0.01) :
    ∃ a : ℕ, 0.95 * (Fintype.card I : ℝ) ≤ 2 ^ a ∧ (2 ^ a : ℝ) ≤ 1.05 * Fintype.card I := by
  classical
  let C := H.chunk
  let P := fun q : C.Q ↦ q^2 = 1
  have hu : 0.99 * (Fintype.card C.Q : ℝ) ≤ Fintype.card I := H.upper_card
  have hl : 0.99 * (Fintype.card I : ℝ) ≤ (Nat.card {i // S i} : ℝ) := by
    have h := H.rare
    rw [avg_bit_not] at h
    rw [← card_mul_avg_bit, mul_comm 0.99]; gcongr; linarith
  let f := fun i : {i // S i} ↦ (⟨H.rowClass i, H.rowClass_sq i (hi i i.2)⟩ : {q // P q})
  have hfi : Function.Injective f := fun _ _ e ↦ H.rowClass_injective (congrArg Subtype.val e)
  have hf : (Nat.card {i // S i} : ℝ) ≤ Nat.card {q // P q} := by
    exact_mod_cast Nat.card_le_card_of_injective f hfi
  have hm : (Nat.card {q // P q} : ℝ) ≤ Fintype.card C.Q := by
    rw [← Nat.card_eq_fintype_card]; exact_mod_cast Nat.card_le_card_of_injective _ (Subtype.val_injective (p := P))
  have hfrac : 0.75 < avg (fun q ↦ bit (P q)) := by
    have hp : (0 : ℝ) < Fintype.card C.Q := by exact_mod_cast Fintype.card_pos
    apply lt_of_mul_lt_mul_left (a := (Fintype.card C.Q : ℝ)) _ (le_of_lt hp)
    rw [card_mul_avg_bit]; linarith
  have hbin : avg (fun q : C.Q ↦ bit (q ^ 2 ≠ 1)) < 1/4 := by
    change avg (fun q ↦ bit (¬P q)) < _; rw [avg_bit_not]; linarith
  obtain ⟨a, ha⟩ := binary_group_order hbin
  have he : (Fintype.card C.Q : ℝ) = 2^a := by rw [Nat.card_eq_fintype_card] at ha; exact_mod_cast ha
  refine ⟨a, ?_, ?_⟩ <;> rw [← he] <;> linarith

end NearlyClosed

/-- Standalone rounding theorem, with no prescribed matchings and no relation
between the number of rows and the number of columns. `C.Q` is a finite group;
the injection preserves all approximate multiplication tests at tolerance `0.1`.
The injection and the cardinal bound put its order in `[|I|, |I|/0.99]`. -/
theorem round_separated_permutations [Nonempty I] [Nonempty X] (R : I → Perm X)
    (hs : ∀ i j, i ≠ j → 0.9 ≤ hd (R i) (R j))
    (hm : ∀ i, avg (fun j ↦ bit (¬ ∃ k, hd (R i * R j) (R k) ≤ 0.0000005)) ≤ 0.0000005) :
    ∃ (C : Chunk X) (f : I ↪ C.Q), 0.99 * (Fintype.card C.Q : ℝ) ≤ Fintype.card I ∧
      (∀ i, hd (C.rep (f i)) (R i) ≤ 0.03) ∧
      ∀ i j k, hd (R i * R j) (R k) ≤ 0.1 → f i * f j = f k := by
  let H := NearlyClosed.of_near_images hs hm
  let incl := fun i : I ↦ (⟨i, True.intro⟩ : { _x : I // True })
  have hincl : Function.Injective incl := fun _ _ e ↦ congrArg Subtype.val e
  exact ⟨H.chunk, ⟨H.rowClass ∘ incl, H.rowClass_injective.comp hincl⟩, H.upper_card,
    fun i ↦ H.rep_rowClass (incl i), fun i j k ↦ H.rowClass_mul (incl i) (incl j) (incl k)⟩

end
end E713.Latin
