import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
# A union bound for biased bits

Use one uniform `Fin J` digit per queried address, with digit zero representing
`true`. A request for `true` leaves one possible digit; a request for either
bit leaves at most `J - 1`. Repeated addresses are counted only once.
For a fixed guard and a monochrome target, take each requested bit to be the
XOR of the guard bit at that time and the target color.
-/

namespace VW

open Finset

namespace Flip

/-- A cylinder in the table space: on at least `s` distinct coordinates it
admits at most `m` digits, and elsewhere it admits at most `J`. -/
private theorem card_piFinset_le {V : Type*} [Fintype V] [DecidableEq V] {J m s : ℕ}
    (hJ : 0 < J) (hm : m ≤ J) (D : V → Finset (Fin J)) (S : Finset V)
    (hs : s ≤ S.card) (hD : ∀ v ∈ S, (D v).card ≤ m) :
    ((Fintype.piFinset D).card : ℝ) ≤ ((m : ℝ) / J) ^ s * Fintype.card (V → Fin J) := by
  let p := (m : ℝ) / J
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hp : p ≤ 1 := (div_le_one₀ hJ').mpr (by exact_mod_cast hm)
  have hpJ : p * J = m := div_mul_cancel₀ _ hJ'.ne'
  calc
    _ = ∏ v, ((D v).card : ℝ) := by simp
    _ ≤ ∏ v, ((if v ∈ S then p else 1) * J) := by
      apply prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _)
      intro v _
      by_cases hv : v ∈ S
      · rw [if_pos hv, hpJ]
        exact_mod_cast hD v hv
      · rw [if_neg hv, one_mul]
        exact_mod_cast (show (D v).card ≤ J by simpa using (D v).card_le_univ)
    _ = p ^ S.card * Fintype.card (V → Fin J) := by
      rw [prod_mul_distrib, Fintype.prod_ite_mem S (fun _ ↦ p)]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (div_nonneg (Nat.cast_nonneg _) hJ'.le) hp hs) (Nat.cast_nonneg _)

/-- Count the tables matching every request of one word. At an address with
conflicting requests the allowed fibre is empty, so no consistency hypothesis
on the word is necessary. -/
private theorem card_matches_le {V : Type*} [Fintype V] [DecidableEq V] {k J s : ℕ} [NeZero J]
    (hJ : 2 ≤ J) (addr : Fin k → V) (req : Fin k → Bool) (H : Prop) [Decidable H]
    (hh : H → s ≤ ((univ.filter fun t ↦ req t = true).image addr).card)
    (hs : ¬ H → s ≤ (univ.image addr).card) :
    ((univ.filter fun f : V → Fin J ↦ ∀ t, decide (f (addr t) = 0) = req t).card : ℝ) ≤
      (if H then 1 / (J : ℝ) else 1 - 1 / (J : ℝ)) ^ s * Fintype.card (V → Fin J) := by
  let D (v : V) := (univ : Finset (Fin J)).filter fun j ↦
    ∀ t, addr t = v → decide (j = 0) = req t
  have hsub : (univ.filter fun f : V → Fin J ↦ ∀ t, decide (f (addr t) = 0) = req t) ⊆
      Fintype.piFinset D := by
    intro f hf
    apply Fintype.mem_piFinset.mpr
    intro v
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro t rfl
    exact (mem_filter.mp hf).2 t
  have hslot (t : Fin k) : (D (addr t)).card ≤ if req t then 1 else J - 1 := by
    have ht : D (addr t) ⊆ (if req t then {0} else univ.erase 0) := by
      intro j hj
      have hb := (mem_filter.mp hj).2 t rfl
      cases he : req t <;> simpa [he] using hb
    cases he : req t <;> simpa [he, card_erase_of_mem] using card_le_card ht
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  by_cases h : H
  · rw [if_pos h]
    simpa only [Nat.cast_one] using card_piFinset_le (m := 1) (by omega) (by omega) D _ (hh h)
      (fun v hv ↦ by
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
        simpa [(mem_filter.mp ht).2] using hslot t)
  · rw [if_neg h]
    have hratio : ((J - 1 : ℕ) : ℝ) / J = 1 - 1 / (J : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_one, sub_div,
        div_self (Nat.cast_ne_zero.mpr (NeZero.ne J))]
    rw [← hratio]
    apply card_piFinset_le (by omega) (Nat.sub_le J 1) D _ (hs h)
    intro v hv
    obtain ⟨t, _, rfl⟩ := mem_image.mp hv
    exact (hslot t).trans (by split <;> omega)

end Flip

/-- Choose a single flip bit per address so that every indexed word disagrees
with its requested bits somewhere. A hard word pays for distinct addresses
requesting `true`; a soft word pays for distinct addresses requesting either
bit. The ambient address type need not be finite: `classical` supplies both
decidability instances for arbitrary `A` and `hard`. -/
theorem exists_flip {A ι : Type*} [Fintype ι] [DecidableEq A] {k J : ℕ}
    (addr : ι → Fin k → A) (req : ι → Fin k → Bool) (hard : ι → Prop) [DecidablePred hard]
    (s : ι → ℕ) (hJ : 2 ≤ J)
    (hhard : ∀ i, hard i → s i ≤ ((univ.filter fun t ↦ req i t = true).image (addr i)).card)
    (hsoft : ∀ i, ¬ hard i → s i ≤ (univ.image (addr i)).card)
    (hbudget : (∑ i, (if hard i then 1 / (J : ℝ) else 1 - 1 / (J : ℝ)) ^ s i) < 1) :
    ∃ ξ : A → Bool, ∀ i, ∃ t, ξ (addr i t) ≠ req i t := by
  classical
  let : NeZero J := ⟨by omega⟩
  let V := univ.biUnion fun i ↦ univ.image (addr i)
  have hV (i : ι) (t : Fin k) : addr i t ∈ V :=
    mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ (mem_univ t)⟩
  let lift (i : ι) (t : Fin k) : V := ⟨addr i t, hV i t⟩
  have hcard (i : ι) (T : Finset (Fin k)) :
      (T.image (lift i)).card = (T.image (addr i)).card := calc
    _ = ((T.image (lift i)).image (Subtype.val : V → A)).card :=
      (card_image_of_injective _ Subtype.val_injective).symm
    _ = _ := by rw [image_image, show Subtype.val ∘ lift i = addr i from rfl]
  let bad (i : ι) := univ.filter fun f : V → Fin J ↦ ∀ t, decide (f (lift i t) = 0) = req i t
  let p (i : ι) := if hard i then 1 / (J : ℝ) else 1 - 1 / (J : ℝ)
  have hbad (i : ι) : ((bad i).card : ℝ) ≤ p i ^ s i * Fintype.card (V → Fin J) :=
    Flip.card_matches_le hJ (lift i) (req i) (hard i)
      (fun hi ↦ (hcard i _).symm ▸ hhard i hi) (fun hi ↦ (hcard i _).symm ▸ hsoft i hi)
  have hpos : 0 < (Fintype.card (V → Fin J) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : ((univ.biUnion bad).card : ℝ) < Fintype.card (V → Fin J) := calc
    _ ≤ ∑ i, ((bad i).card : ℝ) := by exact_mod_cast card_biUnion_le (s := univ) (t := bad)
    _ ≤ ∑ i, p i ^ s i * Fintype.card (V → Fin J) := sum_le_sum fun i _ ↦ hbad i
    _ = (∑ i, p i ^ s i) * Fintype.card (V → Fin J) := (sum_mul ..).symm
    _ < _ := by simpa only [one_mul] using mul_lt_mul_of_pos_right hbudget hpos
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card
    (t := (univ : Finset (V → Fin J))) (Nat.cast_lt.mp hlt)
  let ξ (a : A) := if h : a ∈ V then decide (f ⟨a, h⟩ = 0) else false
  refine ⟨ξ, fun i ↦ not_forall.mp ?_⟩
  intro hmatch
  apply hf (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
  intro t
  simpa only [ξ, dif_pos (hV i t), lift] using hmatch t

end VW
