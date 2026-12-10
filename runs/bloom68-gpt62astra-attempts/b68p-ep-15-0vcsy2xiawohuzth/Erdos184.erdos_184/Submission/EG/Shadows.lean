import Submission.EG.Interface
import Submission.EG.ShadowsBanks
import Submission.EG.ShadowsRounding

/-! # A single client set with simultaneous intercluster shadows

Discard the ports in private sets or saturated in any capped cell, then round a
quarter of the eligible pool using every cell's degree row at once.
-/

open Finset
open scoped Classical
namespace Research184
universe u
namespace Shadows

set_option exponentiation.threshold 1000 in
private theorem scale_bounds {t q n : ℕ} (ht : 200000 ≤ t) (hq : q ≤ t^51) (hn : t^1000 ≤ n) :
    200000 * (q*q) ≤ t^250 ∧ 1000 * (q*q + 1) ≤ n := by
  have ht₀ : 0 < t := by omega
  have hq₂ : q*q ≤ t^102 := (Nat.mul_le_mul hq hq).trans_eq (pow_add t 51 51).symm
  have hmult : 200000 * t^102 ≤ t^103 :=
    (Nat.mul_le_mul_right _ ht).trans_eq (pow_succ' t 102).symm
  have hpos : 0 < t^102 := pow_pos ht₀ _
  have h₁ := Nat.pow_le_pow_right ht₀ (show 103 ≤ 250 by decide)
  have h₂ := Nat.pow_le_pow_right ht₀ (show 103 ≤ 1000 by decide)
  omega

/-- Deleting the private sets and every saturated vertex from the captured target
leaves at least one ninth of the graph's order eligible for the single client set. -/
private theorem eligible_pool {V : Type*} [Fintype V] {G : SimpleGraph V} {T : Finset V}
    {t q D : ℕ} {C U : Fin q → Finset V} (hc : Clusters G T t q C)
    (hU : ∀ i, 1000*(U i).card ≤ (C i).card)
    (K : Fin q × Fin q → Finset (V × V)) (hK : ∀ p, (K p).card ≤ 100 * Fintype.card V)
    (hD : 0 < D) (hscale : 200000*(q*q) ≤ D) :
    ∃ A : Finset V, A ⊆ T ∧ A ⊆ univ.biUnion (fun i => C i \ U i) ∧
      (∀ v ∈ A, ∀ i, v ∉ U i) ∧ (∀ v ∈ A, ∀ p, bankDeg (K p) v < D) ∧
      Fintype.card V ≤ 9*A.card := by
  classical
  let n := Fintype.card V
  let H := univ.biUnion U
  let Z := univ.biUnion fun p => saturated (K p) D
  let P := T ∩ univ.biUnion C
  let A := P \ (H ∪ Z)
  have hH : 1000*H.card ≤ n := calc
    _ ≤ 1000 * ∑ i, (U i).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i, 1000 * (U i).card := mul_sum ..
    _ ≤ ∑ i, (C i).card := sum_le_sum fun i _ => hU i
    _ = (univ.biUnion C).card := (card_biUnion fun i _ j _ hij => hc.2.1 i j hij).symm
    _ ≤ _ := card_le_univ _
  have hsat : Z.card * D ≤ q*q * (2*(100*n)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using saturated_union_le K (100*n) D hK
  have hZ : 1000*Z.card ≤ n := by
    refine Nat.le_of_mul_le_mul_right ?_ hD
    calc
      _ = 1000*(Z.card * D) := Nat.mul_assoc ..
      _ ≤ 1000*(q*q * (2*(100*n))) := Nat.mul_le_mul_left _ hsat
      _ = (200000*(q*q))*n := by ring
      _ ≤ D*n := Nat.mul_le_mul_right _ hscale
      _ = _ := Nat.mul_comm ..
  have hnH {v} (hv : v ∈ A) : v ∉ H := fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)
  have hnZ {v} (hv : v ∈ A) : v ∉ Z := fun h => (mem_sdiff.mp hv).2 (mem_union_right _ h)
  have clean v (hv : v ∈ A) i : v ∉ U i := fun h => hnH hv (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)
  refine ⟨A, fun v hv => (mem_inter.mp (mem_sdiff.mp hv).1).1, ?_, clean, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp (mem_inter.mp (mem_sdiff.mp hv).1).2
    exact mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hvi, clean v hv i⟩⟩
  · intro v hv p
    refine lt_of_not_ge fun h => hnZ hv ?_
    exact mem_biUnion.mpr ⟨p, mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  · have hcap : n ≤ 8*P.card := hc.2.2.2
    have hlost : P.card ≤ A.card + (H ∪ Z).card := card_le_card_sdiff_add_card
    have hsum := card_union_le H Z
    change n ≤ 9*A.card
    omega

end Shadows

open Shadows in
/-- At every sufficiently large scale, some single large client set has enough
outside shadow edges in every intercluster cell, with bounded physical degree. -/
theorem find_shadow : ∀ᶠ t : ℕ in Filter.atTop,
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (T : Finset V) (q : ℕ)
      (C U : Fin q → Finset V),
    t^1000 ≤ Fintype.card V → Fintype.card V ≤ t^1001 → Clusters G T t q C →
    (∀ i, U i ⊆ C i ∧ 1000*(U i).card ≤ (C i).card) →
    ∃ (B : Finset V) (F : Fin q → Fin q → Finset (V × V)),
      B ⊆ T ∧ B ⊆ Finset.univ.biUnion (fun i => C i \ U i) ∧
      Fintype.card V ≤ 100*B.card ∧ Shadow G C U B F t := by
  classical
  refine Filter.eventually_atTop.mpr ⟨200000, ?_⟩
  intro t ht V _ G T q C U hmin _hmax hc hU
  let n := Fintype.card V
  let D := t^250
  let E (p : Fin q × Fin q) := links G (C p.1 \ U p.1) (C p.2 \ U p.2)
  choose K hK using fun p => exists_bank (E p) (100*n) D
  obtain ⟨hscale, hloss⟩ := scale_bounds ht hc.1 hmin
  have hD : 0 < D := pow_pos (by omega : 0 < t) _
  obtain ⟨A, hAT, hAP, clean, low, hA⟩ := eligible_pool hc (fun i => (hU i).2) K
    (fun p => (hK p).size) hD hscale
  obtain ⟨B, hBA, hsize, hloads⟩ := round_quarter A (fun p v => bankDeg (K p) v)
  simp only [Fintype.card_prod, Fintype.card_fin] at hsize
  refine ⟨B, fun i j => outside (K (i,j)) B, hBA.trans hAT, hBA.trans hAP, ?_, ?_⟩
  · omega
  · have half (p) : 2 * (∑ v ∈ B, bankDeg (K p) v) ≤ (K p).card := by
      have h₁ := hloads p
      have h₂ := sum_bankDeg_le (K p) A
      omega
    have cell (i j : Fin q) := outside_cell (B := B) (hK (i,j))
      (fun v hv => ⟨clean v (hBA hv) i, clean v (hBA hv) j⟩)
      (fun v hv => low v (hBA hv) (i,j)) (half (i,j))
    exact ⟨fun i j _ => (cell i j).1, fun i j _ => (cell i j).2.1,
      fun i j _ => (cell i j).2.2⟩

end Research184
