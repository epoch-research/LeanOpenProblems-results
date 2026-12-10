import Submission.Proof.SeedAmplifyTable
import Submission.Proof.SeedAmplifyCover

/-! An absolute Ω(k) usable hit for every offered row in a positive fraction
of the *actual* packing. The omissions may be adversarially located. -/
namespace SeedAmplify
noncomputable section
open Finset MesoPack
open scoped Classical
abbrev vol (T : Table) : ℝ := T.pins.card

/-- One oriented end per offered site. Every such end occurs at most twice. -/
theorem image_ends {T : Table} {p : ℂ} {L : Finset ℂ} (hL : L ⊆ star T p)
    (f : ℂ → ℂ) (hf : ∀ h ∈ L, f h ∈ opp T.w p h) : L.card ≤ 2*(L.image f).card := by
  have eq : L.filter (fun h => ¬Disjoint (opp T.w p h) (L.image f)) = L :=
    filter_eq_self.mpr fun h hh => not_disjoint_iff.mpr ⟨f h,hf h hh,mem_image_of_mem f hh⟩
  simpa only [eq] using blocked L (L.image f) hL

private theorem packed_degree {T : Table} {n k : ℕ} {a b B ξ : ℝ} {F : Finset Table}
    (P : T.Packs n k a b B ξ F) (y : ℂ) :
    ((star T y).card : ℝ) ≤ degree T.key (T.sites \ F.biUnion Table.sites) y +
      ((F.filter (fun U => y ∈ U.pins)).card : ℝ)*(B*k) := by
  let V := F.filter (fun U => y ∈ U.pins)
  let M := T.sites \ F.biUnion Table.sites
  let lost := M.filter (y ∈ T.key ·)
  have sub : star T y ⊆ lost ∪ V.biUnion (star · y) := by
    intro z hz; obtain ⟨hs,hk⟩ := mem_filter.mp hz
    by_cases hm : z ∈ F.biUnion Table.sites
    · obtain ⟨U,hU,hzU⟩ := mem_biUnion.mp hm
      have hy : y ∈ U.key z := by simpa [Table.key,P.inherited U hU] using hk
      exact mem_union_right _ (mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨hU,U.key_mem hzU hy⟩,mem_filter.mpr ⟨hzU,hy⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,hm⟩,hk⟩)
  have budget := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le ..) _))
  have z : ((star T y).card : ℝ) ≤ (lost.card : ℝ) + ∑ U ∈ V, ((star U y).card : ℝ) := by exact_mod_cast budget
  apply z.trans (add_le_add le_rfl _)
  exact (V.sum_le_card_nsmul _ _ (fun U hU => (Nat.cast_le.mpr
    ((U.degree_le (mem_filter.mp hU).2).trans (Nat.sub_le ..))).trans (P.pins_le U (mem_filter.mp hU).1))).trans_eq
      (nsmul_eq_mul ..)

private theorem packing_ledger {T : Table} {d a b B ξ : ℝ} {k : ℕ} {F : Finset Table}
    (P : T.Packs T.pins.card k a b B ξ F) (hd : Dense T d) (Y : Finset ℂ) (hY : Y ⊆ T.pins) :
    (Y.card : ℝ)*(d*vol T) ≤ 3*(ξ*vol T^2) +
      (∑ U ∈ F, ((Y.filter (· ∈ U.pins)).card : ℝ))*(B*k) := by
  let M := T.sites \ F.biUnion Table.sites
  have ds : ∑ y ∈ Y, degree T.key M y ≤ M.card*3 := by
    change ∑ y ∈ Y, (M.bipartiteAbove (fun y h => y ∈ T.key h) y).card ≤ _
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    exact (M.sum_le_card_nsmul _ _ fun h hh => (card_le_card (show Y.filter (· ∈ T.key h) ⊆ T.key h from
      fun _ hy => (mem_filter.mp hy).2)).trans_eq (T.key_card (mem_sdiff.mp hh).1))
  have ds' : ∑ y ∈ Y, (degree T.key M y : ℝ) ≤ (M.card : ℝ)*3 := by exact_mod_cast ds
  have dc : ∑ y ∈ Y, ((F.filter (fun U => y ∈ U.pins)).card : ℝ) =
      ∑ U ∈ F, ((Y.filter (· ∈ U.pins)).card : ℝ) := by
    exact_mod_cast sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Y) (t := F) (fun y U => y ∈ U.pins)
  have q := Y.card_nsmul_le_sum _ _ (fun y hy => (hd y (hY hy)).trans (packed_degree P y))
  rw [sum_add_distrib,← sum_mul,dc,nsmul_eq_mul] at q
  have miss : (M.card : ℝ) ≤ ξ*vol T^2 := P.missed
  linarith only [q,ds',miss]

/-- Both thresholds depend only on the density and the packing constants. -/
def hitRate (d a B : ℝ) := a*d^2/(64*B)
def childRate (d a B : ℝ) := a*d^2/(16*B^2)

def tickets (T : Table) (p : ℂ) (L X : Finset ℂ) := L.filter (fun h => (ends T.w p h).1 ∈ X)

/-- Positive fraction of children offering at least u*k actual designated
sites with a usable first end. No relative hit guarantee inside a small list. -/
theorem many_hits {T : Table} {d a b B : ℝ} {k : ℕ} {F : Finset Table}
    (hd : 0 < d) (ha : 0 < a) (hB : 0 < B) (hk : 0 < k) (hn : 0 < vol T)
    (D : Dense T d) (P : T.Packs T.pins.card k a b B (d^2/128) F)
    (O : Table → Finset ℂ) (homit : ∀ U ∈ F, ((U.pins \ O U).card : ℝ) ≤ hitRate d a B*k)
    (p : ℂ) (L : Finset ℂ) (hL : L ⊆ star T p) (hl : d*vol T/2 ≤ (L.card : ℝ)) :
    let H := F.filter fun U => hitRate d a B*k ≤ ((tickets T p L (O U)).card : ℝ)
    H.Nonempty ∧ childRate d a B*F.card ≤ (H.card : ℝ) := by
  intro H
  let f := fun h => (ends T.w p h).1
  let Y := L.image f
  have hY : Y ⊆ T.pins := by
    intro y hy; obtain ⟨h,hh,rfl⟩ := mem_image.mp hy
    exact opp_pin (hL hh) (mem_ends (hL hh)).1
  have ycard : (L.card : ℝ) ≤ 2*(Y.card : ℝ) := by exact_mod_cast image_ends hL f (fun h hh => (mem_ends (hL hh)).1)
  let u := hitRate d a B
  have K : 0 < (k : ℝ) := by exact_mod_cast hk
  have width : 0 < B*k := mul_pos hB K
  have split (U : Table) (hU : U ∈ F) : ((Y.filter (· ∈ U.pins)).card : ℝ) ≤
      2*u*k + (if U ∈ H then B*k else 0) := by
    have hu : 0 ≤ 2*u*k := by dsimp [u,hitRate]; positivity
    by_cases he : U ∈ H
    · rw [if_pos he]; exact (Nat.cast_le.mpr (card_le_card (show Y.filter (· ∈ U.pins) ⊆ U.pins from
        fun _ hy => (mem_filter.mp hy).2))).trans ((P.pins_le U hU).trans (le_add_of_nonneg_left hu))
    rw [if_neg he,add_zero]
    have small : ((tickets T p L (O U)).card : ℝ) < u*k := lt_of_not_ge (fun h => he (mem_filter.mpr ⟨hU,h⟩))
    have sub : Y.filter (· ∈ U.pins) ⊆ (tickets T p L (O U)).image f ∪ (U.pins \ O U) := by
      intro y hy; obtain ⟨hY',hp⟩ := mem_filter.mp hy
      by_cases ho : y ∈ O U
      · obtain ⟨h,hh,rfl⟩ := mem_image.mp hY'; exact mem_union_left _ (mem_image_of_mem f (mem_filter.mpr ⟨hh,ho⟩))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,ho⟩)
    have cb := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _))
    have z : ((Y.filter (· ∈ U.pins)).card : ℝ) ≤ (tickets T p L (O U)).card + ((U.pins \ O U).card : ℝ) := by exact_mod_cast cb
    linarith only [z,small,homit U hU]
  have Hsub : H ⊆ F := filter_subset ..
  have sumsplit := sum_le_sum split
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr Hsub,
    sum_const,nsmul_eq_mul] at sumsplit
  have led := packing_ledger P D Y hY
  have yn : d*vol T/4 ≤ (Y.card : ℝ) := by linarith
  have count := P.count_le
  have tail : (F.card : ℝ)*(2*u*k)*(B*k) ≤ (d^2/32)*vol T^2 := by
    calc _ = (d^2/32)*((F.card : ℝ)*(a*(k:ℝ)^2)) := by dsimp [u,hitRate]; field_simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left count (by positivity)
  have main : d^2/8*vol T^2 ≤ (H.card : ℝ)*(B*k)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right sumsplit width.le,led,tail,
      mul_le_mul_of_nonneg_right yn (mul_pos hd hn).le,sq_nonneg (d*vol T)]
  constructor
  · apply card_pos.mp; by_contra! h
    rw [Nat.le_zero.mp h,Nat.cast_zero,zero_mul] at main
    exact (not_lt_of_ge main) (by positivity)
  · apply le_of_mul_le_mul_right (a := (B*k)^2) _ (sq_pos_of_pos width)
    calc childRate d a B * F.card * (B*k)^2 = (d^2/16)*((F.card : ℝ)*(a*(k:ℝ)^2)) := by
           dsimp [childRate]; field_simp
         _ ≤ (d^2/16)*vol T^2 := mul_le_mul_of_nonneg_left count (by positivity)
         _ ≤ _ := le_trans (by nlinarith only [sq_nonneg (d*vol T)] : d^2/16*vol T^2 ≤ d^2/8*vol T^2) main

end
end SeedAmplify
