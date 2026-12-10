import Submission.D713DeckDefs

/-! Counting in a finite product of fibers. All bounds below are on cardinalities,
so no conditioning on a good event or independence of different tests is needed. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Complete
open Finset Function Fintype
open scoped Classical

variable {I X : Type*} [Fintype I] [DecidableEq I] {θ : ℝ}

/-- A restriction at one coordinate costs exactly the same fraction in the full box. -/
theorem one_test (F : I → Finset X) (i : I) (p : X → Prop)
    (h : (((F i).filter p).card : ℝ) ≤ θ * (F i).card) :
    (((piFinset F).filter (fun g ↦ p (g i))).card : ℝ) ≤ θ * (piFinset F).card := by
  classical
  let T := (F i).filter p
  let rest := ∏ j ∈ univ.erase i, (F j).card
  have size (t : Finset X) : (piFinset (update F i t)).card = t.card * rest := by
    rw [card_piFinset]
    calc ∏ j, (update F i t j).card = ∏ j, update (fun j ↦ (F j).card) i t.card j := by
           apply Fintype.prod_congr; intro j; by_cases hj : j = i <;> simp [hj]
         _ = _ := by simp [prod_update_of_mem, rest, erase_eq]
  have all_size := size (F i)
  rw [update_eq_self] at all_size
  have restrict : (piFinset F).filter (fun g ↦ p (g i)) = piFinset (update F i T) := by
    rw [piFinset_update_eq_filter_piFinset_mem _ _ (filter_subset ..)]
    ext g
    simp only [mem_filter]
    exact ⟨fun ⟨hg,hp⟩ ↦ ⟨hg, mem_piFinset.mp hg i, hp⟩, fun h ↦ ⟨h.1,h.2.2⟩⟩
  rw [restrict, size, all_size, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

/-- Fix the source coordinate `i`. A test on a *different* coordinate `j` may
use this fixed value; its uniform row bound survives summation over the source. -/
theorem two_test (F : I → Finset X) {i j : I} (ne : i ≠ j) (p : X → X → Prop)
    (h : ∀ x ∈ F i, (((F j).filter (p x)).card : ℝ) ≤ θ * (F j).card) :
    (((piFinset F).filter (fun g ↦ p (g i) (g j))).card : ℝ) ≤ θ * (piFinset F).card := by
  classical
  let box := piFinset F
  let E := box.filter (fun g ↦ p (g i) (g j))
  have splitCard (A : Finset (I → X)) (sub : A ⊆ box) :
      (A.card : ℝ) = ∑ x ∈ F i, ((A.filter (fun g ↦ g i = x)).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (fun g hg ↦ mem_piFinset.mp (sub hg) i)
  have row (x) (hx : x ∈ F i) : ((E.filter (fun g ↦ g i = x)).card : ℝ) ≤
      θ * (box.filter (fun g ↦ g i = x)).card := by
    let T := update F i {x}
    have ht : piFinset T = box.filter (fun g ↦ g i = x) :=
      piFinset_update_singleton_eq_filter_piFinset_eq F i hx
    have e : E.filter (fun g ↦ g i = x) = (piFinset T).filter (fun g ↦ p x (g j)) := by
      rw [ht]; ext g; simp only [E, mem_filter]
      exact ⟨fun ⟨⟨hb,hp⟩,he⟩ ↦ ⟨⟨hb,he⟩, he ▸ hp⟩,
        fun ⟨⟨hb,he⟩,hp⟩ ↦ ⟨⟨hb,he.symm ▸ hp⟩,he⟩⟩
    rw [e, ← ht]
    apply one_test
    simpa only [T, update_of_ne ne.symm] using h x hx
  change (E.card : ℝ) ≤ θ * box.card
  rw [splitCard E (filter_subset ..), splitCard box Subset.rfl, mul_sum]
  exact sum_le_sum row

/-- A union bound, with all tests measured in the original sample space. -/
theorem miss_all {T : Type*} [Fintype T] (box : Finset X) (live : box.Nonempty)
    (bad : T → X → Prop) (cost : (Fintype.card T : ℝ) * θ < 1)
    (bound : ∀ t, ((box.filter (bad t)).card : ℝ) ≤ θ * box.card) :
    ∃ g ∈ box, ∀ t, ¬bad t g := by
  classical
  let E (t : T) := box.filter (bad t)
  have h : ((univ.biUnion E).card : ℝ) < box.card := calc
    _ ≤ ∑ t, ((E t).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ : T, θ * box.card := sum_le_sum fun t _ ↦ bound t
    _ = (Fintype.card T : ℝ) * θ * box.card := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
    _ < _ := by simpa only [one_mul] using mul_lt_mul_of_pos_right cost (Nat.cast_pos.mpr live.card_pos)
  obtain ⟨g,hg,good⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp h)
  exact ⟨g,hg,fun t ht ↦ good (mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨hg,ht⟩⟩)⟩

end D713.Pack.Complete
