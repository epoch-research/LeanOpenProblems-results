import FormalConjecturesUtil

/-!
# Finite simultaneous fibre pruning

An entire small fibre is erased and its label permanently removed.  The
induction is on the finite label set.  Thus no label is charged twice and
no termination, retention, or independence assumption is hidden.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Erdos571.OrientedTheta
open Finset
variable {X Y : Type*}

/-- Simultaneously retain every nonempty fibre above its own real threshold.
The cost is the SUM of the original label budgets, with no repeated charges. -/
theorem prune_fibres (C : Finset X) (J : Finset Y) (R : X → Y → Prop)
    (b : Y → ℝ) (hb : ∀ y ∈ J, 0 ≤ b y) :
    ∃ S ⊆ C, (C.card : ℝ) ≤ S.card + ∑ y ∈ J, b y ∧
      ∀ y ∈ J, ∀ x ∈ S, R x y → b y ≤ (S.filter (fun z => R z y)).card := by
  classical
  induction J using Finset.strongInductionOn generalizing C with
  | _ J ih =>
    by_cases hgood : ∀ y ∈ J, ∀ x ∈ C, R x y → b y ≤ (C.filter (fun z => R z y)).card
    · refine ⟨C,Subset.refl _,?_,hgood⟩
      have : (0 : ℝ) ≤ ∑ y ∈ J, b y := sum_nonneg hb
      linarith
    · push Not at hgood
      obtain ⟨y,hy,x,hx,hxy,hsmall⟩ := hgood
      let C' := C.filter (fun z => ¬ R z y)
      obtain ⟨S,hSC,hbound,hS⟩ := ih (J.erase y) (erase_ssubset hy) C' (by
        intro z hz
        exact hb z (mem_erase.mp hz).2)
      have hpart : C'.card + (C.filter (fun z => R z y)).card = C.card := by
        dsimp [C']
        simpa only [not_not] using
          (card_filter_add_card_filter_not (s := C) (fun z => ¬R z y))
      have hpartR : (C'.card : ℝ) + (C.filter (fun z => R z y)).card = C.card := by
        exact_mod_cast hpart
      refine ⟨S,hSC.trans (filter_subset _ _),?_,?_⟩
      · rw [← sum_erase_add _ _ hy]
        linarith
      · intro z hz w hw hwz
        by_cases he : z = y
        · subst z
          exact ((mem_filter.mp (hSC hw)).2 hwz).elim
        · exact hS z (mem_erase.mpr ⟨he,hz⟩) w hw hwz

/-- Strictly more objects than all deletion budgets forces a nonempty
simultaneously regular subfamily. -/
theorem prune_fibres_nonempty (C : Finset X) (J : Finset Y) (R : X → Y → Prop)
    (b : Y → ℝ) (hb : ∀ y ∈ J, 0 ≤ b y)
    (hlarge : (∑ y ∈ J, b y) < C.card) :
    ∃ S ⊆ C, S.Nonempty ∧
      ∀ y ∈ J, ∀ x ∈ S, R x y → b y ≤ (S.filter (fun z => R z y)).card := by
  obtain ⟨S,hSC,hbound,hS⟩ := prune_fibres C J R b hb
  refine ⟨S,hSC,?_,hS⟩
  by_contra hn
  have he : S = ∅ := not_nonempty_iff_eq_empty.mp hn
  simp only [he,card_empty,Nat.cast_zero,zero_add] at hbound
  linarith

/-- Exact initial-fibre cost, applicable also to incomplete endpoint label
sets when every object maps into the set. -/
theorem sum_fibre_card {C : Finset X} {J : Finset Y} (f : X → Y)
    (hf : ∀ x ∈ C, f x ∈ J) :
    ∑ y ∈ J, (C.filter (fun x => f x = y)).card = C.card := by
  classical
  simpa only using Finset.sum_card_fiberwise_eq_card_filter (s := C) (t := J) f |>.trans (by
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.1,fun h => ⟨h,hf x h⟩⟩)

end Erdos571.OrientedTheta
