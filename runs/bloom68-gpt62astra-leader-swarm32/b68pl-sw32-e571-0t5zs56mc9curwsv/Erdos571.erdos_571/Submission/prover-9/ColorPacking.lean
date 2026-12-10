import FormalConjecturesUtil

/-! # Partite restriction and disjoint thinning for finite path families -/

namespace Erdos571.PathPacking

open Finset Fintype Function
open scoped Classical

private noncomputable def completion {V I : Type*} (e : I ↪ V) :
    {c : V → I // ∀ i, c (e i) = i} ≃ (↥((Set.range e)ᶜ : Set V) → I) := by
  let f := Equiv.ofInjective e e.injective
  let extend (g : ↥((Set.range e)ᶜ : Set V) → I) (v : V) : I :=
    if h : v ∈ Set.range e then f.symm ⟨v, h⟩ else g ⟨v, h⟩
  have hex (g : ↥((Set.range e)ᶜ : Set V) → I) (i : I) : extend g (e i) = i := by
    dsimp only [extend]
    rw [dif_pos (Set.mem_range_self i)]
    exact f.symm_apply_apply i
  refine ⟨fun c u => c.val u.val, fun g => ⟨extend g, hex g⟩, ?_, ?_⟩
  · intro c
    ext v
    by_cases hv : v ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hv
      simp only [hex, c.prop]
    · simp only [extend, dif_neg hv]
  · intro g
    ext v
    simp only [extend, dif_neg v.prop]

private theorem count_prescribed {V I : Type*} [Fintype V] [Fintype I] (e : I ↪ V) :
    Fintype.card I ^ Fintype.card I *
      (univ.filter fun c : V → I => ∀ i, c (e i) = i).card = Fintype.card (V → I) := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (completion e), Fintype.card_fun,
    Fintype.card_fun, ← pow_add]
  congr 1
  have hr := Fintype.card_congr (Equiv.ofInjective e e.injective)
  have hh := Fintype.card_congr (Equiv.Set.sumCompl (Set.range e))
  simpa only [Fintype.card_sum, hr] using hh

/-- Color the vertices by roles to preserve a constant fraction of injective tuples. -/
theorem role_coloring {P I V : Type*} [Fintype I] [Fintype V] [Nonempty I]
    (W : Finset P) (e : P → I ↪ V) :
    ∃ c : V → I, W.card ≤ Fintype.card I ^ Fintype.card I *
      (W.filter (fun p => ∀ i, c (e p i) = i)).card := by
  classical
  let good (c : V → I) (p : P) := ∀ i, c (e p i) = i
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image (univ : Finset (V → I))
    (fun c => (W.filter (good c)).card) Finset.univ_nonempty
  refine ⟨c, Nat.le_of_mul_le_mul_left (c := Fintype.card (V → I)) ?_ Fintype.card_pos⟩
  let d := Fintype.card I ^ Fintype.card I
  change Fintype.card (V → I) * W.card ≤ Fintype.card (V → I) * (d * (W.filter (good c)).card)
  have h₁ : ∑ p ∈ W, d * (univ.filter (fun b : V → I => good b p)).card =
      Fintype.card (V → I) * W.card := by
    simp [d, good, count_prescribed, Nat.mul_comm]
  have h₂ : ∑ p ∈ W, (univ.filter (fun b : V → I => good b p)).card =
      ∑ b, (W.filter (good b)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [← h₁, ← Finset.mul_sum, h₂]
  calc d * ∑ b, (W.filter (good b)).card ≤ d * ∑ _ : V → I, (W.filter (good c)).card :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum hc)
       _ = _ := by simp; ring

/-- Greedy packing in a family of sets of bounded size, where each element has
bounded multiplicity in the family. The `+1` also covers empty witness sets. -/
theorem disjoint_thinning {P V : Type*} (W : Finset P) (foot : P → Finset V)
    (m L : ℕ) (hm : ∀ p ∈ W, (foot p).card ≤ m)
    (hL : ∀ v, (W.filter (fun p => v ∈ foot p)).card ≤ L) :
    ∃ W' ⊆ W, (W' : Set P).Pairwise (fun p q => Disjoint (foot p) (foot q)) ∧
      W.card ≤ W'.card * (m * L + 1) := by
  classical
  let good (s : Finset P) := (s : Set P).Pairwise (fun p q => Disjoint (foot p) (foot q))
  let subsets := W.powerset.filter good
  obtain ⟨S, hS₁, hmax⟩ := Finset.exists_max_image subsets Finset.card
    ⟨∅, by simp [subsets, good]⟩
  have ⟨hSW, hS⟩ : S ⊆ W ∧ good S := by simpa [subsets] using hS₁
  refine ⟨S, hSW, hS, ?_⟩
  let C (p : P) := insert p ((foot p).biUnion fun v => W.filter fun q => v ∈ foot q)
  have hmem {p q : P} (hpS : p ∈ S) (hqW : q ∈ W) {v : V} (hp : v ∈ foot p)
      (hq : v ∈ foot q) : q ∈ S.biUnion C := Finset.mem_biUnion.mpr ⟨p, hpS,
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, hp, Finset.mem_filter.mpr ⟨hqW, hq⟩⟩)⟩
  have hcov : W ⊆ S.biUnion C := by
    intro q hqW
    by_contra hq
    have hqS : q ∉ S := fun h => hq <| Finset.mem_biUnion.mpr ⟨q,h, Finset.mem_insert_self ..⟩
    have hqd {p : P} (hpS : p ∈ S) : Disjoint (foot p) (foot q) :=
      Finset.disjoint_left.mpr fun _ hp hq' => hq (hmem hpS hqW hp hq')
    have hg : good (insert q S) := by
      intro i hi j hj hij
      by_cases hiq : i = q
      · subst i
        exact (hqd ((Finset.mem_insert.mp hj).resolve_left hij.symm)).symm
      have hiS := (Finset.mem_insert.mp hi).resolve_left hiq
      by_cases hjq : j = q
      · subst j; exact hqd hiS
      exact hS hiS ((Finset.mem_insert.mp hj).resolve_left hjq) hij
    have hm' := hmax (insert q S) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr <| Finset.insert_subset hqW hSW, hg⟩)
    simp [Finset.card_insert_of_notMem hqS] at hm'
  refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le_card_mul _ _ _ fun p hp => ?_)
  calc (C p).card ≤ ((foot p).biUnion fun v => W.filter fun q => v ∈ foot q).card + 1 :=
       Finset.card_insert_le _ _
       _ ≤ (foot p).card * L + 1 := by
         gcongr; exact Finset.card_biUnion_le_card_mul _ _ _ (fun v _ => hL v)
       _ ≤ _ := by gcongr; exact hm p (hSW hp)

end Erdos571.PathPacking
