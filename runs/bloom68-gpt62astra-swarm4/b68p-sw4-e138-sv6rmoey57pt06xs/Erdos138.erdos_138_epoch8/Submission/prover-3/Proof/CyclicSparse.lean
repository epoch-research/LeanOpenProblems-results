import FormalConjecturesUtil

/-!
# Cyclic progressions with no monochromatic edge

A finite counting form of the symmetric local lemma, specialized below to uniformly
random two-colorings and the progressions in `ZMod p`. All counts are natural numbers.
-/

namespace Erdos138.PrimeSpectrum

open Finset

private noncomputable def avoiding {I Ω : Type*} [Fintype Ω] (B : I → Finset Ω) (S : Finset I) :
    Finset Ω := by
  classical exact univ.filter fun x => ∀ j ∈ S, x ∉ B j

private theorem mem_avoiding {I Ω : Type*} [Fintype Ω] {B : I → Finset Ω} {S : Finset I} {x : Ω} :
    x ∈ avoiding B S ↔ ∀ j ∈ S, x ∉ B j := by
  classical simp [avoiding]

/-- A finite counting local lemma. Even after avoiding events outside `D i`, the
fraction in `B i` is at most `1/M` (stated without division in `hfree`). It is then
at most `2/M` after avoiding *any* set of events, if `4 * #(D i) ≤ M`. -/
private theorem exists_avoiding_local {I Ω : Type*} [Fintype I] [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] (B : I → Finset Ω) (D : I → Finset I) (M : ℕ) (hM : 2 < M)
    (hD : ∀ i, 4 * (D i).card ≤ M)
    (hfree : ∀ i T, Disjoint T (D i) → M * (avoiding B T ∩ B i).card ≤ (avoiding B T).card) :
    ∃ x, ∀ i, x ∉ B i := by
  classical
  have cond (S : Finset I) : ∀ i, M * (avoiding B S ∩ B i).card ≤ 2 * (avoiding B S).card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro i
      let T := S \ D i
      let U := S ∩ D i
      have hTS : T ⊆ S := sdiff_subset
      have hsub : avoiding B S ⊆ avoiding B T := fun _ hx =>
        mem_avoiding.mpr fun j hj => mem_avoiding.mp hx j (hTS hj)
      suffices hr : (avoiding B T).card ≤ 2 * (avoiding B S).card from
        (Nat.mul_le_mul_left M (card_le_card (inter_subset_inter_right hsub))).trans
          ((hfree i T sdiff_disjoint).trans hr)
      by_cases h : T = S
      · rw [h]; omega
      have hlt : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, h⟩
      -- Outcomes lost when passing from T to S lie in a bad event indexed by U.
      have cover : avoiding B T ⊆ avoiding B S ∪ U.biUnion (fun j => avoiding B T ∩ B j) := by
        intro x hx
        by_cases hs : x ∈ avoiding B S
        · exact mem_union_left _ hs
        · obtain ⟨j, hj, hbad⟩ : ∃ j ∈ S, x ∈ B j := by
            by_contra! hall
            exact hs (mem_avoiding.mpr hall)
          have hjD : j ∈ D i := by
            by_contra hn
            exact mem_avoiding.mp hx j (mem_sdiff.mpr ⟨hj, hn⟩) hbad
          exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_inter.mpr ⟨hj, hjD⟩,
              mem_inter.mpr ⟨hx, hbad⟩⟩)
      have hc : (avoiding B T).card ≤ (avoiding B S).card + ∑ j ∈ U, (avoiding B T ∩ B j).card :=
        (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      have hs : M * (∑ j ∈ U, (avoiding B T ∩ B j).card) ≤ U.card * (2 * (avoiding B T).card) := calc
        _ = ∑ j ∈ U, M * (avoiding B T ∩ B j).card := mul_sum ..
        _ ≤ ∑ _j ∈ U, 2 * (avoiding B T).card := sum_le_sum fun j _ => ih T hlt j
        _ = _ := by simp
      have hU : 4 * U.card ≤ M :=
        (Nat.mul_le_mul_left 4 (card_le_card (inter_subset_right : U ⊆ D i))).trans (hD i)
      refine Nat.le_of_mul_le_mul_left (c := M) ?_ (by omega)
      nlinarith only [Nat.mul_le_mul_left M hc, hs, Nat.mul_le_mul_right (avoiding B T).card hU]
  have pos (S : Finset I) : (avoiding B S).Nonempty := by
    induction S using Finset.induction_on with
    | empty => exact ⟨Classical.choice inferInstance, mem_avoiding.mpr (by simp)⟩
    | insert i S _ ih =>
      by_contra h
      have heq : avoiding B S ∩ B i = avoiding B S := inter_eq_left.mpr (by
        intro x hx
        by_contra hi
        apply h
        refine ⟨x, mem_avoiding.mpr ?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact hi
        · exact mem_avoiding.mp hx j hj)
      have hh := cond S i
      rw [heq] at hh
      exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hM (card_pos.mpr ih))) hh
  obtain ⟨x,hx⟩ := pos univ
  exact ⟨x, fun i => mem_avoiding.mp hx i (mem_univ _)⟩

/-- A uniformly random two-coloring can avoid a prescribed binary mask on each
injectively enumerated `k`-edge if its list of potentially intersecting prescribed
events has size at most `2^k / 4` (including the event itself). -/
theorem exists_avoid_masks_of_sparse {I X : Type*} [Fintype I] [Fintype X] {k : ℕ}
    (e : I → Fin k → X) (c : I → Fin k → Fin 2) (D : I → Finset I)
    (he : ∀ i, Function.Injective (e i))
    (hover : ∀ i l a b, e i a = e l b → l ∈ D i)
    (hk : 2 < 2^k) (hD : ∀ i, 4 * (D i).card ≤ 2^k) :
    ∃ f : X → Fin 2, ∀ i, ¬ ∀ a, f (e i a) = c i a := by
  classical
  let B (i : I) := univ.filter fun f : X → Fin 2 => ∀ a, f (e i a) = c i a
  have memB (i : I) (f : X → Fin 2) : f ∈ B i ↔ ∀ a, f (e i a) = c i a := by simp [B]
  have hfree (i : I) (T : Finset I) (hd : Disjoint T (D i)) :
      2^k * (avoiding B T ∩ B i).card ≤ (avoiding B T).card := by
    -- Record k free bits by overwriting the edge with the known mask. No avoided event in T
    -- sees the change, and the old bits on the edge are known to equal c i.
    let splice (g : Fin k → Fin 2) (f : X → Fin 2) := Function.extend (e i) g f
    have onEdge g f a : splice g f (e i a) = g a := (he i).extend_apply g f a
    have offEdge g f {l} (hl : l ∈ T) b : splice g f (e l b) = f (e l b) := by
      apply Function.extend_apply'
      rintro ⟨a, ha⟩
      exact disjoint_left.mp hd hl (hover i l a b ha)
    let pack : (Fin k → Fin 2) × ↥(avoiding B T ∩ B i) → ↥(avoiding B T) := fun z =>
      ⟨splice z.1 z.2.val, mem_avoiding.mpr (by
        intro l hl hbad
        apply mem_avoiding.mp (mem_inter.mp z.2.prop).1 l hl
        apply (memB l _).mpr
        intro b
        rw [← offEdge z.1 z.2.val hl b]
        exact (memB l _).mp hbad b)⟩
    have inj : Function.Injective pack := by
      rintro ⟨g,f⟩ ⟨g',f'⟩ h
      have heq : splice g f.val = splice g' f'.val := congrArg Subtype.val h
      apply Prod.ext
      · funext a
        simpa only [onEdge] using congrFun heq (e i a)
      · apply Subtype.ext
        funext x
        by_cases hx : ∃ a, e i a = x
        · obtain ⟨a, rfl⟩ := hx
          exact ((memB i _).mp (mem_inter.mp f.prop).2 a).trans
            ((memB i _).mp (mem_inter.mp f'.prop).2 a).symm
        · simpa only [splice, Function.extend_apply' _ _ _ hx] using congrFun heq x
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      using Fintype.card_le_of_injective pack inj
  obtain ⟨f,hf⟩ := exists_avoiding_local B D (2^k) hk hD hfree
  exact ⟨f, fun i hi => hf i ((memB i f).mpr hi)⟩

end Erdos138.PrimeSpectrum
