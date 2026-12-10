import Submission.WireAtomSupply
import Submission.WireCheapLoads

/-!
# Original atom loads on the two shores of a supplied rectangle

`tagged_smallX` and `tagged_smallY` are for the tagged conflict net. `smallX` and
`smallY` test the ordinary vertices of the *opposite* endpoint, in the same
untrimmed atom fiber. Erasing tags is injective since the two shores are disjoint;
vertices outside both shores have zero load. No factor of two is lost.
-/

namespace Erdos713.WireAtomSetup
open Finset StarAtom StarBip WireRect WireCheap BinUse
open scoped Classical

section Labels
variable {V : Type*} {A B : Finset V}

/-- Forget the tag but not the underlying ordinary host vertex. -/
def forgetTag (hAB : Disjoint A B) : (↥A ⊕ ↥B) ↪ V :=
  ⟨Sum.elim Subtype.val Subtype.val, Sum.elim_injective.mpr
    ⟨Subtype.val_injective, Subtype.val_injective,
      fun a b => disjoint_iff_ne.mp hAB a a.property b b.property⟩⟩

theorem map_stateX (hAB : Disjoint A B) (x : State (↥A) (↥B) 4) :
    (stateX x).map (forgetTag hAB) = ordinaryLabels x := by
  ext z
  simp only [mem_map, ordinaryLabels, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨a | b, ha, rfl⟩
    · exact Or.inl (congrArg Subtype.val ((inl_mem_stateX ..).mp ha)).symm
    · obtain ⟨i, hi⟩ := (inr_mem_stateX ..).mp ha
      exact Or.inr ⟨i, congrArg Subtype.val hi⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨.inl x.1, (inl_mem_stateX ..).mpr rfl, rfl⟩
    · exact ⟨.inr (x.2 i), (inr_mem_stateX ..).mpr ⟨i, rfl⟩, rfl⟩

theorem map_stateY (hAB : Disjoint A B) (y : State (↥B) (↥A) 4) :
    (stateY y).map (forgetTag hAB) = ordinaryLabels y := by
  ext z
  simp only [mem_map, ordinaryLabels, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨a | b, ha, rfl⟩
    · obtain ⟨i, hi⟩ := (inl_mem_stateY ..).mp ha
      exact Or.inr ⟨i, congrArg Subtype.val hi⟩
    · exact Or.inl (congrArg Subtype.val ((inr_mem_stateY ..).mp ha)).symm
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨.inr y.1, (inr_mem_stateY ..).mpr rfl, rfl⟩
    · exact ⟨.inl (y.2 i), (inl_mem_stateY ..).mpr ⟨i, rfl⟩, rfl⟩

/-- Transport the original filter under injective relabeling. No surjectivity,
nonempty alphabet, or bound on the number of labels is required. -/
theorem smallLoads_map {M X J : Type*} [DecidableEq X] [Fintype X]
    {E : Finset M} {f : M → X} (label : M → Finset J) (ι : J ↪ V)
    {δ r : ℝ} (hr : 0 ≤ r) (h : SmallLoads E f (fun m j => j ∈ label m) δ r) :
    SmallLoads E f (fun m z => z ∈ (label m).map ι) δ r := by
  intro x hx htrim v
  by_cases hv : ∃ j, ι j = v
  · obtain ⟨j, rfl⟩ := hv
    simpa only [incoming, mem_map'] using h x hx htrim j
  · have none (m : M) : v ∉ (label m).map ι := fun hm =>
      let ⟨j, _, hj⟩ := mem_map.mp hm; hv ⟨j, hj⟩
    simpa only [incoming, none, and_false, filter_false, card_empty, Nat.cast_zero] using
      mul_nonneg (Nat.cast_nonneg (degree E f x)) hr
end Labels

variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    {C : Supply G A B 131072} {S : Links (↥A) (↥B)}

private theorem Q_affords (C : Supply G A B 131072) : 4 / (1/64 : ℝ) ≤ C.Q :=
  (show (4 : ℝ) / (1/64) ≤ 131072 by norm_num).trans C.Qge

/-- Fix the actual supported left state and count tagged right-endpoint hits. -/
theorem tagged_smallX [DecidableEq (Left S)] (h : C.AtomBounds S) :
    SmallLoads univ (bip S).left (fun m z => z ∈ vy S ((bip S).right m))
      (1/64) ((n : ℝ)^(-(0.01 : ℝ))) := by
  apply SupplyLoads.smallX C _ _ (by norm_num) (Q_affords C)
    (by simpa only [card_univ] using h.mass) h.sizeX
  intro x _ z
  have hd : degree univ (bip S).left x = degX S x := card_eq_degX S x
  rw [hd]
  apply SupplyLoads.le_rawCap_of_nat_max (SupplyLoads.flexCut_gt_three C).le
    (Nat.floor_le C.r0) (Nat.floor_le C.F.pos.2.2.1.le)
  have he : incoming univ (bip S).left (fun m l => l ∈ vy S ((bip S).right m)) x z =
      hitX S x z := by
    apply congrArg Finset.card
    ext m
    simp only [mem_filter, mem_univ, true_and]
  exact he.trans_le (h.rawX x z)

/-- Fix the supported right state. The rank is `s` and the maximum degree is `dy`. -/
theorem tagged_smallY [DecidableEq (Right S)] (h : C.AtomBounds S) :
    SmallLoads univ (bip S).right (fun m z => z ∈ vx S ((bip S).left m))
      (1/64) ((n : ℝ)^(-(0.01 : ℝ))) := by
  apply SupplyLoads.smallY C _ _ (by norm_num) (Q_affords C)
    (by simpa only [card_univ] using h.mass) h.sizeY
  intro y _ z
  have hd : degree univ (bip S).right y = degY S y := card_eq_degY S y
  rw [hd]
  apply SupplyLoads.le_rawCap_of_nat_max (SupplyLoads.flexCut_gt_three C).le
    (Nat.floor_le C.s0) (Nat.floor_le C.F.pos.2.2.2.1.le)
  have he : incoming univ (bip S).right (fun m l => l ∈ vx S ((bip S).left m)) y z =
      hitY S y z := by
    apply congrArg Finset.card
    ext m
    simp only [mem_filter, mem_univ, true_and]
  exact he.trans_le (h.rawY y z)

/-- The same left-fiber estimate for *all* ordinary labels `z : Fin n`. -/
theorem smallX [DecidableEq (Left S)] (h : C.AtomBounds S) :
    SmallLoads univ (bip S).left (fun m z => z ∈ ordinaryLabels ((bip S).right m).val)
      (1/64) ((n : ℝ)^(-(0.01 : ℝ))) := by
  simpa only [vy, map_stateY] using smallLoads_map (fun m => vy S ((bip S).right m))
    (forgetTag C.disj) (Real.rpow_nonneg (Nat.cast_nonneg n) _) (tagged_smallX h)

/-- The right-fiber estimate, testing the ordinary labels of the left endpoint. -/
theorem smallY [DecidableEq (Right S)] (h : C.AtomBounds S) :
    SmallLoads univ (bip S).right (fun m z => z ∈ ordinaryLabels ((bip S).left m).val)
      (1/64) ((n : ℝ)^(-(0.01 : ℝ))) := by
  simpa only [vx, map_stateX] using smallLoads_map (fun m => vx S ((bip S).left m))
    (forgetTag C.disj) (Real.rpow_nonneg (Nat.cast_nonneg n) _) (tagged_smallY h)

/-- All conclusions concern a single selected sublink. Inclusion in `lowLinks`
alone would not give the mass or the degree splits used in the load proof. -/
theorem exists_setup (C : Supply G A B 131072) :
    ∃ S ≤ lowLinks G.Adj A B C.s C.r, C.AtomBounds S ∧
      SmallLoads univ (bip S).left (fun m z => z ∈ ordinaryLabels ((bip S).right m).val)
        (1/64) ((n : ℝ)^(-(0.01 : ℝ))) ∧
      SmallLoads univ (bip S).right (fun m z => z ∈ ordinaryLabels ((bip S).left m).val)
        (1/64) ((n : ℝ)^(-(0.01 : ℝ))) := by
  obtain ⟨S, h⟩ := C.exists_atom_sublink le_rfl
  exact ⟨S, h.sub, h, smallX h, smallY h⟩

end Erdos713.WireAtomSetup
