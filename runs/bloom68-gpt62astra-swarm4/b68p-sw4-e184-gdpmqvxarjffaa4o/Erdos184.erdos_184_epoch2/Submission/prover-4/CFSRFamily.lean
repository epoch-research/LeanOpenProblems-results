import Submission.CFSRLayers

/-! # Sampling all routing neighborhoods at once -/

namespace EG.CFS.RoutingProof

variable {V : Type*} [DecidableEq V]

/-- One extra internal vertex is allowed to move from a terminal into the sample
before using the full sequence of layers. -/
theorem length_budget {r : ℕ} (hr : 4 ≤ r) : (r^5+1) + 1 ≤ r^6 := by
  have hpos : 0 < r^5 := Nat.pow_pos (by omega)
  calc
    (r^5+1)+1 ≤ 4 * r^5 := by omega
    _ ≤ r * r^5 := Nat.mul_le_mul_right _ hr
    _ = r^6 := (pow_succ' r 5).symm

set_option exponentiation.threshold 400 in
/-- The sample simultaneously hits every full neighborhood and every large
neighborhood into an earlier layer. Only roots in `X` and times `< K` are needed. -/
theorem sample_layers {E : Finset (Sym2 V)} {X : Finset V} {r K : ℕ} (hr : 4 ≤ r)
    (hK : K ≤ r^100) (hn : X.card ≤ r^100)
    (hd : ∀ z ∈ X, r^98 ≤ (nbr E z X).card) (hsamp : Sampler V r) :
    ∃ B ⊆ X, B.card ≤ r^95 ∧
      (∀ z ∈ X, r^81 ≤ (nbr E z X ∩ B).card) ∧
      ∀ root ∈ X, ∀ k < K, ∀ z ∈ X, r^93 ≤ (nbr E z (layer E X (r^93) root k)).card →
        r^81 ≤ (nbr E z (layer E X (r^93) root k) ∩ B).card := by
  classical
  have hrpos : 0 < r := by omega
  let S₀ := X.biUnion (fun root ↦ (Finset.range K).image (layer E X (r^93) root))
  let S := insert X S₀
  let A₀ := S.biUnion (fun T ↦ X.image (fun z ↦ nbr E z T))
  let A := A₀.filter (fun U ↦ r^93 ≤ U.card)
  have hS₀ : S₀.card ≤ r^200 := calc
    S₀.card ≤ X.card * K := Finset.card_biUnion_le_card_mul _ _ _ fun _ _ ↦
      Finset.card_image_le.trans_eq (Finset.card_range K)
    _ ≤ r^100 * r^100 := Nat.mul_le_mul hn hK
    _ = r^200 := (pow_add r 100 100).symm
  have hS : S.card ≤ r^201 := calc
    S.card ≤ S₀.card+1 := Finset.card_insert_le _ _
    _ ≤ 2 * r^200 := by have := Nat.pow_pos (n := 200) hrpos; omega
    _ ≤ r * r^200 := Nat.mul_le_mul_right _ (by omega)
    _ = r^201 := (pow_succ' r 200).symm
  have hA : A.card ≤ r^301 := calc
    A.card ≤ A₀.card := Finset.card_filter_le _ _
    _ ≤ S.card * X.card := Finset.card_biUnion_le_card_mul _ _ _ fun _ _ ↦ Finset.card_image_le
    _ ≤ r^201 * r^100 := Nat.mul_le_mul hS hn
    _ = r^301 := (pow_add r 201 100).symm
  have hTsub (T : Finset V) (hT : T ∈ S) : T ⊆ X := by
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact Finset.Subset.refl _
    obtain ⟨root, _, hT⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hT
    exact layer_sub _ _ _ _ _
  have hU (U : Finset V) (hU : U ∈ A) : U ⊆ X ∧ r^93 ≤ U.card := by
    obtain ⟨hU₀, hsize⟩ := Finset.mem_filter.mp hU
    obtain ⟨T, hT, hU₀⟩ := Finset.mem_biUnion.mp hU₀
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hU₀
    exact ⟨(nbr_sub _ _ _).trans (hTsub T hT), hsize⟩
  obtain ⟨B, hBX, hb, hhits⟩ := hsamp X A hn hA hU
  have meet (T : Finset V) (hT : T ∈ S) (z : V) (hz : z ∈ X) (hq : r^93 ≤ (nbr E z T).card) :
      r^81 ≤ (nbr E z T ∩ B).card := by
    apply hhits _ (Finset.mem_filter.mpr ⟨?_, hq⟩)
    exact Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  refine ⟨B, hBX, hb, ?_, ?_⟩
  · intro z hz
    exact meet X (Finset.mem_insert_self _ _) z hz ((Nat.pow_le_pow_right hrpos (by decide)).trans (hd z hz))
  · intro root hroot k hk z hz hq
    apply meet _ (Finset.mem_insert_of_mem ?_) z hz hq
    exact Finset.mem_biUnion.mpr ⟨root, hroot, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩

end EG.CFS.RoutingProof
