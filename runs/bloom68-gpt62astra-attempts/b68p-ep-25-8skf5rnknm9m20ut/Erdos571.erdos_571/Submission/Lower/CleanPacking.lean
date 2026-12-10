import Submission.Lower.ScalarPools

namespace BCResearch
open Finset Function
noncomputable section

/-- Number of testing copies, independent of the eventual forbidden power. -/
def tests (a b r : ℕ) := b*r + a + 2

/-- For the bipartite coloring on two copies of `E^b`, no color supports an arbitrarily
    large clean packing. `root` and `inside i` are scalar pools; `edges i` is the set of
    left/right-ordered edge vectors in copy `i`. Use one fixed unrooted vertex per copy
    as the distinguished tagged vector `pt i`. The constant `t` *bounds* the packing, so
    the forbidden clean power has size `t+1`. -/
theorem clean_packing_bound (K : Type) [Field K] (a b r : ℕ) :
    ∃ t q₀ : ℕ, ∀ (E : Type) [Field E] [Algebra K E] [Fintype E],
      q₀ < Fintype.card E → ∃ c : Fin a × Monomials (Fin b ⊕ Fin b) (tests a b r * b - 1) → E,
        ∀ (k : ℕ) (root : Finset E) (inside : Fin k → Finset E)
          (edges : Fin k → Finset ((Fin b ⊕ Fin b) → E)) (pt : Fin k → Bool × (Fin b → E))
          (w : Fin a → E), root.card ≤ b*r → (∀ i, (inside i).card ≤ b*a) →
          (∀ i, (edges i).card = b) → (Pairwise fun i j ↦ Disjoint (edges i) (edges j)) →
          Injective pt → (∀ i j, (pt i).2 j ∈ inside i) →
          (∀ i e, e ∈ edges i → ((∀ j, e j ∈ root ∨ e j ∈ inside i) ∧ color c e = w)) → k ≤ t := by
  classical
  let s := tests a b r
  obtain ⟨D, q₀, good⟩ := scalar_pool_certificate K (Fin b ⊕ Fin b) (Fin a)
    (b*r+s*(b*a)) (s*b) s
  refine ⟨2*D^b, q₀, ?_⟩
  intro E _ _ _ hq
  obtain ⟨c, hc⟩ := good E hq
  refine ⟨c, ?_⟩
  intro k root inside edges pt w hr hI hB hdis hpt hmem hedge
  let A (j : Fin b) := univ.image fun i ↦ (pt i).2 j
  have hA (j : Fin b) : (A j).card ≤ D := by
    apply hc
    intro z hz
    have pick (l : Fin s) : ∃ i, (pt i).2 j = z l := (mem_image.mp (hz l)).imp (fun _ h ↦ h.2)
    choose f hf using pick
    let U := univ.image f
    let X := root ∪ U.biUnion inside
    let B := U.biUnion edges
    have hU : U.card ≤ s := card_image_le.trans (by simp)
    have hX : X.card ≤ b*r + U.card * (b*a) :=
      (card_union_le _ _).trans (add_le_add hr (card_biUnion_le.trans (calc
        ∑ i ∈ U, (inside i).card ≤ ∑ _i ∈ U, b*a := sum_le_sum (fun i _ ↦ hI i)
        _ = _ := by simp)))
    have hBeq : B.card = U.card * b := by
      rw [show B = U.biUnion edges from rfl, card_biUnion (fun _ _ _ _ h ↦ hdis h)]
      simp [hB]
    refine ⟨X, B, w, hX.trans (by gcongr), hBeq.le.trans (by gcongr), ?_, ?_, ?_⟩
    · rw [hBeq, Fintype.card_fin]
      calc
        _ ≤ b*r + U.card*(b*a) + a + 1 := by omega
        _ < a*(U.card*b)+s := by dsimp [s, tests]; ring_nf; omega
    · intro l
      rw [← hf l]; exact mem_union_right _ (mem_biUnion.mpr ⟨f l, mem_image_of_mem _ (mem_univ l), hmem _ _⟩)
    · intro e he; obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
      obtain ⟨hm, col⟩ := hedge i e hei
      refine ⟨fun l ↦ ?_, col⟩
      rcases hm l with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, h⟩)
  let prog (i : Fin k) : Bool × (∀ j : Fin b, A j) :=
    ((pt i).1, fun j ↦ ⟨(pt i).2 j, mem_image_of_mem _ (mem_univ i)⟩)
  have hp : Injective prog := by
    intro i j hij
    apply hpt; refine Prod.ext ?_ ?_
    · exact congrArg (fun z : Bool × (∀ j : Fin b, A j) ↦ z.1) hij
    · funext l; exact congrArg (fun z : Bool × (∀ j : Fin b, A j) ↦ (z.2 l).1) hij
  have hlo := Fintype.card_le_of_injective prog hp
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
    Fintype.card_coe] at hlo
  apply hlo.trans; gcongr
  calc
    ∏ j, (A j).card ≤ ∏ _j : Fin b, D := prod_le_prod' fun j _ ↦ hA j
    _ = _ := by simp

#print axioms clean_packing_bound
end
end BCResearch
