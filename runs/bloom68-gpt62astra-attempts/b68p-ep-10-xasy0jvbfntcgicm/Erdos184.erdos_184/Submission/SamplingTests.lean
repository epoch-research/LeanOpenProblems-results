import Submission.Core
import Submission.SamplingHalf

/-! Counting the tests before drawing a fair half. A candidate with an anchor
list of size `t` costs at most `1+|B|` tests. We can choose which color to call
returns *after* balancing all tests, so even a singleton mark set causes no
loss in probability. -/

open Finset
open scoped Classical
namespace EGSolve.Sampling
variable {V : Type*}

/-- One-sided balance, only imposed on large sets. -/
def Passes (m : ℕ) (R S : Finset V) : Prop := m ≤ S.card → S.card ≤ 3*(S ∩ R).card

theorem balanced_marks {B M : Finset V} (hm : M ⊆ B) (F : Finset (Finset V)) (l : ℕ)
    (hsub : ∀ S ∈ F, S ⊆ B) (hc : 2*F.card < 2^l) :
    ∃ R ⊆ B, M.card ≤ 2*(M \ R).card ∧ ∀ S ∈ F, Passes (16*l) R S := by
  classical
  obtain ⟨R,hr,h⟩ := exists_balanced F l hsub hc
  by_cases hm' : M.card ≤ 2*(M \ R).card
  · exact ⟨R,hr,hm',fun S hs hS => (h S hs hS).1⟩
  refine ⟨B \ R,sdiff_subset,?_,?_⟩
  · have he : M \ (B \ R) = M ∩ R := by
      ext x; simp only [mem_sdiff,mem_inter]; specialize @hm x; tauto
    rw [he]; have := card_sdiff_add_card_inter M R; omega
  · intro S hs hlarge
    have he : S ∩ (B \ R) = S \ R := by
      ext x; simp only [mem_inter,mem_sdiff]; have := @hsub S hs x; tauto
    rw [he]; exact (h S hs hlarge).2

/-- A base-two logarithmic budget (including room for both colors). -/
def testBits (q : ℕ) := 4*q + 1 + q*(4*q) + (q+1) + 3

noncomputable def smallSets (B : Finset V) (t : ℕ) : Finset (Finset V) :=
  (range (t+1)).biUnion fun i => B.powersetCard i

private theorem mem_smallSets {A B : Finset V} {t : ℕ} (h : A ⊆ B) (hc : A.card ≤ t) :
    A ∈ smallSets B t := mem_biUnion.mpr ⟨A.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨h,rfl⟩⟩

private theorem count_smallSets {B : Finset V} (t q : ℕ) (hb : B.card ≤ 2^q) :
    (smallSets B t).card ≤ 2^(t+1+q*t) := by
  classical
  unfold smallSets
  calc _ ≤ (range (t+1)).card * (2^q)^t := card_biUnion_le_card_mul _ _ _ fun i hi => by
          rw [card_powersetCard]
          exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left hb _).trans
            (pow_right_mono₀ (Nat.two_pow_pos q) (by have := mem_range.mp hi; omega)))
       _ ≤ 2^(t+1) * (2^q)^t := by rw [card_range]; gcongr; exact (Nat.lt_two_pow_self).le
       _ = _ := by rw [← pow_mul, ← pow_add]

/-- Predetermine the tests; in particular, the cut witnesses in `C,L` must
be chosen before the sample. -/
theorem test_family (B : Finset V) (q : ℕ) (hB : B.card ≤ 2^q)
    (N : V → Finset V) (C : Finset V → Finset V) (L : Finset V → V → Finset V)
    (hN : ∀ v ∈ B, N v ⊆ B) (hC : ∀ A, C A ⊆ B) (hL : ∀ A, ∀ v ∈ B, L A v ⊆ B) :
    ∃ F : Finset (Finset V), (∀ S ∈ F, S ⊆ B) ∧ 2*F.card < 2^(testBits q) ∧
      (∀ x ∈ B, N x ∈ F) ∧ (∀ x ∈ B, ∀ y ∈ B, N x ∩ N y ∈ F) ∧
      ∀ A ⊆ B, A.card ≤ 4*q → C A ∈ F ∧ ∀ v ∈ B, L A v ∈ F := by
  classical
  let P := (B ×ˢ B).image fun ⟨x,y⟩ => N x ∩ N y
  let tests := fun A => insert (C A) (B.image (L A))
  let U := (smallSets B (4*q)).biUnion tests
  let F := ((B.image N) ∪ P) ∪ U
  have ht A : (tests A).card ≤ 2^(q+1) := calc
    _ ≤ (B.image (L A)).card + 1 := card_insert_le ..
    _ ≤ 2^q + 1 := by gcongr; exact card_image_le.trans hB
    _ ≤ 2^(q+1) := by rw [pow_succ]; have := Nat.two_pow_pos q; omega
  let e := 4*q+1+q*(4*q)+(q+1)
  have hu : U.card ≤ 2^e := calc
    _ ≤ (smallSets B (4*q)).card * 2^(q+1) := card_biUnion_le_card_mul _ _ _ fun A _ => ht A
    _ ≤ 2^(4*q+1+q*(4*q)) * 2^(q+1) := by gcongr; exact count_smallSets _ _ hB
    _ = _ := (pow_add ..).symm
  have hp : P.card ≤ 2^e := calc
    _ ≤ (B ×ˢ B).card := card_image_le
    _ ≤ 2^q * 2^q := by rw [card_product]; gcongr
    _ = 2^(q+q) := (pow_add ..).symm
    _ ≤ _ := by apply Nat.pow_le_pow_right (by decide); dsimp [e]; omega
  have hn : (B.image N).card ≤ 2^e := card_image_le.trans (hB.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)))
  have hc : 2*F.card < 2^(testBits q) := by
    have h₁ := card_union_le (B.image N) P
    have h₂ := card_union_le ((B.image N) ∪ P) U
    change 2*(_ ∪ U).card < 2^(e+3)
    rw [pow_add]; change 2*((B.image N ∪ P) ∪ U).card < 2^e*8
    have := Nat.two_pow_pos e; omega
  have hs : ∀ S ∈ F, S ⊆ B := by
    intro S hS
    rcases mem_union.mp hS with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact hN v hv
      · obtain ⟨⟨v,w⟩,hvw,rfl⟩ := mem_image.mp h
        exact inter_subset_left.trans (hN v (mem_product.mp hvw).1)
    · obtain ⟨A,_,hT⟩ := mem_biUnion.mp h
      rcases mem_insert.mp hT with rfl | h
      · exact hC _
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp h; exact hL _ v hv
  refine ⟨F,hs,hc,fun x hx => mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hx)),
    fun x hx y hy => mem_union_left _ (mem_union_right _ ?_),?_⟩
  · exact mem_image_of_mem (fun p : V × V => N p.1 ∩ N p.2) (show (x,y) ∈ B ×ˢ B from mem_product.mpr ⟨hx,hy⟩)
  · intro A hA ha
    have hT {S} (hs : S ∈ tests A) : S ∈ F := mem_union_right _ (mem_biUnion.mpr ⟨A,mem_smallSets hA ha,hs⟩)
    exact ⟨hT (mem_insert_self ..),fun v hv => hT (mem_insert_of_mem (mem_image_of_mem _ hv))⟩

end EGSolve.Sampling
