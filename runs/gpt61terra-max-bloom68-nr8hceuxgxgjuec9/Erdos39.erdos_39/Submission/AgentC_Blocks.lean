import Submission.AgentC_Semantics

/-!
# Pasting dense finite Sidon blocks

These lemmas are independent of the conjectured infinite dense-set statement.
A key observation is that a Sidon block has at most one ordered pair of
vertices with any prescribed positive difference. Consequently a finite
collection of forbidden differences can be removed by deleting at most one
vertex per difference.
-/

open Set

namespace AgentC

/-- All natural-number differences of the old block. -/
def oldDifferences (A : Finset ℕ) : Finset ℕ :=
  (A.product A).image (fun ab => ab.1 - ab.2)

lemma card_oldDifferences_le (A : Finset ℕ) : (oldDifferences A).card ≤ A.card ^ 2 := by
  calc
    (oldDifferences A).card ≤ (A.product A).card := Finset.card_image_le
    _ = A.card ^ 2 := by simp [Finset.card_product, pow_two]

lemma oldDifference_mem {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    a - b ∈ oldDifferences A := by
  exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- Delete the larger endpoint of each realized forbidden positive difference. -/
noncomputable def badVertices (D B : Finset ℕ) : Finset ℕ := by
  classical
  exact B.filter fun x => ∃ y ∈ B, y < x ∧ x - y ∈ D

noncomputable def goodBlock (A B : Finset ℕ) : Finset ℕ := B \ badVertices (oldDifferences A) B

/-- A positive difference in a Sidon set determines both endpoints. -/
lemma positive_difference_unique {B : Set ℕ} (hB : IsSidon B) {x y z w : ℕ}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (hw : w ∈ B)
    (hyx : y < x) (hwz : w < z) (h : x - y = z - w) : x = z ∧ y = w := by
  have hh := (sidon_iff_difference_unique B).1 hB x hx y hy z hz w hw (by omega) (by omega)
  exact ⟨hh.1, hh.2.symm⟩

/-- Filtering removes at most one vertex for each forbidden difference. -/
lemma badVertices_card_le (D B : Finset ℕ) (hB : IsSidon (B : Set ℕ)) :
    (badVertices D B).card ≤ D.card := by
  classical
  let Bad := badVertices D B
  have hex (x : Bad) : ∃ y ∈ B, y < x.1 ∧ x.1 - y ∈ D := by
    exact (Finset.mem_filter.mp x.2).2
  let w : Bad → ℕ := fun x => Classical.choose (hex x)
  have hw (x : Bad) : w x ∈ B ∧ w x < x.1 ∧ x.1 - w x ∈ D :=
    Classical.choose_spec (hex x)
  let f : Bad → D := fun x => ⟨x.1 - w x, (hw x).2.2⟩
  have hf : Function.Injective f := by
    intro x z h
    apply Subtype.ext
    have hdiff : x.1 - w x = z.1 - w z := congrArg Subtype.val h
    have hxB : x.1 ∈ B := (Finset.mem_filter.mp x.2).1
    have hzB : z.1 ∈ B := (Finset.mem_filter.mp z.2).1
    exact (positive_difference_unique hB hxB (hw x).1 hzB (hw z).1
      (hw x).2.1 (hw z).2.1 hdiff).1
  have hh := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe] using hh

lemma goodBlock_subset (A B : Finset ℕ) : goodBlock A B ⊆ B := Finset.sdiff_subset

lemma goodBlock_isSidon (A B : Finset ℕ) (hB : IsSidon (B : Set ℕ)) :
    IsSidon (goodBlock A B : Set ℕ) :=
  Set.IsSidon.subset hB (goodBlock_subset A B)

lemma goodBlock_card (A B : Finset ℕ) (hB : IsSidon (B : Set ℕ)) :
    B.card ≤ (goodBlock A B).card + A.card ^ 2 := by
  have hbsub : badVertices (oldDifferences A) B ⊆ B := Finset.filter_subset _ _
  have hbad := badVertices_card_le (oldDifferences A) B hB
  have hd := card_oldDifferences_le A
  have hc := Finset.card_sdiff_add_card_eq_card hbsub
  dsimp only [goodBlock]
  omega

lemma goodBlock_diff_not_old {A B : Finset ℕ} {u v : ℕ}
    (hu : u ∈ goodBlock A B) (hv : v ∈ goodBlock A B) (hvu : v < u) :
    u - v ∉ oldDifferences A := by
  classical
  intro hd
  have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
  have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
  have hbad : u ∈ badVertices (oldDifferences A) B := by
    exact Finset.mem_filter.mpr ⟨huB, v, hvB, hvu, hd⟩
  exact (Finset.mem_sdiff.mp hu).2 hbad

/-- Mixed-sum collisions are forced to be the trivial ones after the deletions. -/
lemma goodBlock_mixed_unique {A B : Finset ℕ} {u v a b : ℕ}
    (hu : u ∈ goodBlock A B) (hv : v ∈ goodBlock A B)
    (ha : a ∈ A) (hb : b ∈ A) (heq : u + a = v + b) : u = v ∧ a = b := by
  by_cases huv : u = v
  · exact ⟨huv, by omega⟩
  · rcases Nat.lt_or_gt_of_ne huv with huv' | huv'
    · have hdiff : v - u = a - b := by omega
      have hd : v - u ∈ oldDifferences A := by rw [hdiff]; exact oldDifference_mem ha hb
      exact ((goodBlock_diff_not_old hv hu huv') hd).elim
    · have hdiff : u - v = b - a := by omega
      have hd : u - v ∈ oldDifferences A := by rw [hdiff]; exact oldDifference_mem hb ha
      exact ((goodBlock_diff_not_old hu hv huv') hd).elim

/-- Separated blocks with disjoint nonzero differences have a Sidon union.
The strong separation prevents sums with different numbers of new elements
from colliding; the mixed-uniqueness hypothesis treats the remaining case. -/
lemma sidon_union_separated {A B : Set ℕ} (hA : IsSidon A) (hB : IsSidon B)
    {M t L : ℕ} (hsep : 2 * M + L < t)
    (hAbound : ∀ a ∈ A, a ≤ M)
    (hBbound : ∀ b ∈ B, t ≤ b ∧ b ≤ t + L)
    (hmix : ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ B, ∀ y ∈ B,
      a + x = b + y → a = b ∧ x = y) : IsSidon (A ∪ B) := by
  intro a ha b hb c hc d hd heq
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  all_goals first | exact hA a ha b hb c hc d hd heq | exact hB a ha b hb c hc d hd heq | skip
  all_goals first
    | have h := hmix a ha b hb c hc d hd (by omega)
      omega
    | have h := hmix a ha d hd c hc b hb (by omega)
      omega
    | have h := hmix c hc b hb a ha d hd (by omega)
      omega
    | have h := hmix c hc d hd a ha b hb (by omega)
      omega
    | skip
  all_goals first | have ha' := hAbound a ha | have ha' := hBbound a ha
  all_goals first | have hb' := hAbound b hb | have hb' := hBbound b hb
  all_goals first | have hc' := hAbound c hc | have hc' := hBbound c hc
  all_goals first | have hd' := hAbound d hd | have hd' := hBbound d hd
  all_goals omega


/-- Shift the compatible part of a block without changing its size. -/
noncomputable def shiftedGood (A B : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (goodBlock A B).image (fun x => t + x)

lemma shiftedGood_card (A B : Finset ℕ) (t : ℕ) :
    (shiftedGood A B t).card = (goodBlock A B).card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact Nat.add_left_cancel h

lemma shiftedGood_isSidon (A B : Finset ℕ) (t : ℕ) (hB : IsSidon (B : Set ℕ)) :
    IsSidon (shiftedGood A B t : Set ℕ) := by
  intro a ha b hb c hc d hd heq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
  have h := goodBlock_isSidon A B hB x hx y hy z hz w hw (by omega)
  rcases h with h | h
  · left; omega
  · right; omega

lemma shiftedGood_mixed_unique {A B : Finset ℕ} {t : ℕ} {a b x y : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hx : x ∈ shiftedGood A B t)
    (hy : y ∈ shiftedGood A B t) (heq : a + x = b + y) : a = b ∧ x = y := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  have h := goodBlock_mixed_unique hu hv ha hb (by omega)
  omega

/-- Any finite Sidon set can be extended with a nearly full copy of any
other finite Sidon set. The cost in the new cardinality is at most `|A|²`. -/
theorem finite_sidon_extension (A B : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (hB : IsSidon (B : Set ℕ)) {M L : ℕ}
    (hAinterval : A ⊆ Finset.Icc 1 M) (hBbound : ∀ b ∈ B, b ≤ L) :
    ∃ C : Finset ℕ, A ⊆ C ∧ IsSidon (C : Set ℕ) ∧
      C ⊆ Finset.Icc 1 (2 * M + 2 * L + 1) ∧
      B.card ≤ C.card + A.card ^ 2 ∧
      ∀ x ∈ C, x ∈ A ∨ 2 * M + L + 1 ≤ x := by
  let t := 2 * M + L + 1
  let T := shiftedGood A B t
  let C := A ∪ T
  have hAbound : ∀ a ∈ (A : Set ℕ), a ≤ M := by
    intro a ha
    exact (Finset.mem_Icc.mp (hAinterval ha)).2
  have hTbound : ∀ b ∈ (T : Set ℕ), t ≤ b ∧ b ≤ t + L := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have hvB : v ∈ B := goodBlock_subset A B hv
    have := hBbound v hvB
    omega
  have hmix : ∀ a ∈ (A : Set ℕ), ∀ b ∈ (A : Set ℕ), ∀ x ∈ (T : Set ℕ),
      ∀ y ∈ (T : Set ℕ), a + x = b + y → a = b ∧ x = y := by
    intro a ha b hb x hx y hy heq
    exact shiftedGood_mixed_unique ha hb hx hy heq
  have hs : IsSidon ((A : Set ℕ) ∪ (T : Set ℕ)) :=
    sidon_union_separated hA (shiftedGood_isSidon A B t hB) (by dsimp [t]; omega)
      hAbound hTbound hmix
  have hCcard : (goodBlock A B).card ≤ C.card := by
    have hh : T.card ≤ C.card := Finset.card_le_card Finset.subset_union_right
    rw [shiftedGood_card] at hh
    exact hh
  refine ⟨C, Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
  · change IsSidon (((A ∪ T : Finset ℕ) : Set ℕ))
    simpa only [Finset.coe_union] using hs
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hh := Finset.mem_Icc.mp (hAinterval hx)
      apply Finset.mem_Icc.mpr
      omega
    · have hh := hTbound x hx
      apply Finset.mem_Icc.mpr
      dsimp [t] at hh
      omega
  · have hh := goodBlock_card A B hB
    omega
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (hTbound x hx).1

end AgentC
