import Submission.Labels
import Submission.Sparse

/-!
# Recoloring paths from approximate codes

For a code, pack disjoint neighborhoods of its labels. A path close to the
code visits every packed neighborhood, and spread forces the packing to be
large. For a balanced path we instead protect the two base color classes.
-/

namespace E138
open Finset

namespace Perturb

variable {D k : ℕ}

/-- All fine-coordinate perturbations of at most two units in the same coarse box. -/
private def around (z : Label D) : Finset (Label D) :=
  univ.image fun t : Fin 3 → Fin 5 => (z.1, fun j => z.2 j + (t j).val - 2)

private lemma mem_around {x z : Label D} : x ∈ around z ↔ Close 2 x z := by
  constructor
  · intro hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    refine ⟨rfl, fun j => ?_⟩
    have := (t j).isLt
    dsimp
    rw [abs_le]
    omega
  · intro h
    let t : Fin 3 → Fin 5 := fun j => ⟨(x.2 j - z.2 j + 2).toNat, by
      have := abs_le.mp (h.2 j)
      omega⟩
    refine mem_image.mpr ⟨t, mem_univ _, Prod.ext h.1.symm ?_⟩
    funext j
    have := abs_le.mp (h.2 j)
    dsimp [t]
    omega

private lemma card_around (z : Label D) : #(around z) ≤ 125 := by
  apply card_image_le.trans
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num

/-- A maximal disjoint subfamily meets every neighborhood of the code. -/
private lemma exists_packing (u : Fin k → Label D) :
    ∃ f ⊆ univ.image (fun i => around (u i)),
      (f : Set (Finset (Label D))).PairwiseDisjoint id ∧
      ∀ i, ∃ e ∈ f, ¬Disjoint (around (u i)) e := by
  classical
  let b := univ.image (fun i => around (u i))
  let C := b.powerset.filter fun g : Finset (Finset (Label D)) =>
    (g : Set (Finset (Label D))).PairwiseDisjoint id
  have hC : C.Nonempty := ⟨∅, by simp [C]⟩
  obtain ⟨f, hf, hmax⟩ := Finset.exists_maximal hC
  obtain ⟨hs, hd⟩ := mem_filter.mp hf
  have hsub := mem_powerset.mp hs
  refine ⟨f, hsub, hd, ?_⟩
  intro i
  by_contra! h
  have hin : insert (around (u i)) f ∈ C := by
    have hb : around (u i) ∈ b := mem_image_of_mem _ (mem_univ i)
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb hsub), ?_⟩
    rw [coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨hd, fun e he _ => h e he⟩
  have hi : around (u i) ∈ f := hmax hin (subset_insert _ _) (mem_insert_self _ _)
  have hx : u i ∈ around (u i) := mem_around.mpr (Close.refl _ _)
  exact disjoint_left.mp (h _ hi) hx hx

/-- Each packed neighborhood can meet those of at most two indices: both
corresponding path labels are within six units of its center. -/
private lemma packing_size {P u : Fin k → Label D} (hP : Spread P)
    (hu : ∀ i, Close 2 (P i) (u i)) {f : Finset (Finset (Label D))}
    (hs : f ⊆ univ.image (fun i => around (u i)))
    (hcover : ∀ i, ∃ e ∈ f, ¬Disjoint (around (u i)) e) : k / 2 ≤ #f := by
  let I (e : Finset (Label D)) := univ.filter fun i => ¬Disjoint (around (u i)) e
  have hsub : univ ⊆ f.biUnion I := by
    intro i _
    obtain ⟨e, he, hi⟩ := hcover i
    exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  have hI : ∀ e ∈ f, #(I e) ≤ 2 := by
    intro e he
    obtain ⟨j, _, rfl⟩ := mem_image.mp (hs he)
    apply hP (u j)
    intro i hi
    obtain ⟨x, hxi, hxj⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
    exact (((hu i).trans (mem_around.mp hxi).symm).trans (mem_around.mp hxj)).mono (by norm_num)
  apply Nat.div_le_of_le_mul
  simpa only [card_univ, Fintype.card_fin, mul_comm] using
    (card_le_card hsub).trans (card_biUnion_le_card_mul f I 2 hI)

/-- Keep one packing per code, discarding small packings. Any spread path
approximated by a code visits every edge of its packing, which is retained. -/
private lemma code_packings (codes : Finset (Fin k → Label D)) :
    ∃ F : Finset (Finset (Finset (Label D))), #F ≤ #codes ∧
      (∀ f ∈ F, k / 2 ≤ #f ∧ (∀ e ∈ f, #e ≤ 125) ∧
        (f : Set (Finset (Label D))).PairwiseDisjoint id) ∧
      ∀ u ∈ codes, ∀ P : Fin k → Label D, Spread P → (∀ i, Close 2 (P i) (u i)) →
        ∃ f ∈ F, ∀ e ∈ f, ∃ i, P i ∈ e := by
  choose f hsub hd hcover using exists_packing (D := D) (k := k)
  let F := {g ∈ codes.image f | k / 2 ≤ #g}
  refine ⟨F, (card_filter_le _ _).trans card_image_le, ?_, ?_⟩
  · intro g hg
    obtain ⟨hm, hl⟩ := mem_filter.mp hg
    obtain ⟨u, _, rfl⟩ := mem_image.mp hm
    refine ⟨hl, ?_, hd u⟩
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hsub u he)
    exact card_around _
  · intro u hu P hP hclose
    have hsize := packing_size hP hclose (hsub u) (hcover u)
    refine ⟨f u, mem_filter.mpr ⟨mem_image_of_mem f hu, hsize⟩, ?_⟩
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hsub u he)
    exact ⟨i, mem_around.mpr (hclose i)⟩

/-- Protect the labels in each sufficiently frequent base color class.
Passing from indices to labels costs at most a factor two by spread. -/
private lemma balanced_edges (base : Label D → Fin 2) (paths : Finset (Fin k → Label D))
    (hP : ∀ P ∈ paths, Spread P) :
    ∃ A : Finset (Finset (Label D)), #A ≤ 2 * #paths ∧
      (∀ e ∈ A, k / 64 ≤ #e) ∧
      ∀ P ∈ paths, ∀ a : Fin 2, k ≤ 32 * #{i | base (P i) = a} →
        ∃ e ∈ A, ∀ x ∈ e, base x = a ∧ ∃ i, P i = x := by
  let S (a : Fin 2) (P : Fin k → Label D) := univ.filter fun i => base (P i) = a
  let A₀ := ((univ : Finset (Fin 2)) ×ˢ paths).image fun t => (S t.1 t.2).image t.2
  let A := {e ∈ A₀ | k / 64 ≤ #e}
  refine ⟨A, ?_, fun _ he => (mem_filter.mp he).2, ?_⟩
  · refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    simp
  intro P hp a ha
  have h : #(S a P) ≤ 2 * #((S a P).image P) := by
    apply card_le_mul_card_image
    intro x _
    apply hP P hp x
    intro i hi
    rw [(mem_filter.mp hi).2]
    exact Close.refl _ _
  have hs : k / 64 ≤ #((S a P).image P) := by
    change k ≤ 32 * #(S a P) at ha
    omega
  have hm : (S a P).image P ∈ A₀ :=
    mem_image.mpr ⟨(a, P), mem_product.mpr ⟨mem_univ _, hp⟩, rfl⟩
  refine ⟨_, mem_filter.mpr ⟨hm, hs⟩, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  exact ⟨(mem_filter.mp hi).2, i, rfl⟩

end Perturb

open Perturb

/-- Recolor the labels so that both colors occur along every path. -/
theorem recolor_paths {D k T : ℕ} (hT : 2 ≤ T)
    (base : Label D → Fin 2) (paths codes : Finset (Fin k → Label D))
    (hP : ∀ P ∈ paths, Spread P)
    (hcase : ∀ P ∈ paths, (∀ a : Fin 2, k ≤ 32 * #{i | base (P i) = a}) ∨
      ∃ u ∈ codes, ∀ i, Close 2 (P i) (u i))
    (hbound : 2 * (#paths : ℝ) * ((T : ℝ)⁻¹)^(k/64) +
      2 * (#codes : ℝ) * (1 - ((T : ℝ)⁻¹)^125)^(k/2) < 1) :
    ∃ c : Label D → Fin 2, ∀ P ∈ paths, ∀ a : Fin 2, ∃ i, c (P i) = a := by
  obtain ⟨A, hcardA, hA, hbal⟩ := balanced_edges base paths hP
  obtain ⟨F, hcardF, hF, hpack⟩ := code_packings codes
  have hprob : 0 ≤ 1 - ((T : ℝ)⁻¹)^125 :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (by omega))))
  obtain ⟨c, hcA, hcF⟩ := sparse_recolor base A F (k/64) (k/2) T 125 hT hA hF (by
    refine lt_of_le_of_lt ?_ hbound
    gcongr
    exact_mod_cast hcardA)
  refine ⟨c, ?_⟩
  intro P hp a
  rcases hcase P hp with hb | ⟨u, hu, hclose⟩
  · obtain ⟨e, he, hedge⟩ := hbal P hp a (hb a)
    obtain ⟨x, hx, hc⟩ := hcA e he
    obtain ⟨ha, i, rfl⟩ := hedge x hx
    exact ⟨i, hc.trans ha⟩
  · obtain ⟨f, hf, hvisit⟩ := hpack u hu P (hP P hp) hclose
    obtain ⟨e, he, hc⟩ := hcF f hf a
    obtain ⟨i, hi⟩ := hvisit e he
    exact ⟨i, hc _ hi⟩

end E138
