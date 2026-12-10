import Submission.RootedPacking

/-!
# Heterogeneous simultaneous physical restoration

Each input has its own root/nonroot types, pattern, root map and reservoir.
Different reservoirs may overlap arbitrarily. At a step we remove the input's
OWN roots from the forbidden old set, then forbid all previously restored
interiors. Physical disjointness ensures that each forbidden host vertex
spoils at most one reservoir member.

The specialization gives exactly `Q_i = a(T)t - a_i + R(T) - r_i + 1`.
`S` contains every core vertex and EVERY final root, including folded source
anchors outputting private roots. No source witness is prescribed as a
restored pattern nonroot.
-/

noncomputable section
open scoped Classical

namespace Erdos571.ForestRestoration
open Finset SimpleGraph RootedPacking

variable {J V : Type*} [Fintype J]
  {R N : J → Type*} [∀ j, Fintype (R j)] [∀ j, Fintype (N j)]
  (F : ∀ j, SimpleGraph (R j ⊕ N j)) (G : SimpleGraph V)

/-- Choose one rooted copy from each of finitely many unrelated physical
reservoirs. The budget excludes this input's own roots and own interior size.
It includes every other potentially restored interior, not just prior ones. -/
theorem select_inputs (w : ∀ j, R j → V) (Q : J → ℕ) (S : Finset V)
    (hw : ∀ j, Function.Injective (w j)) (hwS : ∀ j r, w j r ∈ S)
    (hamp : ∀ j, Ample (F j) G (w j) (Q j))
    (hbudget : ∀ j, S.card - Fintype.card (R j) +
      (∑ k ∈ univ.erase j, Fintype.card (N k)) < Q j) :
    ∃ c : ∀ j, Copy (F j) G,
      (∀ j, HasRoots (c j) (w j)) ∧
      Pairwise (fun j k => Disjoint (nonrootImage (c j)) (nonrootImage (c k))) ∧
      ∀ j, Disjoint (nonrootImage (c j)) (S : Set V) := by
  have hstart (j : J) : ∃ c : Copy (F j) G, HasRoots c (w j) := by
    obtain ⟨c, hc, _⟩ := (hamp j).exists_copy_avoiding ∅ (by simpa using (Nat.zero_le _).trans_lt (hbudget j))
    exact ⟨c, hc⟩
  choose c₀ hc₀ using hstart
  have hselect (U : Finset J) : ∃ c : ∀ j, Copy (F j) G,
      (∀ j, HasRoots (c j) (w j)) ∧
      (∀ j ∈ U, ∀ k ∈ U, j ≠ k → Disjoint (nonrootImage (c j)) (nonrootImage (c k))) ∧
      ∀ j ∈ U, Disjoint (nonrootImage (c j)) (S : Set V) := by
    induction U using Finset.induction_on with
    | empty => exact ⟨c₀, hc₀, by simp, by simp⟩
    | @insert j U hj ih =>
      obtain ⟨c, hc, hd, havoid⟩ := ih
      let roots := univ.image (w j)
      have hroots : roots ⊆ S := by
        intro v hv
        obtain ⟨r, _, rfl⟩ := mem_image.mp hv
        exact hwS j r
      have hrootcard : roots.card = Fintype.card (R j) := by
        rw [card_image_of_injective _ (hw j), card_univ]
      let K := (S \ roots) ∪ U.biUnion (fun k => nonrootFinset (c k))
      have hcard : K.card ≤ S.card - Fintype.card (R j) + ∑ k ∈ U, Fintype.card (N k) := by
        calc
          K.card ≤ (S \ roots).card + (U.biUnion (fun k => nonrootFinset (c k))).card := card_union_le _ _
          _ ≤ (S \ roots).card + ∑ k ∈ U, (nonrootFinset (c k)).card :=
            Nat.add_le_add_left card_biUnion_le _
          _ = _ := by rw [card_sdiff_of_subset hroots, hrootcard]; simp only [card_nonrootFinset]
      have hsub : U ⊆ univ.erase j := by
        intro k hk
        exact mem_erase.mpr ⟨fun he => hj (he ▸ hk), mem_univ _⟩
      have hsum : (∑ k ∈ U, Fintype.card (N k)) ≤ ∑ k ∈ univ.erase j, Fintype.card (N k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
      have hK : K.card < Q j := lt_of_le_of_lt (hcard.trans (Nat.add_le_add_left hsum _)) (hbudget j)
      obtain ⟨cj, hcj, hjK⟩ := (hamp j).exists_copy_avoiding K hK
      have hjS : Disjoint (nonrootImage cj) (S : Set V) := by
        apply Set.disjoint_left.mpr
        intro v hv hvS
        by_cases hvr : v ∈ roots
        · obtain ⟨r, _, hr⟩ := mem_image.mp hvr
          exact Set.disjoint_left.mp (nonrootImage_disjoint_roots hcj) hv ⟨r, hr⟩
        · exact Set.disjoint_left.mp hjK hv (Finset.mem_union_left _ (mem_sdiff.mpr ⟨hvS, hvr⟩))
      have hjc (k : J) (hk : k ∈ U) : Disjoint (nonrootImage cj) (nonrootImage (c k)) := by
        apply hjK.mono_right
        intro v hv
        apply Finset.mem_union_right
        exact mem_biUnion.mpr ⟨k, hk, by rw [mem_nonrootFinset]; exact hv⟩
      let c' := Function.update c j cj
      refine ⟨c', ?_, ?_, ?_⟩
      · intro k
        by_cases hk : k = j
        · subst k; simpa only [c', Function.update_self] using hcj
        · simpa only [c', Function.update_of_ne hk] using hc k
      · intro k hk l hl hkl
        by_cases hkj : k = j
        · subst k
          have hlj : l ≠ j := Ne.symm hkl
          have hlU := (mem_insert.mp hl).resolve_left hlj
          simpa only [c', Function.update_self, Function.update_of_ne hlj] using hjc l hlU
        · by_cases hlj : l = j
          · subst l
            have hkU := (mem_insert.mp hk).resolve_left hkj
            simpa only [c', Function.update_self, Function.update_of_ne hkj] using (hjc k hkU).symm
          · have hkU := (mem_insert.mp hk).resolve_left hkj
            have hlU := (mem_insert.mp hl).resolve_left hlj
            simpa only [c', Function.update_of_ne hkj, Function.update_of_ne hlj] using hd k hkU l hlU hkl
      · intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · simpa only [c', Function.update_self] using hjS
        · have hkj : k ≠ j := fun he => hj (he ▸ hk)
          simpa only [c', Function.update_of_ne hkj] using havoid k hk
  obtain ⟨c, hc, hd, havoid⟩ := hselect univ
  exact ⟨c, hc, fun j k hjk => hd j (mem_univ _) k (mem_univ _) hjk, fun j => havoid j (mem_univ _)⟩

/-- The audited threshold, with natural-number subtraction made explicit. -/
def inputBudget (aT t a_i RT r_i : ℕ) : ℕ := aT * t - a_i + RT - r_i + 1

/-- Exact cancellation of the consumed-port count. These hypotheses state only
that the own ports and own retained roots fit in the charged geometric sets. -/
theorem inputBudget_charge (t L A a_i RT r_i k_i : ℕ)
    (hk : k_i ≤ r_i) (hkcore : k_i ≤ t*L) (hretained : r_i-k_i ≤ RT)
    (hai : a_i ≤ t*A) :
    (t*L-k_i) + (RT-(r_i-k_i)) + (t*A-a_i) + 1 = inputBudget (L+A) t a_i RT r_i := by
  unfold inputBudget
  have he : (L+A)*t = t*L+t*A := by ring
  rw [he]
  omega

/-- Specialization to `t` petals of each input type. The only set-size premise
is the geometric old-vertex bound `|S| ≤ tL+R`; no overlap restriction between
reservoirs, probability bound, or extremal upper bound is assumed. -/
theorem select_multi_input {I : Type*} [Fintype I]
    {Ri Ni : I → Type*} [∀ i, Fintype (Ri i)] [∀ i, Fintype (Ni i)]
    (Fi : ∀ i, SimpleGraph (Ri i ⊕ Ni i)) (t L RT : ℕ) (S : Finset V)
    (w : ∀ j : Fin t × I, Ri j.2 → V)
    (hw : ∀ j, Function.Injective (w j)) (hwS : ∀ j r, w j r ∈ S)
    (hS : S.card ≤ t*L+RT)
    (hamp : ∀ j : Fin t × I, Ample (Fi j.2) G (w j)
      (inputBudget (L + ∑ i, Fintype.card (Ni i)) t (Fintype.card (Ni j.2)) RT (Fintype.card (Ri j.2)))) :
    ∃ c : ∀ j : Fin t × I, Copy (Fi j.2) G,
      (∀ j, HasRoots (c j) (w j)) ∧
      Pairwise (fun j k => Disjoint (nonrootImage (c j)) (nonrootImage (c k))) ∧
      ∀ j, Disjoint (nonrootImage (c j)) (S : Set V) := by
  letI : DecidableEq (Fin t × I) := Classical.decEq _
  apply select_inputs (fun j : Fin t × I => Fi j.2) G w _ S hw hwS hamp
  intro j
  have hr : Fintype.card (Ri j.2) ≤ S.card := by
    have hsub : univ.image (w j) ⊆ S := by
      intro v hv
      obtain ⟨r, _, rfl⟩ := mem_image.mp hv
      exact hwS j r
    have hc := Finset.card_le_card hsub
    simpa only [card_image_of_injective _ (hw j), card_univ] using hc
  have hsum := Finset.sum_erase_add univ (fun k : Fin t × I => Fintype.card (Ni k.2)) (mem_univ j)
  have htotal : (∑ k : Fin t × I, Fintype.card (Ni k.2)) = t * ∑ i, Fintype.card (Ni i) := by
    rw [Fintype.sum_prod_type]
    have he : (∑ _j : Fin t, ∑ i : I, Fintype.card (Ni i)) = t * ∑ i : I, Fintype.card (Ni i) := by simp
    exact he
  rw [htotal] at hsum
  have halg : (L + ∑ i, Fintype.card (Ni i)) * t = t*L + t * ∑ i, Fintype.card (Ni i) := by ring
  unfold inputBudget
  rw [halg]
  omega

end Erdos571.ForestRestoration
