import Submission.LocalDeletion
import Submission.LocalCut
import Submission.Neighborhoods
import Submission.Patching

/-!
# A divergent obstruction to hereditary edge bipartization

A slowly growing bound provides sparse locally compatible edge patterns at every
scale. Buffered neighborhoods of their endpoints permit switching these patterns
successively. The remaining monochromatic edges lie in disjoint bipartite
boundaries, giving a four-coloring.
-/

namespace Erdos74Proof

open Filter

universe u
variable {V : Type u}

/-- The local compatibility scale at stage `i`. -/
def scale (i : ℕ) : ℕ := 256 * (i + 1) ^ 3

/-- A larger scale at which all binary patterns can be checked simultaneously. -/
def window (i : ℕ) : ℕ := 2 ^ i * scale i

/-- An absolute bound on the size of a failed local-deletion certificate. -/
def cutoff (i : ℕ) : ℕ := i + certificateBound i (window i)

lemma le_cutoff (i : ℕ) : i ≤ cutoff i := Nat.le_add_right _ _

lemma exists_cutoff (n : ℕ) : ∃ i, n ≤ cutoff i := ⟨n, le_cutoff n⟩

/-- The inverse of the finite certificate thresholds, for ordered edge sets. -/
noncomputable def rawBudget (n : ℕ) : ℕ := Nat.find (exists_cutoff n)

lemma rawBudget_spec (n : ℕ) : n ≤ cutoff (rawBudget n) := Nat.find_spec (exists_cutoff n)

lemma rawBudget_le {n i : ℕ} (h : n ≤ cutoff i) : rawBudget n ≤ i := Nat.find_le h

lemma tendsto_rawBudget : Tendsto rawBudget atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨(Finset.range b).sup cutoff + 1, ?_⟩
  intro n hn
  by_contra h
  have hmem : rawBudget n ∈ Finset.range b := Finset.mem_range.mpr (by omega)
  have hle : cutoff (rawBudget n) ≤ (Finset.range b).sup cutoff := Finset.le_sup hmem
  have := rawBudget_spec n
  omega

/-- The divergent bound used to refute the conjecture, in unordered edges. -/
noncomputable def budget (n : ℕ) : ℕ := rawBudget n / 4

lemma four_mul_budget_le (n : ℕ) : 4 * budget n ≤ rawBudget n := by
  unfold budget
  have := Nat.div_mul_le_self (rawBudget n) 4
  omega

lemma tendsto_budget : Tendsto budget atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_rawBudget (b * 4)
  refine ⟨N, fun n hn => ?_⟩
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (hN n hn)

lemma scale_mono : Monotone scale := by
  intro i j hij
  exact Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by omega) 3)

lemma le_scale (i : ℕ) : i ≤ scale i := by
  have hi : i + 1 ≤ (i + 1) ^ 3 := Nat.le_self_pow (by decide) _
  unfold scale
  omega

lemma scale_large_enough (i : ℕ) :
    2 * (100 * (i + 1) ^ 3) + 2 ≤ scale i := by
  have hi : i + 1 ≤ (i + 1) ^ 3 := Nat.le_self_pow (by decide) _
  unfold scale
  omega

/-- Finite graphs satisfying the ordered-edge bound are four-colorable. -/
theorem finite_colorable_of_rawBudget [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (h : ∀ S : Finset V, ∃ E : Finset (V × V),
      E.card ≤ rawBudget S.card ∧ BipOn G E (S : Set V)) : G.Colorable 4 := by
  classical
  have hpatterns (i : ℕ) : ∃ F : Finset (V × V),
      F.card ≤ i ∧ LocalCompatible G F (scale i) := by
    obtain ⟨Z, hZcard, hZlocal⟩ := exists_local_deletion G i (window i) (by
      intro S hS
      obtain ⟨E, hEcard, hEbip⟩ := h S
      refine ⟨E, hEcard.trans (rawBudget_le ?_), hEbip⟩
      exact hS.trans (Nat.le_add_left _ _))
    obtain ⟨F, hFZ, hF⟩ := exists_compatible_subset G Z i (scale i) hZcard hZlocal
    exact ⟨F, (Finset.card_le_card hFZ).trans hZcard, hF⟩
  choose F hFcard hFlocal using hpatterns
  have hF₀ : F 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hFcard 0))
  have hsupport : ∀ i e, e ∈ F i →
      e.1 ∈ region G F i ∧ e.2 ∈ region G F i := by
    intro i e he
    exact ⟨ends_subset_region G F i (fst_mem_ends he),
      ends_subset_region G F i (snd_mem_ends he)⟩
  have hswitch (i : ℕ) : ∃ p : V → Bool,
      SwitchOn G (region G F (i + 1)) (F (i + 1)) (F i) p := by
    apply exists_switchOn_of_localCompatible G (region G F (i + 1))
      (F (i + 1)) (F i) (100 * (i + 1) ^ 3) (scale i)
    · exact (hFlocal (i + 1)).mono (scale_mono (Nat.le_succ i))
    · exact hFlocal i
    · exact scale_large_enough i
    · exact region_intrinsic_diameter G F hFcard i
  apply finite_patching G F (region G F) (Fintype.card V) hF₀ hsupport
    (region_subset_succ G F)
  · intro i v hv w hvw
    exact region_adj hv hvw
  · intro i v hv w x hvw hwx
    exact region_adj_adj hv hvw hwx
  · intro i _
    exact hswitch i
  · simpa using hFlocal (Fintype.card V) Finset.univ
      (by simpa using le_scale (Fintype.card V))

/-- Ordered deletion bounds pass to an induced graph without increasing the budget. -/
lemma ordered_bound_induce (G : SimpleGraph V) (b : ℕ → ℕ)
    (h : ∀ T : Finset V, ∃ E : Finset (V × V),
      E.card ≤ b T.card ∧ BipOn G E (T : Set V)) (S : Set V) :
    ∀ T : Finset S, ∃ E : Finset (S × S),
      E.card ≤ b T.card ∧ BipOn (G.induce S) E (T : Set S) := by
  classical
  intro T
  obtain ⟨E, hEcard, c, hc⟩ := h (T.image Subtype.val)
  let ι : S × S → V × V := fun p => (p.1.val, p.2.val)
  have hι : Function.Injective ι := by
    intro p q hpq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hpq))
      (Subtype.ext (congrArg Prod.snd hpq))
  let D : Finset (S × S) := E.preimage ι hι.injOn
  have hDcard : D.card ≤ E.card := by
    dsimp [D]
    rw [Finset.card_preimage]
    exact Finset.card_filter_le _ _
  have hTcard : (T.image Subtype.val).card = T.card :=
    Finset.card_image_of_injective T Subtype.val_injective
  refine ⟨D, hDcard.trans (by simpa only [hTcard] using hEcard), c ∘ Subtype.val, ?_⟩
  intro v w hv hw hadj hnot
  apply hc (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    (Finset.mem_image.mpr ⟨w, hw, rfl⟩) hadj
  intro he
  apply hnot
  exact Finset.mem_preimage.mpr he

/-- The finite-coloring compactness theorem, in the form needed here. -/
lemma colorable_of_finite_induced (G : SimpleGraph V) (k : ℕ)
    (h : ∀ S : Set V, S.Finite → (G.induce S).Colorable k) : G.Colorable k := by
  classical
  let c (S : Set V) (hS : S.Finite) : (G.induce S).Coloring (Fin k) := (h S hS).some
  obtain ⟨f, hf⟩ := Set.Finite.rado_selection_subtype (β := fun _ : V => Fin k)
    (fun S hS v => c S hS v)
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro v w hvw
  obtain ⟨T, hT, hST, hfT⟩ := hf ({v, w} : Set V) (by simp)
  let vS : ({v, w} : Set V) := ⟨v, by simp⟩
  let wS : ({v, w} : Set V) := ⟨w, by simp⟩
  have hfv := hfT vS
  have hfw := hfT wS
  change f v = c T hT (Set.inclusion hST vS) at hfv
  change f w = c T hT (Set.inclusion hST wS) at hfw
  rw [hfv, hfw]
  exact (c T hT).valid hvw

/-- The slowly growing ordered-edge bound forces four-colorability, also for
infinite graphs. -/
theorem colorable_of_rawBudget (G : SimpleGraph V)
    (h : ∀ S : Finset V, ∃ E : Finset (V × V),
      E.card ≤ rawBudget S.card ∧ BipOn G E (S : Set V)) : G.Colorable 4 := by
  classical
  apply colorable_of_finite_induced G 4
  intro S hS
  let : Fintype S := hS.fintype
  exact finite_colorable_of_rawBudget (G.induce S) (ordered_bound_induce G rawBudget h S)

end Erdos74Proof
