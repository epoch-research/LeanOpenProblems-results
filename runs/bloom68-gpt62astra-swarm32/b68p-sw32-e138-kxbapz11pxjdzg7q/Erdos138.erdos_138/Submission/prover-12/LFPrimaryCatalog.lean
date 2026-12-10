import FormalConjecturesUtil

/-!
# Primary (label-only) coloring of a catalog of words

Use one test on the label set at each height of a histogram. If all the
large tests are balanced, either the original word is balanced, or it is
concentrated on the first small superlevel set.
-/

namespace Erdos138.LF

open Finset

variable {Z : Type*} [DecidableEq Z] {k : ℕ}

/-- Number of positions of a word occupied by a specified label. -/
def primaryWeight (w : Fin k → Z) (z : Z) : ℕ := (univ.filter (w · = z)).card

/-- Labels of multiplicity strictly larger than the given level. -/
def primaryLevel (w : Fin k → Z) (j : ℕ) : Finset Z :=
  (univ.image w).filter fun z => j < primaryWeight w z

private lemma primaryWeight_le_len (w : Fin k → Z) (z : Z) : primaryWeight w z ≤ k := by
  simpa [primaryWeight] using card_filter_le (univ : Finset (Fin k)) (w · = z)

private lemma primaryLevel_antitone (w : Fin k → Z) : Antitone (primaryLevel w) := by
  intro i j hij z hz
  exact mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_of_le_of_lt hij (mem_filter.mp hz).2⟩

/-- Discrete layer-cake, on any predicate of labels, for the word histogram. -/
theorem primaryLevel_mass (w : Fin k → Z) (p : Z → Prop) [DecidablePred p] :
    (∑ j ∈ range k, ((primaryLevel w j).filter p).card) = (univ.filter (fun t => p (w t))).card := by
  classical
  let s := (univ.image w).filter p
  have hrow (j : ℕ) : (primaryLevel w j).filter p = s.filter (fun z => j < primaryWeight w z) := by
    ext z
    simp [primaryLevel, s, and_left_comm, and_comm]
  have hcol (z : Z) : ((range k).filter (· < primaryWeight w z)) = range (primaryWeight w z) := by
    ext j
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le (primaryWeight_le_len w z)
  simp_rw [hrow, Finset.card_filter]
  rw [sum_comm]
  simp_rw [← Finset.card_filter, hcol, card_range]
  change (∑ z ∈ s, (univ.filter fun t => w t = z).card) = _
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext t
  simp [s]

/-- Catalog of the large level-set probes. Each is a *set* of independently
colored labels, not a multiset of word positions. -/
noncomputable def primaryCatalog (W : Finset (Fin k → Z)) (R : ℕ) : Finset (Finset Z) := by
  classical
  exact (W.biUnion fun w => (range k).image (primaryLevel w)).filter fun s => R ≤ s.card

theorem primaryCatalog_card (W : Finset (Fin k → Z)) (R : ℕ) :
    (primaryCatalog W R).card ≤ W.card * k := by
  classical
  calc
    _ ≤ (W.biUnion fun w => (range k).image (primaryLevel w)).card := card_filter_le ..
    _ ≤ ∑ w ∈ W, ((range k).image (primaryLevel w)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ W, k := sum_le_sum fun _ _ => card_image_le.trans_eq (card_range _)
    _ = _ := by simp

theorem primaryCatalog_lower (W : Finset (Fin k → Z)) (R : ℕ) {s : Finset Z}
    (hs : s ∈ primaryCatalog W R) : R ≤ s.card := (mem_filter.mp hs).2

private theorem primaryCatalog_mem {W : Finset (Fin k → Z)} {R : ℕ} {w : Fin k → Z}
    (hw : w ∈ W) {j : ℕ} (hj : j < k) (hl : R ≤ (primaryLevel w j).card) :
    primaryLevel w j ∈ primaryCatalog W R := by
  classical
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨w, hw, mem_image_of_mem _ (mem_range.mpr hj)⟩, hl⟩

/-- One small set of labels supports all but at most `8` times each color's
mass. This statement in natural cardinalities is independent of any
probabilistic lemma. -/
theorem primaryCatalog_outside {W : Finset (Fin k → Z)} {R : ℕ} {c : Z → Bool}
    (hc : ∀ s ∈ primaryCatalog W R, ∀ b : Bool, s.card ≤ 8 * (s.filter (c · = b)).card)
    {w : Fin k → Z} (hw : w ∈ W) :
    ∃ H : Finset Z, H.card ≤ R ∧ ∀ b : Bool,
      (univ.filter (fun t => w t ∉ H)).card ≤ 8 * (univ.filter (fun t => c (w t) = b)).card := by
  classical
  have hsmall : ∃ j, (primaryLevel w j).card ≤ R := by
    refine ⟨k, ?_⟩
    have : primaryLevel w k = ∅ := by
      ext z
      simp only [primaryLevel, mem_filter, notMem_empty, iff_false, not_and]
      exact fun _ => not_lt_of_ge (primaryWeight_le_len w z)
    simp [this]
  let H := primaryLevel w (Nat.find hsmall)
  refine ⟨H, Nat.find_spec hsmall, fun b => ?_⟩
  rw [← primaryLevel_mass w (· ∉ H), ← primaryLevel_mass w (fun z => c z = b), mul_sum]
  apply sum_le_sum
  intro j hj
  by_cases hs : (primaryLevel w j).card ≤ R
  · have hsub : primaryLevel w j ⊆ H := primaryLevel_antitone w (Nat.find_min' hsmall hs)
    have : (primaryLevel w j).filter (· ∉ H) = ∅ := by
      ext z
      simp only [mem_filter, notMem_empty, iff_false, not_and, not_not]
      exact fun hz => hsub hz
    simp [this]
  · exact (card_filter_le _ _).trans <| hc _ (primaryCatalog_mem hw (mem_range.mp hj) (le_of_not_ge hs)) b

/-- Dichotomy with conservative constants. No assumptions on `W` except
`hw` and no nonemptiness assumptions on `k,R`. -/
theorem primaryCatalog_dichotomy {W : Finset (Fin k → Z)} {R : ℕ} {c : Z → Bool}
    (hc : ∀ s ∈ primaryCatalog W R, ∀ b : Bool, s.card ≤ 8 * (s.filter (c · = b)).card)
    {w : Fin k → Z} (hw : w ∈ W) :
    (∀ b : Bool, k ≤ 80 * (univ.filter (fun t => c (w t) = b)).card) ∨
      ∃ H : Finset Z, H.card ≤ R ∧ 9 * k ≤ 10 * (univ.filter (fun t => w t ∈ H)).card := by
  classical
  obtain ⟨H, hH, hm⟩ := primaryCatalog_outside hc hw
  by_cases hb : ∀ b : Bool, k ≤ 80 * (univ.filter (fun t => c (w t) = b)).card
  · exact Or.inl hb
  right
  push Not at hb
  obtain ⟨b, hb⟩ := hb
  refine ⟨H, hH, ?_⟩
  have htotal := card_filter_add_card_filter_not (s := univ) (fun t => w t ∈ H)
  simp only [card_univ, Fintype.card_fin] at htotal
  specialize hm b
  omega

end Erdos138.LF
