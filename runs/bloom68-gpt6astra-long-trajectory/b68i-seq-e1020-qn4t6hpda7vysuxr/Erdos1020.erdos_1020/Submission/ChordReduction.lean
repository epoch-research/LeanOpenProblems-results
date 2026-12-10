import Submission.ShadowInterpolation
import Submission.TraceCore
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Conditional reduction of EMC to the sharp boundary chord

`BoundaryChord r k` is an explicit, unproved hypothesis about right-compressed
missing families on `Fin (r*k-1)`. It is never installed as an axiom or a global
instance. The theorems below deduce the original upper bound and, using the
existing lower bound, the extremal formula from this hypothesis.

The proof consists of shadow exclusion, integer Kruskal--Katona, the proved
shadow interpolation, and Vandermonde's identity. The weighted estimate is an
integer-scaled convex combination of the clique and star counts.
-/

namespace Erdos1020.ChordReduction

open BlockerCritical BlockerCompression Shifting TraceReduction TraceCounting
open ShadowInterpolation TraceCore

section Boundary

variable {n r k b : ℕ} {V : Finset (Fin n)} {D : Finset (Finset (Fin n))}

/-- The actual boundary excludes the entire penultimate shadow of the missing top rank. -/
theorem boundary_add_shadow_le (hD : D ⊆ edges V r) :
    (beta V r k D).card + (lowerShadow D (r - 1)).card ≤ V.card.choose (r - 1) := by
  classical
  have hd : Disjoint (beta V r k D) (lowerShadow D (r - 1)) := by
    apply Finset.disjoint_left.mpr
    intro S hS hsh
    obtain ⟨E, hE, hSE, _⟩ := mem_lowerShadow.mp hsh
    exact (mem_beta.mp hS).2 E hE hSE
  have hsub : beta V r k D ∪ lowerShadow D (r - 1) ⊆ edges V (r - 1) :=
    Finset.union_subset (beta_uniform _ _ _ _) (lowerShadow_uniform hD)
  have h := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hd, Finset.card_powersetCard] at h

/-- Large missing families already force the star bound on the boundary. -/
theorem boundary_le_star_of_large (hbr : r ≤ b) (hb : b ≤ V.card)
    (hD : D ⊆ edges V r) (hlarge : b.choose r ≤ D.card) :
    (beta V r k D).card ≤ V.card.choose (r - 1) - b.choose (r - 1) := by
  have hbn : b ≤ n := hb.trans (by simpa using V.card_le_univ)
  have hsh := choose_le_lowerShadow (Nat.sub_le r 1) hbr hbn
    (fun _ h => (Finset.mem_powersetCard.mp (hD h)).2) hlarge
  have hsum := boundary_add_shadow_le (k := k) hD
  omega

/-- In the large-support range the sharp chord follows without any assumption. -/
theorem boundary_chord_of_large (hbr : r ≤ b) (hb : b ≤ V.card)
    (hD : D ⊆ edges V r) (hlarge : b.choose r ≤ D.card) :
    b.choose r * (beta V r k D).card ≤
      (V.card.choose (r - 1) - b.choose (r - 1)) * D.card := by
  calc
    _ ≤ b.choose r * (V.card.choose (r - 1) - b.choose (r - 1)) :=
      Nat.mul_le_mul_left _ (boundary_le_star_of_large hbr hb hD hlarge)
    _ ≤ D.card * (V.card.choose (r - 1) - b.choose (r - 1)) :=
      Nat.mul_le_mul_right _ hlarge
    _ = _ := by ring

/-- The assumed chord itself forces `|beta| ≤ L*`. If this failed, KK and
shadow exclusion would give `|D| < D*`, contradicting the chord. -/
theorem boundary_le_star_of_chord (hbr : r ≤ b) (hb : b ≤ V.card)
    (hD : D ⊆ edges V r)
    (hchord : b.choose r * (beta V r k D).card ≤
      (V.card.choose (r - 1) - b.choose (r - 1)) * D.card) :
    (beta V r k D).card ≤ V.card.choose (r - 1) - b.choose (r - 1) := by
  by_cases hlarge : b.choose r ≤ D.card
  · exact boundary_le_star_of_large hbr hb hD hlarge
  by_contra! hbig
  have hlt : (V.card.choose (r - 1) - b.choose (r - 1)) * D.card <
      b.choose r * (beta V r k D).card := by
    calc
      _ ≤ (V.card.choose (r - 1) - b.choose (r - 1)) * b.choose r :=
        Nat.mul_le_mul_left _ (by omega)
      _ < (beta V r k D).card * b.choose r :=
        Nat.mul_lt_mul_of_pos_right hbig (Nat.choose_pos hbr)
      _ = _ := by ring
  exact hlt.not_ge hchord

end Boundary

section WeightedAlgebra

/-- Vandermonde with the same index convention as the weighted trace profile. -/
theorem vandermonde_range (m t r : ℕ) :
    (∑ d ∈ Finset.range (r + 1), m.choose d * t.choose (r - d)) = (m + t).choose r := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The full star rank profile sums to the star endpoint, with natural subtraction. -/
theorem star_convolution (m b t r : ℕ) (hb : b ≤ m) :
    (∑ d ∈ Finset.range (r + 1), (m.choose d - b.choose d) * t.choose (r - d)) =
      (m + t).choose r - (b + t).choose r := by
  have h : (∑ d ∈ Finset.range (r + 1), (m.choose d - b.choose d) * t.choose (r - d)) +
      (∑ d ∈ Finset.range (r + 1), b.choose d * t.choose (r - d)) =
      ∑ d ∈ Finset.range (r + 1), m.choose d * t.choose (r - d) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.choose_le_choose d hb)]
  rw [vandermonde_range, vandermonde_range] at h
  omega

variable {α : Type*}

/-- The integer-scaled convex combination. `a/L` is the interpolation parameter;
no division, positivity of `L`, or matching hypothesis is needed for this step. -/
theorem scaled_weightedProfile_le_convex {m b t r L a : ℕ} (T : Finset (Finset α))
    (hb : b ≤ m) (ha : a ≤ L)
    (hlow : ∀ d < r, L * (level T d).card ≤ a * (m.choose d - b.choose d))
    (htop : L * (level T r).card + a * b.choose r ≤ L * m.choose r) :
    L * weightedProfile t r T ≤ (L - a) * m.choose r +
      a * ((m + t).choose r - (b + t).choose r) := by
  let low := ∑ d ∈ Finset.range r, (level T d).card * t.choose (r - d)
  let star := ∑ d ∈ Finset.range r, (m.choose d - b.choose d) * t.choose (r - d)
  have hlowSum : L * low ≤ a * star := by
    dsimp only [low, star]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    simpa only [mul_assoc] using Nat.mul_le_mul_right (t.choose (r - d))
      (hlow d (Finset.mem_range.mp hd))
  have hprofile : weightedProfile t r T = low + (level T r).card := by
    simp only [weightedProfile, Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right,
      mul_one, low]
  have hconv : star + (m.choose r - b.choose r) =
      (m + t).choose r - (b + t).choose r := by
    have h := star_convolution m b t r hb
    simpa only [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right, mul_one, star] using h
  have hdiff : (m.choose r - b.choose r) + b.choose r = m.choose r :=
    Nat.sub_add_cancel (Nat.choose_le_choose r hb)
  have hLa : (L - a) + a = L := Nat.sub_add_cancel ha
  rw [hprofile]
  nlinarith [hlowSum, htop]

/-- A scaled convex combination is bounded by its larger endpoint. -/
theorem weightedProfile_le_max {m b t r L a : ℕ} (T : Finset (Finset α))
    (hb : b ≤ m) (hL : 0 < L) (ha : a ≤ L)
    (hlow : ∀ d < r, L * (level T d).card ≤ a * (m.choose d - b.choose d))
    (htop : L * (level T r).card + a * b.choose r ≤ L * m.choose r) :
    weightedProfile t r T ≤ max (m.choose r) ((m + t).choose r - (b + t).choose r) := by
  apply Nat.le_of_mul_le_mul_left (c := L) ?_ hL
  calc
    L * weightedProfile t r T ≤ (L - a) * m.choose r +
        a * ((m + t).choose r - (b + t).choose r) :=
      scaled_weightedProfile_le_convex T hb ha hlow htop
    _ ≤ (L - a) * max (m.choose r) ((m + t).choose r - (b + t).choose r) +
        a * max (m.choose r) ((m + t).choose r - (b + t).choose r) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
        (Nat.mul_le_mul_left _ (le_max_right _ _))
    _ = _ := by rw [← Nat.add_mul, Nat.sub_add_cancel ha]

end WeightedAlgebra

/-- A boundary chord for the literal missing top rank bounds the entire
weighted feasible trace family. The size equation `|V| = r*k-1` is not needed
in this numerical step; only the proved feasibility-to-boundary bridge is used. -/
theorem weightedProfile_le_max_of_boundary_chord {n r k b t : ℕ}
    {V : Finset (Fin n)} {T : Finset (Finset (Fin n))}
    (hr : 0 < r) (hk : 0 < k) (hbr : r ≤ b) (hb : b ≤ V.card)
    (hL : 0 < V.card.choose (r - 1) - b.choose (r - 1)) (hT : Feasible V r k T)
    (hchord : b.choose r * (beta V r k (missing V r T)).card ≤
      (V.card.choose (r - 1) - b.choose (r - 1)) * (missing V r T).card) :
    weightedProfile t r T ≤ max (V.card.choose r)
      ((V.card + t).choose r - (b + t).choose r) := by
  have hroot := level_subset_beta hr hk hT.supported hT.upClosed hT.noMatching
  have hbeta := boundary_le_star_of_chord hbr hb (missing_uniform V r T) hchord
  have hpen : (level T (r - 1)).card ≤ V.card.choose (r - 1) - b.choose (r - 1) :=
    (Finset.card_le_card hroot).trans hbeta
  apply weightedProfile_le_max (L := V.card.choose (r - 1) - b.choose (r - 1))
    (a := (level T (r - 1)).card) T hb hL hpen
  · intro d hd
    simpa only [mul_comm] using rank_profile_le hT.supported hT.upClosed
      (Nat.sub_le r 1) (by omega : d ≤ r - 1) ((Nat.sub_le r 1).trans hbr) hb hpen
  · have hDc : (missing V r T).card ≤ V.card.choose r := by
      simpa only [Finset.card_powersetCard] using Finset.card_le_card (missing_uniform V r T)
    have htopc : (level T r).card + (missing V r T).card = V.card.choose r := by
      rw [← allowed_missing_eq_level hT.supported, allowed,
        Finset.card_sdiff_of_subset (missing_uniform V r T), Finset.card_powersetCard]
      exact Nat.sub_add_cancel hDc
    have hprod : b.choose r * (level T (r - 1)).card ≤
        (V.card.choose (r - 1) - b.choose (r - 1)) * (missing V r T).card :=
      (Nat.mul_le_mul_left _ (Finset.card_le_card hroot)).trans hchord
    nlinarith

/-- The sharp boundary chord, restricted to right-compressed missing families.
This is a proposition to be supplied as a theorem argument, not an asserted result. -/
def BoundaryChord (r k : ℕ) : Prop :=
  ∀ D : Finset (Finset (Fin (r * k - 1))),
    D ⊆ edges Finset.univ r → RightCompressed D →
    ((r - 1) * k).choose r * (beta Finset.univ r k D).card ≤
      ((r * k - 1).choose (r - 1) - ((r - 1) * k).choose (r - 1)) * D.card

/-- It is enough to supply the same chord only for fully critical,
right-compressed missing families, with the boundary recomputed at that family. -/
def CriticalBoundaryChord (r k : ℕ) : Prop :=
  ∀ D : Finset (Finset (Fin (r * k - 1))),
    D ⊆ edges Finset.univ r → RightCompressed D → FullyCritical Finset.univ r k D →
    ((r - 1) * k).choose r * (beta Finset.univ r k D).card ≤
      ((r * k - 1).choose (r - 1) - ((r - 1) * k).choose (r - 1)) * D.card

/-- Compression-safe critical reduction removes the criticality restriction
from an assumed chord: roots only increase and the missing support only decreases. -/
theorem boundaryChord_of_critical {r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k)
    (hchord : CriticalBoundaryChord r k) : BoundaryChord r k := by
  intro D hD hc
  obtain ⟨K, hKD, hKc, hbeta, hcrit, _, _⟩ :=
    exists_compressed_critical_reduction hr hk hD hc
  calc
    _ ≤ ((r - 1) * k).choose r * (beta Finset.univ r k K).card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card hbeta)
    _ ≤ ((r * k - 1).choose (r - 1) - ((r - 1) * k).choose (r - 1)) * K.card :=
      hchord K (hKD.trans hD) hKc hcrit
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hKD)

/-- The full and fully-critical chord assumptions are equivalent in this range. -/
theorem boundaryChord_iff_critical {r k : ℕ} (hr : 0 < r) (hk : 2 ≤ k) :
    BoundaryChord r k ↔ CriticalBoundaryChord r k :=
  ⟨fun h D hD hc _ => h D hD hc, boundaryChord_of_critical hr hk⟩

/-- A nontrivial interval of complete layers has a positive star rank. -/
theorem choose_gap_pos {m b e : ℕ} (he : 0 < e) (heb : e ≤ b) (hbm : b < m) :
    0 < m.choose e - b.choose e := by
  have hpascal := Nat.choose_succ_left b e he
  have hpos := Nat.choose_pos ((Nat.sub_le e 1).trans heb)
  have hmono := Nat.choose_le_choose e (by omega : b + 1 ≤ m)
  omega

/-- Parameter facts for the core and the star, including the required `L* > 0`. -/
theorem chord_parameters {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    r ≤ (r - 1) * k ∧ (r - 1) * k < r * k - 1 ∧
      (r - 1) * k + (k - 1) = r * k - 1 ∧
      0 < (r * k - 1).choose (r - 1) - ((r - 1) * k).choose (r - 1) := by
  have hmul : r * k = (r - 1) * k + k := by
    calc
      r * k = (r - 1 + 1) * k := by congr 1; omega
      _ = _ := by ring
  have hbr : r ≤ (r - 1) * k :=
    (by omega : r ≤ (r - 1) * 2).trans (Nat.mul_le_mul_left _ hk)
  have hbm : (r - 1) * k < r * k - 1 := by omega
  exact ⟨hbr, hbm, by omega,
    choose_gap_pos (by omega) ((Nat.sub_le r 1).trans hbr) hbm⟩

/-- The assumed chord bounds every actual shifted family. The missing family
used in the assumption is the right-compressed complement of its relabelled trace. -/
theorem shifted_upper_of_boundaryChord {n r k : ℕ}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : r * k ≤ n) (hchord : BoundaryChord r k)
    (H : Finset (Finset (Fin n))) (hs : Shifted H)
    (hu : (H : Set (Finset (Fin n))).Sized r) (hm : NoMatching H k) :
    H.card ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  obtain ⟨hbr, hbm, hsize, hL⟩ := chord_parameters hr hk
  obtain ⟨hf, _, hc, hcount⟩ := shifted_core_trace_reduction (by omega) hn hs hu hm
  have hch := hchord _ (missing_uniform _ _ _) hc
  have hW := weightedProfile_le_max_of_boundary_chord
    (b := (r - 1) * k) (t := n - (r * k - 1)) (by omega : 0 < r) (by omega : 0 < k)
    hbr (by simpa using hbm.le) (by simpa using hL) hf (by simpa using hch)
  have hcore : (r * k - 1) + (n - (r * k - 1)) = n := by omega
  have hstar : (r - 1) * k + (n - (r * k - 1)) = n - k + 1 := by omega
  simpa only [Finset.card_univ, Fintype.card_fin, hcore, hstar] using hcount.trans hW

/-- **Conditional EMC upper bound.** Only the explicitly supplied boundary
chord is unproved. The case `n = r*k-1` uses the existing elementary bound. -/
theorem upper_of_boundaryChord {n r k : ℕ}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : r * k - 1 ≤ n) (hchord : BoundaryChord r k) :
    Bounds.extremal n r k ≤
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  by_cases hlarge : r * k ≤ n
  · apply extremal_le_of_shifted_bound
    exact fun H hs hu hm => shifted_upper_of_boundaryChord hr hk hlarge hchord H hs hu hm
  · have heq : n = r * k - 1 := by omega
    subst n
    exact (Bounds.extremal_le_choose _ _ _).trans (le_max_left _ _)

/-- **Conditional EMC formula**, using the independently proved clique/star lower bound. -/
theorem formula_of_boundaryChord {n r k : ℕ}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : r * k - 1 ≤ n) (hchord : BoundaryChord r k) :
    Bounds.extremal n r k =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) :=
  le_antisymm (upper_of_boundaryChord hr hk hn hchord)
    (Bounds.max_lower_bound n r k (by omega) (by omega) hn)

/-- The original hypergraph upper bound, with no shiftedness or maximality restriction. -/
theorem hypergraph_upper_of_boundaryChord {n r k : ℕ}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : r * k - 1 ≤ n) (hchord : BoundaryChord r k)
    (H : Hypergraph (Fin n)) (hu : ∀ E ∈ H.edgeSet, E.ncard = r)
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  have hfin := card_le_extremal (Bounds.toFinsetFamily H.edgeSet)
    (Bounds.toFinsetFamily_sized _ _ hu)
    (fun h => hm ((Bounds.matching_toFinsetFamily_iff _ _).mp h))
  rw [Bounds.card_toFinsetFamily] at hfin
  exact hfin.trans (upper_of_boundaryChord hr hk hn hchord)

/-- Fully-critical, right-compressed missing families suffice for the entire formula. -/
theorem formula_of_criticalBoundaryChord {n r k : ℕ}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : r * k - 1 ≤ n)
    (hchord : CriticalBoundaryChord r k) :
    Bounds.extremal n r k =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) :=
  formula_of_boundaryChord hr hk hn (boundaryChord_of_critical (by omega) hk hchord)

/-- The original supremum formula in its full stated parameter range, without
importing the specification. The hypothesis is needed only when `k ≥ 2`;
`k = 1` is discharged by the existing theorem. This is a proved implication,
not a proof of the universal chord. -/
theorem original_formula_of_boundaryChord {n r k : ℕ}
    (hr : 3 ≤ r) (hk : 1 ≤ k) (hn : r * k - 1 ≤ n)
    (hchord : 2 ≤ k → BoundaryChord r k) :
    sSup {q : ℕ | ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
      (∀ E ∈ H.edgeSet, E.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧ H.edgeSet.ncard = q} =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  change Bounds.extremal n r k = _
  by_cases hk2 : 2 ≤ k
  · exact formula_of_boundaryChord (by omega) hk2 hn (hchord hk2)
  · have heq : k = 1 := by omega
    subst k
    exact Bounds.formula_k_one n r (by omega)

/-- The same full-range original formula from the fully-critical chord assumption. -/
theorem original_formula_of_criticalBoundaryChord {n r k : ℕ}
    (hr : 3 ≤ r) (hk : 1 ≤ k) (hn : r * k - 1 ≤ n)
    (hchord : 2 ≤ k → CriticalBoundaryChord r k) :
    Bounds.extremal n r k =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) :=
  original_formula_of_boundaryChord hr hk hn
    (fun hk2 => boundaryChord_of_critical (by omega) hk2 (hchord hk2))

end Erdos1020.ChordReduction
