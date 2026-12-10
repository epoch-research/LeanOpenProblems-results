import Submission.Bounds.LowerGeometry

/-!
# Joining high-separated finite configurations

A high-separated union preserves distinct horizontal coordinates and general
position. Its cups, caps, and convex-independent subsets satisfy the corresponding
join bounds, obtained by splitting each subset between the two configurations.

Adapted from prover-31's shared lower-bound development.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos107.LowerGeometry

lemma Cup.mono {S T : Finset ℝ²} (hS : Cup S) (hTS : T ⊆ S) : Cup T := by
  intro a ha b hb c hc hab hbc
  exact hS a (hTS ha) b (hTS hb) c (hTS hc) hab hbc

lemma Cap.mono {S T : Finset ℝ²} (hS : Cap S) (hTS : T ⊆ S) : Cap T := by
  intro a ha b hb c hc hab hbc
  exact hS a (hTS ha) b (hTS hb) c (hTS hc) hab hbc

/-- Horizontally separated configurations are disjoint. -/
lemma HighSeparated.disjoint {A B : Finset ℝ²} (hs : HighSeparated A B) :
    Disjoint A B := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hpA hpB
  exact lt_irrefl (p 0) (hs.left p hpA p hpB)

/-- The cardinalities of high-separated configurations add. -/
lemma HighSeparated.card_union {A B : Finset ℝ²} (hs : HighSeparated A B) :
    (A ∪ B).card = A.card + B.card :=
  Finset.card_union_of_disjoint hs.disjoint

/-- Distinct horizontal coordinates are preserved by a high-separated union. -/
lemma HighSeparated.xDistinct_union {A B : Finset ℝ²} (hs : HighSeparated A B)
    (hXA : XDistinct A) (hXB : XDistinct B) : XDistinct (A ∪ B) := by
  intro p hp q hq hpq
  rcases Finset.mem_union.mp hp with hpA | hpB <;>
    rcases Finset.mem_union.mp hq with hqA | hqB
  · exact hXA hpA hqA hpq
  · exact ((hs.left p hpA q hqB).ne hpq).elim
  · exact ((hs.left q hqA p hpB).ne hpq.symm).elim
  · exact hXB hpB hqB hpq

/-- Ordered general position is preserved by a high-separated union. -/
lemma HighSeparated.orderedGeneral_union {A B : Finset ℝ²} (hs : HighSeparated A B)
    (hGA : OrderedGeneral A) (hGB : OrderedGeneral B) : OrderedGeneral (A ∪ B) := by
  intro p hp q hq r hr hpq hqr
  rcases Finset.mem_union.mp hp with hpA | hpB <;>
    rcases Finset.mem_union.mp hq with hqA | hqB <;>
    rcases Finset.mem_union.mp hr with hrA | hrB
  · exact hGA p hpA q hqA r hrA hpq hqr
  · exact (hs.left_turn p hpA q hqA r hrB hpq).ne'
  · exact (lt_asymm hqr (hs.left r hrA q hqB)).elim
  · exact (hs.right_turn p hpA q hqB r hrB hqr).ne
  · exact (lt_asymm hpq (hs.left q hqA p hpB)).elim
  · exact (lt_asymm hpq (hs.left q hqA p hpB)).elim
  · exact (lt_asymm hqr (hs.left r hrA q hqB)).elim
  · exact hGB p hpB q hqB r hrB hpq hqr

/-- Any subset of a high-separated union splits into its two intersections. -/
lemma HighSeparated.card_split {A B T : Finset ℝ²} (hs : HighSeparated A B)
    (hT : T ⊆ A ∪ B) : T.card = (T ∩ A).card + (T ∩ B).card := by
  classical
  have hsplit : T = (T ∩ A) ∪ (T ∩ B) := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hT]
  calc
    T.card = ((T ∩ A) ∪ (T ∩ B)).card := congrArg Finset.card hsplit
    _ = (T ∩ A).card + (T ∩ B).card :=
      Finset.card_union_of_disjoint
        (hs.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right)

/-- A cup meeting the left configuration has at most one point on the right. -/
lemma Cup.card_inter_right_le_one {A B T : Finset ℝ²} (hT : Cup T)
    (hs : HighSeparated A B) (hXB : XDistinct B) (hA : (T ∩ A).Nonempty) :
    (T ∩ B).card ≤ 1 := by
  classical
  obtain ⟨p, hp⟩ := hA
  obtain ⟨hpT, hpA⟩ := Finset.mem_inter.mp hp
  apply Finset.card_le_one.mpr
  intro q hq r hr
  obtain ⟨hqT, hqB⟩ := Finset.mem_inter.mp hq
  obtain ⟨hrT, hrB⟩ := Finset.mem_inter.mp hr
  apply hXB hqB hrB
  by_contra hqr
  rcases lt_or_gt_of_ne hqr with hqr | hrq
  · exact lt_asymm
      (hT p hpT q hqT r hrT (hs.left p hpA q hqB) hqr)
      (hs.right_turn p hpA q hqB r hrB hqr)
  · exact lt_asymm
      (hT p hpT r hrT q hqT (hs.left p hpA r hrB) hrq)
      (hs.right_turn p hpA r hrB q hqB hrq)

/-- A cap meeting the right configuration has at most one point on the left. -/
lemma Cap.card_inter_left_le_one {A B T : Finset ℝ²} (hT : Cap T)
    (hs : HighSeparated A B) (hXA : XDistinct A) (hB : (T ∩ B).Nonempty) :
    (T ∩ A).card ≤ 1 := by
  classical
  obtain ⟨r, hr⟩ := hB
  obtain ⟨hrT, hrB⟩ := Finset.mem_inter.mp hr
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpT, hpA⟩ := Finset.mem_inter.mp hp
  obtain ⟨hqT, hqA⟩ := Finset.mem_inter.mp hq
  apply hXA hpA hqA
  by_contra hpq
  rcases lt_or_gt_of_ne hpq with hpq | hqp
  · exact lt_asymm
      (hs.left_turn p hpA q hqA r hrB hpq)
      (hT p hpT q hqT r hrT hpq (hs.left q hqA r hrB))
  · exact lt_asymm
      (hs.left_turn q hqA p hpA r hrB hqp)
      (hT q hqT p hpT r hrT hqp (hs.left p hpA r hrB))

/-- The left part of a mixed convex-independent subset is a cup. -/
lemma ConvexSet.cup_inter_left {A B T : Finset ℝ²} (hT : ConvexSet T)
    (hs : HighSeparated A B) (hB : (T ∩ B).Nonempty) : Cup (T ∩ A) := by
  classical
  obtain ⟨r, hr⟩ := hB
  obtain ⟨hrT, hrB⟩ := Finset.mem_inter.mp hr
  intro p hp q hq s hs' hpq hqs
  obtain ⟨hpT, hpA⟩ := Finset.mem_inter.mp hp
  obtain ⟨hqT, hqA⟩ := Finset.mem_inter.mp hq
  obtain ⟨hsT, _⟩ := Finset.mem_inter.mp hs'
  have hprod := hT.orient_middle hpT hqT hsT hpT hrT hpq hqs hpq
    (hs.left q hqA r hrB)
  have hpos := hs.left_turn p hpA q hqA r hrB hpq
  rcases mul_pos_iff.mp hprod with h | h
  · exact h.1
  · exact (lt_asymm hpos h.2).elim

/-- The right part of a mixed convex-independent subset is a cap. -/
lemma ConvexSet.cap_inter_right {A B T : Finset ℝ²} (hT : ConvexSet T)
    (hs : HighSeparated A B) (hA : (T ∩ A).Nonempty) : Cap (T ∩ B) := by
  classical
  obtain ⟨p, hp⟩ := hA
  obtain ⟨hpT, hpA⟩ := Finset.mem_inter.mp hp
  intro q hq r hr s hs' hqr hrs
  obtain ⟨hqT, _⟩ := Finset.mem_inter.mp hq
  obtain ⟨hrT, hrB⟩ := Finset.mem_inter.mp hr
  obtain ⟨hsT, hsB⟩ := Finset.mem_inter.mp hs'
  have hprod := hT.orient_middle hqT hrT hsT hpT hsT hqr hrs
    (hs.left p hpA r hrB) hrs
  have hneg := hs.right_turn p hpA r hrB s hsB hrs
  rcases mul_pos_iff.mp hprod with h | h
  · exact (lt_asymm h.2 hneg).elim
  · exact h.1

/-- Cup size bounds for a high-separated union. -/
theorem join_cup_size_bound {A B : Finset ℝ²} {a a' : ℕ}
    (hs : HighSeparated A B) (hXB : XDistinct B)
    (hCA : SizeBound Cup a A) (hCB : SizeBound Cup a' B) :
    SizeBound Cup (max (a + 1) a') (A ∪ B) := by
  classical
  intro T hT hCup
  by_cases hA : (T ∩ A).Nonempty
  · have hleft := hCA (T ∩ A) Finset.inter_subset_right
      (hCup.mono Finset.inter_subset_left)
    have hright := hCup.card_inter_right_le_one hs hXB hA
    calc
      T.card = (T ∩ A).card + (T ∩ B).card := hs.card_split hT
      _ ≤ a + 1 := Nat.add_le_add hleft hright
      _ ≤ max (a + 1) a' := le_max_left _ _
  · have hTB : T ⊆ B := by
      intro p hp
      rcases Finset.mem_union.mp (hT hp) with hpA | hpB
      · exact (hA ⟨p, Finset.mem_inter.mpr ⟨hp, hpA⟩⟩).elim
      · exact hpB
    exact (hCB T hTB hCup).trans (le_max_right _ _)

/-- Cap size bounds for a high-separated union. -/
theorem join_cap_size_bound {A B : Finset ℝ²} {b b' : ℕ}
    (hs : HighSeparated A B) (hXA : XDistinct A)
    (hDA : SizeBound Cap b A) (hDB : SizeBound Cap b' B) :
    SizeBound Cap (max b (b' + 1)) (A ∪ B) := by
  classical
  intro T hT hCap
  by_cases hB : (T ∩ B).Nonempty
  · have hleft := hCap.card_inter_left_le_one hs hXA hB
    have hright := hDB (T ∩ B) Finset.inter_subset_right
      (hCap.mono Finset.inter_subset_left)
    calc
      T.card = (T ∩ A).card + (T ∩ B).card := hs.card_split hT
      _ ≤ 1 + b' := Nat.add_le_add hleft hright
      _ = b' + 1 := Nat.add_comm _ _
      _ ≤ max b (b' + 1) := le_max_right _ _
  · have hTA : T ⊆ A := by
      intro p hp
      rcases Finset.mem_union.mp (hT hp) with hpA | hpB
      · exact hpA
      · exact (hB ⟨p, Finset.mem_inter.mpr ⟨hp, hpB⟩⟩).elim
    exact (hDA T hTA hCap).trans (le_max_left _ _)

/-- Convex-subset size bounds for a high-separated union. -/
theorem join_convex_size_bound {A B : Finset ℝ²} {a b' c c' : ℕ}
    (hs : HighSeparated A B)
    (hCA : SizeBound Cup a A) (hDB : SizeBound Cap b' B)
    (hKA : SizeBound ConvexSet c A) (hKB : SizeBound ConvexSet c' B) :
    SizeBound ConvexSet (max (max c c') (a + b')) (A ∪ B) := by
  classical
  intro T hT hConv
  by_cases hA : (T ∩ A).Nonempty
  · by_cases hB : (T ∩ B).Nonempty
    · have hleft := hCA (T ∩ A) Finset.inter_subset_right
        (hConv.cup_inter_left hs hB)
      have hright := hDB (T ∩ B) Finset.inter_subset_right
        (hConv.cap_inter_right hs hA)
      calc
        T.card = (T ∩ A).card + (T ∩ B).card := hs.card_split hT
        _ ≤ a + b' := Nat.add_le_add hleft hright
        _ ≤ max (max c c') (a + b') := le_max_right _ _
    · have hTA : T ⊆ A := by
        intro p hp
        rcases Finset.mem_union.mp (hT hp) with hpA | hpB
        · exact hpA
        · exact (hB ⟨p, Finset.mem_inter.mpr ⟨hp, hpB⟩⟩).elim
      exact (hKA T hTA hConv).trans ((le_max_left c c').trans (le_max_left _ _))
  · have hTB : T ⊆ B := by
      intro p hp
      rcases Finset.mem_union.mp (hT hp) with hpA | hpB
      · exact (hA ⟨p, Finset.mem_inter.mpr ⟨hp, hpA⟩⟩).elim
      · exact hpB
    exact (hKB T hTB hConv).trans ((le_max_right c c').trans (le_max_left _ _))

/-- All three subset-size bounds for the union of high-separated configurations. -/
theorem join_size_bounds {A B : Finset ℝ²} {a a' b b' c c' : ℕ}
    (hs : HighSeparated A B) (hXA : XDistinct A) (hXB : XDistinct B)
    (hCA : SizeBound Cup a A) (hCB : SizeBound Cup a' B)
    (hDA : SizeBound Cap b A) (hDB : SizeBound Cap b' B)
    (hKA : SizeBound ConvexSet c A) (hKB : SizeBound ConvexSet c' B) :
    SizeBound Cup (max (a + 1) a') (A ∪ B) ∧
    SizeBound Cap (max b (b' + 1)) (A ∪ B) ∧
    SizeBound ConvexSet (max (max c c') (a + b')) (A ∪ B) := by
  exact ⟨join_cup_size_bound hs hXB hCA hCB,
    join_cap_size_bound hs hXA hDA hDB,
    join_convex_size_bound hs hCA hDB hKA hKB⟩

end Erdos107.LowerGeometry
