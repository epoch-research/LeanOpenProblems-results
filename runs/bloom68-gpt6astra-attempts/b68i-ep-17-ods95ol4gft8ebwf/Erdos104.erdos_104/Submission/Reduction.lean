import Submission.Counting

/-!
# Finite reductions for three-rich unit circles

Pair counting controls circles of high richness. A deterministic averaging argument
also thins any bounded-richness family to circles with exactly three retained points.
Neither result asserts the still-missing subquadratic bound for that last case.
-/

namespace Erdos104Aux

open EuclideanGeometry
open scoped BigOperators

open Classical in
/-- The pair budget applies to any finite family of distinct unit circles. -/
theorem circle_family_pair_bound (P : Finset Plane) (C : Finset (Sphere Plane))
    (k : ℕ) (hC : ∀ s ∈ C, s.radius = 1 ∧
      k ≤ (P.filter (fun p => p ∈ s)).card) :
    C.card * k.choose 2 ≤ 2 * P.card.choose 2 := by
  classical
  let pairs := P.powersetCard 2
  let R : Sphere Plane → Finset Plane → Prop := fun s q => ∀ p ∈ q, p ∈ s
  have hlower : ∀ s ∈ C, k.choose 2 ≤ (pairs.bipartiteAbove R s).card := by
    intro s hs
    have hsub : (P.filter (fun p => p ∈ s)).powersetCard 2 ⊆
        pairs.bipartiteAbove R s := by
      intro q hq
      obtain ⟨hqsub, hqcard⟩ := Finset.mem_powersetCard.mp hq
      apply (Finset.mem_bipartiteAbove R).mpr
      refine ⟨Finset.mem_powersetCard.mpr
        ⟨hqsub.trans (Finset.filter_subset _ P), hqcard⟩, ?_⟩
      intro p hp
      exact (Finset.mem_filter.mp (hqsub hp)).2
    calc
      k.choose 2 ≤ (P.filter (fun p => p ∈ s)).card.choose 2 :=
        Nat.choose_le_choose 2 (hC s hs).2
      _ = ((P.filter (fun p => p ∈ s)).powersetCard 2).card :=
        (Finset.card_powersetCard _ _).symm
      _ ≤ (pairs.bipartiteAbove R s).card := Finset.card_le_card hsub
  have hupper : ∀ q ∈ pairs, (C.bipartiteBelow R q).card ≤ 2 := by
    intro q hq
    obtain ⟨a, b, hab, hqeq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hq).2
    have hsub : (↑(C.bipartiteBelow R q) : Set (Sphere Plane)) ⊆
        unitCirclesThrough a b := by
      intro s hs
      obtain ⟨hsC, hsR⟩ := (Finset.mem_bipartiteBelow R).mp hs
      exact ⟨(hC s hsC).1, hsR a (by simp [hqeq]), hsR b (by simp [hqeq])⟩
    calc
      (C.bipartiteBelow R q).card = (↑(C.bipartiteBelow R q) : Set (Sphere Plane)).ncard :=
        (Set.ncard_coe_finset _).symm
      _ ≤ (unitCirclesThrough a b).ncard :=
        Set.ncard_le_ncard hsub (unitCirclesThrough_finite hab)
      _ ≤ 2 := unitCirclesThrough_ncard_le_two hab
  simpa only [pairs, Finset.card_powersetCard, Nat.mul_comm] using
    Finset.card_mul_le_card_mul R hlower hupper

section Thinning

variable {α β : Type*} [DecidableEq α]

/-- Fixing three points of `S` and omitting all its other points leaves every point
outside `S` free. This gives a lower bound on the number of suitable subsets. -/
theorem powerset_exact_three_lower (P S : Finset α) (hSP : S ⊆ P)
    (hS : 3 ≤ S.card) :
    2 ^ (P.card - S.card) ≤
      (P.powerset.filter (fun Q => (Q ∩ S).card = 3)).card := by
  classical
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
  have hinj : Set.InjOn (fun X : Finset α => T ∪ X) ↑(P \ S).powerset := by
    intro X hX Y hY he
    change T ∪ X = T ∪ Y at he
    have hx := Finset.mem_powerset.mp hX
    have hy := Finset.mem_powerset.mp hY
    ext a
    constructor
    · intro ha
      have hau : a ∈ T ∪ Y := by rw [← he]; exact Finset.mem_union_right T ha
      rcases Finset.mem_union.mp hau with hat | hay
      · exact False.elim ((Finset.mem_sdiff.mp (hx ha)).2 (hTS hat))
      · exact hay
    · intro ha
      have hau : a ∈ T ∪ X := by rw [he]; exact Finset.mem_union_right T ha
      rcases Finset.mem_union.mp hau with hat | hax
      · exact False.elim ((Finset.mem_sdiff.mp (hy ha)).2 (hTS hat))
      · exact hax
  have hsub : ((P \ S).powerset.image (fun X => T ∪ X)) ⊆
      P.powerset.filter (fun Q => (Q ∩ S).card = 3) := by
    intro Q hQ
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hQ
    have hx := Finset.mem_powerset.mp hX
    have he : (T ∪ X) ∩ S = T := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hat | hax, has⟩
        · exact hat
        · exact False.elim ((Finset.mem_sdiff.mp (hx hax)).2 has)
      · intro hat
        exact ⟨Or.inl hat, hTS hat⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · exact Finset.union_subset (hTS.trans hSP) (hx.trans Finset.sdiff_subset)
    · simpa only [he] using hT
  calc
    2 ^ (P.card - S.card) = (P \ S).powerset.card := by
      rw [Finset.card_powerset, Finset.card_sdiff_of_subset hSP]
    _ = ((P \ S).powerset.image (fun X => T ∪ X)).card :=
      (Finset.card_image_iff.mpr hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Among subsets of `P`, some subset meets exactly three points of at least a
`2^(-K)` fraction of a labelled family of sets whose sizes lie between three and `K`.
The labels are retained, so this statement does not confuse sets with witness triples. -/
theorem exists_subset_exact_three (P : Finset α) (C : Finset β)
    (U : β → Finset α) (K : ℕ)
    (hU : ∀ c ∈ C, U c ⊆ P ∧ 3 ≤ (U c).card ∧ (U c).card ≤ K) :
    ∃ Q ⊆ P, C.card ≤ 2 ^ K * (C.filter (fun c => (Q ∩ U c).card = 3)).card := by
  classical
  let R : β → Finset α → Prop := fun c Q => (Q ∩ U c).card = 3
  let g : Finset α → ℕ := fun Q => (C.bipartiteBelow R Q).card
  obtain ⟨Q, hQP, hmax⟩ := P.powerset.exists_max_image g
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset P)⟩
  have hlower : ∀ c ∈ C,
      2 ^ P.card ≤ 2 ^ K * (P.powerset.bipartiteAbove R c).card := by
    intro c hc
    obtain ⟨hcP, hc3, hcK⟩ := hU c hc
    have hcard := Finset.card_le_card hcP
    have hpow : 2 ^ P.card ≤ 2 ^ K * 2 ^ (P.card - (U c).card) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact hpow.trans (Nat.mul_le_mul_left _ (powerset_exact_three_lower P (U c) hcP hc3))
  have hsum : C.card * 2 ^ P.card ≤
      2 ^ K * ∑ Q' ∈ P.powerset, g Q' := by
    calc
      C.card * 2 ^ P.card = ∑ _c ∈ C, 2 ^ P.card := by simp
      _ ≤ ∑ c ∈ C, 2 ^ K * (P.powerset.bipartiteAbove R c).card :=
        Finset.sum_le_sum hlower
      _ = 2 ^ K * ∑ c ∈ C, (P.powerset.bipartiteAbove R c).card := by
        rw [Finset.mul_sum]
      _ = 2 ^ K * ∑ Q' ∈ P.powerset, g Q' := by
        rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  have hsum_upper : (∑ Q' ∈ P.powerset, g Q') ≤ P.powerset.card * g Q := by
    simpa using P.powerset.sum_le_card_nsmul g (g Q) hmax
  have hmul : 2 ^ P.card * C.card ≤ 2 ^ P.card * (2 ^ K * g Q) := by
    calc
      2 ^ P.card * C.card = C.card * 2 ^ P.card := Nat.mul_comm _ _
      _ ≤ 2 ^ K * ∑ Q' ∈ P.powerset, g Q' := hsum
      _ ≤ 2 ^ K * (P.powerset.card * g Q) := Nat.mul_le_mul_left _ hsum_upper
      _ = 2 ^ P.card * (2 ^ K * g Q) := by rw [Finset.card_powerset]; ring
  exact ⟨Q, Finset.mem_powerset.mp hQP,
    Nat.le_of_mul_le_mul_left hmul (by positivity)⟩

end Thinning

open Classical in
/-- A finite bounded-richness circle family has a subset of the original points on
which at least a `2^(-K)` fraction of the same distinct circles contain exactly three points. -/
theorem exists_subset_exact_three_circles (P : Finset Plane) (C : Finset (Sphere Plane))
    (K : ℕ) (hC : ∀ s ∈ C,
      3 ≤ (P.filter (fun p => p ∈ s)).card ∧ (P.filter (fun p => p ∈ s)).card ≤ K) :
    ∃ Q ⊆ P, C.card ≤ 2 ^ K *
      (C.filter (fun s => (Q.filter (fun p => p ∈ s)).card = 3)).card := by
  classical
  obtain ⟨Q, hQP, hQ⟩ := exists_subset_exact_three P C
    (fun s => P.filter (fun p => p ∈ s)) K
    (fun s hs => ⟨Finset.filter_subset _ P, hC s hs⟩)
  have he (s : Sphere Plane) : Q ∩ P.filter (fun p => p ∈ s) = Q.filter (fun p => p ∈ s) := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hQP h.1, h.2⟩⟩
  simp_rw [he] at hQ
  exact ⟨Q, hQP, hQ⟩

open Classical in
/-- The distinct unit circles containing exactly three points of `P`. -/
def exactlyThree (P : Finset Plane) : Set (Sphere Plane) :=
  {s | s.radius = 1 ∧ (P.filter (fun p => p ∈ s)).card = 3}

/-- The exactly-three family is a finite subfamily of the rich circles. -/
theorem exactlyThree_finite (P : Finset Plane) : (exactlyThree P).Finite := by
  apply (rich_finite P).subset
  intro s hs
  exact ⟨hs.1, by rw [ncard_points_on_sphere, hs.2]⟩

/-- The number of distinct exactly-three-rich unit circles. -/
noncomputable def exactThreeCount (P : Finset Plane) : ℕ := (exactlyThree P).ncard

/-- A quantitative reduction to exactly-three-rich circles. For large fixed `K`,
the second term is small compared with the quadratic pair budget; the first term
is the exactly-three count of a subset of the original configuration.
This is a reduction, not a subquadratic estimate on that remaining count. -/
theorem rich_count_reduction (P : Finset Plane) (K : ℕ) :
    ∃ Q ⊆ P, (K + 1).choose 2 * (rich P).ncard ≤
      (K + 1).choose 2 * 2 ^ K * exactThreeCount Q + 2 * P.card.choose 2 := by
  classical
  let C := (rich_finite P).toFinset
  let L := C.filter (fun s => (P.filter (fun p => p ∈ s)).card ≤ K)
  let H := C.filter (fun s => ¬ (P.filter (fun p => p ∈ s)).card ≤ K)
  have hC (s : Sphere Plane) (hs : s ∈ C) :
      s.radius = 1 ∧ 3 ≤ (P.filter (fun p => p ∈ s)).card := by
    have hs' := (rich_finite P).mem_toFinset.mp hs
    exact ⟨hs'.1, by simpa only [ncard_points_on_sphere] using hs'.2⟩
  have htail : H.card * (K + 1).choose 2 ≤ 2 * P.card.choose 2 := by
    apply circle_family_pair_bound P H (K + 1)
    intro s hs
    obtain ⟨hsC, hsK⟩ := Finset.mem_filter.mp hs
    exact ⟨(hC s hsC).1, by omega⟩
  obtain ⟨Q, hQP, hQ⟩ := exists_subset_exact_three_circles P L K (by
    intro s hs
    obtain ⟨hsC, hsK⟩ := Finset.mem_filter.mp hs
    exact ⟨(hC s hsC).2, hsK⟩)
  have hsub : (↑(L.filter (fun s => (Q.filter (fun p => p ∈ s)).card = 3)) :
      Set (Sphere Plane)) ⊆ exactlyThree Q := by
    intro s hs
    obtain ⟨hsL, hs3⟩ := Finset.mem_filter.mp hs
    exact ⟨(hC s (Finset.mem_filter.mp hsL).1).1, hs3⟩
  have hcount : (L.filter (fun s => (Q.filter (fun p => p ∈ s)).card = 3)).card ≤
      exactThreeCount Q := by
    exact (Set.ncard_coe_finset _).symm.trans_le
      (Set.ncard_le_ncard hsub (exactlyThree_finite Q))
  have hlow := hQ.trans (Nat.mul_le_mul_left (2 ^ K) hcount)
  have hcard : C.card = L.card + H.card := by
    exact (Finset.card_filter_add_card_filter_not (s := C) _).symm
  have hrich : (rich P).ncard = C.card := Set.ncard_eq_toFinset_card _ (rich_finite P)
  refine ⟨Q, hQP, ?_⟩
  calc
    (K + 1).choose 2 * (rich P).ncard =
        (K + 1).choose 2 * L.card + H.card * (K + 1).choose 2 := by
      rw [hrich, hcard]
      ring
    _ ≤ (K + 1).choose 2 * (2 ^ K * exactThreeCount Q) + 2 * P.card.choose 2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hlow) htail
    _ = (K + 1).choose 2 * 2 ^ K * exactThreeCount Q + 2 * P.card.choose 2 := by ring

end Erdos104Aux
