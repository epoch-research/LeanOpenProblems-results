import Submission.EG.HeavyLedger

/-! # Rounding a cut of a block to a cut of its cores

`cut_estimates` is scale-free. It charges the minority vertices only once in
each of two alternative estimates. In the second estimate the heavy edge
count is in the original graph; all edges of this pair survive in `residual`.
-/

namespace EG.Heavy
open Cores

/-- Number of vertices that change sides when every core in `K` goes to its
majority side. Ties do not affect the count. -/
def minorities (K : Finset VSet) (X Y : VSet) : ℕ :=
  ∑ A ∈ K, min (A ∩ X).card (A ∩ Y).card

private theorem trace_disjoint {K : Finset VSet} (hd : (K : Set VSet).PairwiseDisjoint id) (X : VSet) :
    (K : Set VSet).PairwiseDisjoint fun A => A ∩ X :=
  fun _ ha _ hb hn => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hd ha hb hn)

private theorem trace_card {K : Finset VSet} (hd : (K : Set VSet).PairwiseDisjoint id)
    {X : VSet} (hx : X ⊆ support K) : ∑ A ∈ K, (A ∩ X).card = X.card := by
  rw [← Finset.card_biUnion (trace_disjoint hd X)]
  apply congrArg Finset.card
  apply Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  intro x h
  obtain ⟨A, ha, hA⟩ := mem_support.mp (hx h)
  exact Finset.mem_biUnion.mpr ⟨A, ha, Finset.mem_inter.mpr ⟨hA, h⟩⟩

private theorem diff_eq_trace {A D : VSet} (ha : A ⊆ D) (X : VSet) : A \ X = A ∩ (D \ X) := by
  rw [← Finset.inter_sdiff_assoc, Finset.inter_eq_left.mpr ha]

private theorem sum_cross_le {K : Finset VSet} (hd : (K : Set VSet).PairwiseDisjoint id)
    (J : Edges) (X Y : VSet) : ∑ A ∈ K, cross J (A ∩ X) (A ∩ Y) ≤ cross J X Y := by
  calc
    _ ≤ ∑ A ∈ K, cross J (A ∩ X) Y :=
      Finset.sum_le_sum fun _ _ => cross_mono (Finset.Subset.refl _) Finset.inter_subset_right
    _ = cross J (K.biUnion fun A => A ∩ X) Y := (Finset.sum_biUnion (trace_disjoint hd X)).symm
    _ ≤ _ := cross_mono (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right) (Finset.Subset.refl _)

/-- Each core contributes its own cut expansion, with no duplicate edge charge. -/
theorem minorities_bound {K : Finset VSet} {J : Edges} {g : ℝ} (hd : (K : Set VSet).PairwiseDisjoint id)
    (he : ∀ A ∈ K, Expands J A g) (X : VSet) :
    let Y := support K \ X
    g * minorities K X Y ≤ (cross J X Y : ℝ) := by
  let Y := support K \ X
  change g * minorities K X Y ≤ _
  calc
    _ = ∑ A ∈ K, g * (min (A ∩ X).card (A ∩ Y).card : ℕ) := by simp [minorities, Finset.mul_sum]
    _ ≤ ∑ A ∈ K, (cross J (A ∩ X) (A ∩ Y) : ℝ) := by
      apply Finset.sum_le_sum
      intro A ha
      simpa only [Finset.sdiff_inter_self_left, diff_eq_trace (subset_support ha) X, Y] using
        he A ha (A ∩ X) Finset.inter_subset_left
    _ ≤ _ := by exact_mod_cast sum_cross_le hd J X Y

/-- If the rounded smaller side cannot have disappeared, then both colors are
represented. A core goes to `X` in a tie. -/
private theorem mixed_majorities {K : Finset VSet} {X Y : VSet} (hd : (K : Set VSet).PairwiseDisjoint id)
    (hx : X ⊆ support K) (hy : Y ⊆ support K) (hw : minorities K X Y < min X.card Y.card) :
    (∃ A ∈ K, (A ∩ Y).card ≤ (A ∩ X).card) ∧ (∃ B ∈ K, ¬ (B ∩ Y).card ≤ (B ∩ X).card) := by
  constructor
  · by_contra! hn
    have h : minorities K X Y = X.card := (Finset.sum_congr rfl (fun A hA =>
      min_eq_left (le_of_lt (hn A hA)))).trans (trace_card hd hx)
    omega
  · by_contra! hn
    have h : minorities K X Y = Y.card := (Finset.sum_congr rfl (fun A hA =>
      min_eq_right (hn A hA))).trans (trace_card hd hy)
    omega

private theorem cross_le_mul (J : Edges) (A B : VSet) : cross J A B ≤ A.card * B.card :=
  Finset.sum_le_card_nsmul A _ _ fun _ _ => Finset.card_le_card (Finset.filter_subset ..)

private theorem split_cross (J : Edges) (A B X : VSet) :
    cross J A B = cross J (A ∩ X) B + cross J (A \ X) B :=
  (Finset.sum_inter_add_sum_sdiff A X _).symm

/-- Charging up to `n` lost edges at each misplaced endpoint is valid without
any degree regularity. -/
private theorem cross_loss (J : Edges) {A B : VSet} {n : ℕ} (hA : A.card ≤ n) (hB : B.card ≤ n)
    (X Y : VSet) : cross J A B ≤ cross J X Y + n * ((A \ X).card + (B \ Y).card) := by
  have hsplit : cross J (A ∩ X) B = cross J (A ∩ X) (B ∩ Y) + cross J (A ∩ X) (B \ Y) := by
    rw [cross_comm J (A ∩ X) B, split_cross J B (A ∩ X) Y, cross_comm J (B ∩ Y), cross_comm J (B \ Y)]
  have h1 := cross_mono (E := J) (Finset.inter_subset_right (s₁ := A) (s₂ := X))
    (Finset.inter_subset_right (s₁ := B) (s₂ := Y))
  have h2 : cross J (A \ X) B ≤ n * (A \ X).card := by
    rw [Nat.mul_comm n]
    exact (cross_le_mul ..).trans (Nat.mul_le_mul_left _ hB)
  have h3 : cross J (A ∩ X) (B \ Y) ≤ n * (B \ Y).card :=
    (cross_le_mul ..).trans (Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_left).trans hA))
  rw [split_cross J A B X, hsplit, Nat.mul_add]; omega

variable {S A B I X : VSet} {E U : Edges} {C : Finset VSet} {q h g : ℝ}

/-- In particular the heavy-pair count is unchanged by removing `F ∪ U`. -/
theorem cross_pair_eq (hc : Family S E h C) (hU : U ⊆ interiors E C) (hadj : (graph E C q).Adj A B) :
    cross (residual E C q U) A B = cross E A B := by
  apply Finset.sum_congr rfl
  intro x hx
  apply congrArg Finset.card
  ext y
  simp only [nbr, Finset.mem_filter]
  exact and_congr_right fun hy => ⟨fun he => residual_subset he,
    pair_survives hc hU hadj.1 hadj.2.1 hadj.2.2.1 hadj.reachable hx hy⟩

/-- If moving the minorities does not empty a side, a heavy pair crosses the
rounded cut. On moving its endpoints back at most `|S| * w` edges are lost. -/
theorem rounded_pair_bound (hc : Family S E h C) (hU : U ⊆ interiors E C)
    (hx : X ⊆ support (component E C q I)) :
    let K := component E C q I
    let Y := support K \ X
    minorities K X Y < min X.card Y.card →
      q ≤ (cross (residual E C q U) X Y : ℝ) + S.card * (minorities K X Y : ℝ) := by
  let K := component E C q I
  let Y := support K \ X
  let R := residual E C q U
  change minorities K X Y < min X.card Y.card → q ≤ (cross R X Y : ℝ) + S.card * (minorities K X Y : ℝ)
  intro hw
  have hd : (K : Set VSet).PairwiseDisjoint id := component_disjoint hc
  obtain ⟨hl, hr⟩ := mixed_majorities hd hx (Finset.sdiff_subset : Y ⊆ support K) hw
  obtain ⟨A, ha, B, hb, hPA, hnPB, hab⟩ := component_boundary (P := fun T => (T ∩ Y).card ≤ (T ∩ X).card) hl hr
  have hw' : (A ∩ Y).card + (B ∩ X).card ≤ minorities K X Y := by
    calc
      _ = ∑ T ∈ {A, B}, min (T ∩ X).card (T ∩ Y).card := by
        rw [Finset.sum_pair hab.2.2.1, min_eq_right hPA, min_eq_left (le_of_lt (lt_of_not_ge hnPB))]
      _ ≤ _ := Finset.sum_le_sum_of_subset
        (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb) : ({A, B} : Finset VSet) ⊆ K)
  have loss := cross_loss R (Finset.card_le_card (hc.sub A hab.1)) (Finset.card_le_card (hc.sub B hab.2.1)) X Y
  have heq : B \ Y = B ∩ X := (diff_eq_trace (subset_support hb) Y).trans
    (congrArg (B ∩ ·) (Finset.sdiff_sdiff_eq_self hx))
  rw [heq, diff_eq_trace (subset_support ha) X] at loss
  calc
    q ≤ (cross E A B : ℝ) := hab.2.2.2
    _ = (cross R A B : ℝ) := by rw [← cross_pair_eq hc hU hab]
    _ ≤ _ := by exact_mod_cast loss.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw') _)

/-- The two cut certificates, with no asymptotics and an arbitrary surviving
internal expansion `g`. The first uses only surviving interiors; the second
uses only inter-core edges of one heavy pair. -/
theorem cut_estimates (hc : Family S E h C) (hU : U ⊆ interiors E C)
    (he : ∀ B ∈ C, Expands (inside E B \ U) B g) (hx : X ⊆ support (component E C q I)) :
    let K := component E C q I
    let Y := support K \ X
    let w := minorities K X Y
    let k : ℝ := cross (residual E C q U) X Y
    g * w ≤ k ∧ (w < min X.card Y.card → q ≤ k + S.card * (w : ℝ)) := by
  refine ⟨minorities_bound (component_disjoint hc) ?_ X, rounded_pair_bound hc hU hx⟩
  intro B hb
  have hbC := (mem_component.mp hb).1
  exact expands_of_local_edges (he B hbC) (fun _ _ _ _ h => core_supply_subset hbC h)

end EG.Heavy
