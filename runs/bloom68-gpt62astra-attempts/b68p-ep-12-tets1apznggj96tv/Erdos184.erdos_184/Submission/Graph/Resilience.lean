import Submission.Graph.RoutesMany

/-!
# Resilience under edge deletion inside an expanding subpart

If `U` is supported inside `Q ⊆ W`, charge a cut of `W` only for the
smaller shore of its restriction to `Q`. The degree budget is compared to
expansion in `Q`, not to the (possibly much smaller) expansion in `W`.
-/

namespace CyclePartition

open Finset

private theorem mem_ins_pair {Q : Vertices} {E : Edges} {x y : ℕ} :
    s(x,y) ∈ ins Q E ↔ s(x,y) ∈ E ∧ x ∈ Q ∧ y ∈ Q := by
  classical
  simp [ins, Sym2.mem_iff]

/-- Taking an edge subset preserves `On`. -/
theorem On.mono_edges {S : Vertices} {E F : Edges} (h : On S E) (hF : F ⊆ E) : On S F :=
  fun {_ _} he => h (hF he)

/-- Restriction puts both endpoints in `Q` and preserves looplessness. -/
theorem On.ins {S : Vertices} {E : Edges} (h : On S E) (Q : Vertices) : On Q (ins Q E) := by
  intro x y he
  obtain ⟨hE, hQ⟩ := mem_ins_pair.mp he
  exact ⟨(h hE).1, hQ⟩

/-- Deleting any set of edges preserves `On`. -/
theorem On.sdiff {S : Vertices} {E : Edges} (h : On S E) (U : Edges) : On S (E \ U) :=
  h.mono_edges sdiff_subset

namespace Resilience

/-- Global incident-degree budgets add, even if the edge sets overlap. -/
theorem incident_union_le {E F : Edges} {d k : ℕ}
    (hE : ∀ v, (Routes.incident E v).card ≤ d) (hF : ∀ v, (Routes.incident F v).card ≤ k)
    (v : ℕ) : (Routes.incident (E ∪ F) v).card ≤ d + k := by
  rw [Routes.incident, filter_union]
  exact (card_union_le ..).trans (Nat.add_le_add (hE v) (hF v))

/-- Restricting the edges to `Q` restricts both shores of the cut to `Q`. -/
theorem cross_ins (A B Q : Vertices) (E : Edges) :
    cross A B (ins Q E) = cross (Q ∩ A) (Q ∩ B) E := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨he, x, hx, y, hy, rfl⟩ := mem_filter.mp he
    obtain ⟨he, hxQ, hyQ⟩ := mem_ins_pair.mp he
    exact mem_filter.mpr ⟨he, x, mem_inter.mpr ⟨hxQ, hx⟩, y, mem_inter.mpr ⟨hyQ, hy⟩, rfl⟩
  · intro he
    obtain ⟨he, x, hx, y, hy, rfl⟩ := mem_filter.mp he
    obtain ⟨hxQ, hx⟩ := mem_inter.mp hx
    obtain ⟨hyQ, hy⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨mem_ins_pair.mpr ⟨he, hxQ, hyQ⟩, x, hx, y, hy, rfl⟩

/-- Discarding external edges does not change cuts with both shores in `W`. -/
theorem cross_ins_of_subset {A B W : Vertices} (hA : A ⊆ W) (hB : B ⊆ W) (E : Edges) :
    cross A B (ins W E) = cross A B E := by
  rw [cross_ins, inter_eq_right.mpr hA, inter_eq_right.mpr hB]

theorem expands_ins_iff {Q W : Vertices} {E : Edges} {s : ℝ} (hQW : Q ⊆ W) :
    Expands Q (ins W E) s ↔ Expands Q E s := by
  have cut (X : Vertices) (hX : X ⊆ Q) :=
    cross_ins_of_subset (hX.trans hQW) ((sdiff_subset : Q \ X ⊆ Q).trans hQW) E
  constructor <;> intro h X hX <;> simpa only [cut X hX] using h X hX

theorem cross_sdiff (A B : Vertices) (E U : Edges) :
    cross A B (E \ U) = cross A B E \ cross A B U := by
  classical
  ext e
  simp only [cross, mem_filter, mem_sdiff]
  by_cases hu : e ∈ U <;> simp [hu, and_assoc]

/-- Charge each crossing edge to an incident vertex on the smaller shore. -/
theorem card_cross_le_degree_mul_min {U : Edges} {D : ℕ}
    (hd : ∀ v, (Routes.incident U v).card ≤ D) (A B : Vertices) :
    (cross A B U).card ≤ D * min A.card B.card := by
  classical
  have shore (X Y : Vertices) : (cross X Y U).card ≤ X.card * D := by
    have sub : cross X Y U ⊆ X.biUnion (Routes.incident U) := by
      intro e he
      obtain ⟨he, x, hx, y, _, rfl⟩ := mem_filter.mp he
      exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨he, Sym2.mem_mk_left x y⟩⟩
    exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun x _ => hd x)
  rw [mul_comm, min_mul_of_nonneg _ _ (Nat.zero_le D)]
  exact le_min (shore A B) (Routes.cross_swap A B U ▸ shore B A)

/-- Every cut of the containing part retains at least half of its actual edge count.
Only the subpart `Q` needs an expansion hypothesis for this cut comparison. -/
theorem cuts_retain_half {Q W : Vertices} {E U : Edges} {a : ℝ} {D : ℕ}
    (hQW : Q ⊆ W) (hQ : Expands Q E a) (hU : U ⊆ ins Q E)
    (hd : ∀ v, (Routes.incident U v).card ≤ D) (hD : (D : ℝ) ≤ a / 2)
    (X : Vertices) (hX : X ⊆ W) :
    ((cross X (W \ X) E).card : ℝ) / 2 ≤ ((cross X (W \ X) (ins W E \ U)).card : ℝ) := by
  classical
  let Y := W \ X
  let m := min ((Q ∩ X).card : ℝ) ((Q \ X).card : ℝ)
  have restrict (F : Edges) : cross X Y (ins Q F) = cross (Q ∩ X) (Q \ X) F := by
    dsimp only [Y]
    rw [cross_ins, ← inter_sdiff_assoc, inter_eq_left.mpr hQW]
  have inside : ins Q U = U := filter_eq_self.mpr fun _ he => (mem_filter.mp (hU he)).2
  have lost : ((cross X Y U).card : ℝ) ≤ D * m := by
    have eq := restrict U
    rw [inside] at eq
    rw [eq]
    dsimp only [m]
    exact_mod_cast card_cross_le_degree_mul_min hd (Q ∩ X) (Q \ X)
  have small : a * m ≤ (cross X Y (ins Q E)).card := by
    rw [restrict]
    simpa only [m, sdiff_inter_self_left] using hQ (Q ∩ X) inter_subset_left
  have sub : cross X Y (ins Q E) ⊆ cross X Y E := filter_subset_filter _ (filter_subset ..)
  have orig : a * m ≤ (cross X Y E).card := small.trans (Nat.cast_le.mpr (card_le_card sub))
  have hm : 0 ≤ m := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have count : ((cross X Y E).card : ℝ) ≤ ((cross X Y E \ cross X Y U).card : ℝ) +
      (cross X Y U).card := by exact_mod_cast card_le_card_sdiff_add_card
  change ((cross X Y E).card : ℝ) / 2 ≤ ((cross X Y (ins W E \ U)).card : ℝ)
  rw [cross_sdiff, cross_ins_of_subset hX (show Y ⊆ W from sdiff_subset)]
  linarith only [count, orig, lost, mul_le_mul_of_nonneg_right hD hm]

/-- Deletion supported inside the stronger expanding part halves at most the
expansion of each part. No relation between `a` and `s` is needed. -/
theorem expands_after_internal_deletion {Q W : Vertices} {E U : Edges} {a s : ℝ} {D : ℕ}
    (hQW : Q ⊆ W) (hQ : Expands Q E a) (hW : Expands W E s) (hU : U ⊆ ins Q E)
    (hd : ∀ v, (Routes.incident U v).card ≤ D) (hD : (D : ℝ) ≤ a / 2) :
    Expands W (ins W E \ U) (s / 2) ∧ Expands Q (ins Q E \ U) (a / 2) := by
  have retain {V : Vertices} {r : ℝ} (hQV : Q ⊆ V) (hex : Expands V E r) :
      Expands V (ins V E \ U) (r / 2) := by
    intro X hX
    linarith only [hex X hX, cuts_retain_half hQV hQ hU hd hD X hX]
  exact ⟨retain hQW hW, retain Subset.rfl hQ⟩

end Resilience
end CyclePartition
