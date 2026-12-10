import Submission.WallResultant
import Submission.RootStrands
import Mathlib
noncomputable section
namespace WallStrands
open Polynomial Finset RootStrands
open scoped BigOperators
attribute [local instance low] Classical.propDecidable
structure Chart where
  I : Set ℝ
  γ : ℝ → ℝ × ℝ
  ordConnected : I.OrdConnected
  continuousOn : ContinuousOn γ I
namespace Chart
def IsGraph (c : Chart) (q : Polynomial (Polynomial ℝ)) : Prop :=
  ∀ t ∈ c.I, (c.γ t).1 = t ∧ (fiber q t).IsRoot (c.γ t).2
def IsVertical (c : Chart) (x₀ : ℝ) : Prop :=
  c.I = Set.univ ∧ ∀ t, c.γ t = (x₀, t)
def Covers (c : Chart) (x y : ℝ) : Prop := ∃ t ∈ c.I, c.γ t = (x, y)
def graph (I : Set ℝ) (hI : I.OrdConnected) (r : ℝ → ℝ) (hr : ContinuousOn r I) : Chart :=
  ⟨I, fun t => (t, r t), hI, continuousOn_id.prodMk hr⟩
def vertical (x₀ : ℝ) : Chart :=
  ⟨Set.univ, fun t => (x₀, t), Set.ordConnected_univ, continuousOn_const.prodMk continuousOn_id⟩
theorem vertical_isVertical (x₀ : ℝ) : (vertical x₀).IsVertical x₀ := ⟨rfl, fun _ => rfl⟩
@[simp] theorem vertical_covers_iff (x₀ x y : ℝ) : (vertical x₀).Covers x y ↔ x₀ = x := by
  constructor
  · rintro ⟨t, _, ht⟩
    exact congrArg Prod.fst ht
  · rintro rfl
    exact ⟨y, Set.mem_univ _, rfl⟩
end Chart
def rank (S : Finset ℝ) (x : ℝ) : ℕ := (S.filter (· < x)).card
theorem rank_mono (S : Finset ℝ) : Monotone (rank S) := fun _ _ h =>
  card_le_card (S.monotone_filter_right fun _ _ hlt => hlt.trans_le h)
def gapIndex (S : Finset ℝ) (x : ℝ) : Fin (S.card + 1) :=
  ⟨rank S x, Nat.lt_succ_of_le (S.card_filter_le _)⟩
def gap (S : Finset ℝ) (j : ℕ) : Set ℝ := {x | x ∉ S ∧ rank S x = j}
theorem mem_gapIndex {S : Finset ℝ} {x : ℝ} (hx : x ∉ S) : x ∈ gap S (gapIndex S x) :=
  ⟨hx, rfl⟩
theorem gap_ordConnected (S : Finset ℝ) (j : ℕ) : (gap S j).OrdConnected := by
  constructor
  intro a ha b hb t ht
  have he : S.filter (· < a) = S.filter (· < b) :=
    eq_of_subset_of_card_le (S.monotone_filter_right fun _ _ h => h.trans_le (ht.1.trans ht.2))
      (hb.2.trans ha.2.symm).le
  constructor
  · intro hS
    have htb : t < b := lt_of_le_of_ne ht.2 (by rintro rfl; exact hb.1 hS)
    have hm : t ∈ S.filter (· < b) := mem_filter.mpr ⟨hS, htb⟩
    rw [← he] at hm
    exact (not_lt_of_ge ht.1) (mem_filter.mp hm).2
  · exact le_antisymm ((rank_mono S ht.2).trans_eq hb.2) (ha.2.ge.trans (rank_mono S ht.1))
structure GapStrands (q : Polynomial (Polynomial ℝ)) (S : Finset ℝ) where
  k : Fin (S.card + 1) → ℕ
  k_le : ∀ j, k j ≤ q.natDegree
  r : (j : Fin (S.card + 1)) → Fin (k j) → ℝ → ℝ
  continuousOn : ∀ j i, ContinuousOn (r j i) (gap S j)
  sorted : ∀ (j : Fin (S.card + 1)) t, t ∈ gap S j → StrictMono (fun i => r j i t)
  roots_iff : ∀ (j : Fin (S.card + 1)) t, t ∈ gap S j →
    ∀ y, (fiber q t).IsRoot y ↔ ∃ i, r j i t = y
theorem gapStrands_of_good_fibers (q : Polynomial (Polynomial ℝ)) (S : Finset ℝ)
    (hgood : ∀ t ∉ S, (fiber q t).natDegree = q.natDegree ∧ (fiber q t).Separable) :
    Nonempty (GapStrands q S) := by
  have H (j : Fin (S.card + 1)) := RootStrands.exists_ordered_roots_map_eval q
    (gap_ordConnected S j).isPreconnected (fun t ht => (hgood t ht.1).1)
    (fun t ht => (hgood t ht.1).2)
  choose k hk r hc horder hroot using H
  exact ⟨⟨k, hk, r, hc, horder, hroot⟩⟩
theorem exists_gap_strands (q : Polynomial (Polynomial ℝ)) {D : ℕ} (hq : Irreducible q)
    (hy : q.natDegree ≠ 0) (hw : WallResultant.Width q D) :
    ∃ S : Finset ℝ, S.card ≤ D + (q.natDegree + q.natDegree) * D ∧
      (∀ t ∉ S, (fiber q t).natDegree = q.natDegree ∧ (fiber q t).Separable) ∧
      Nonempty (GapStrands q S) := by
  obtain ⟨S, hS, hgood⟩ := WallResultant.exists_bad_fibers q hq hy hw
  exact ⟨S, hS, hgood, gapStrands_of_good_fibers q S hgood⟩
namespace GapStrands
variable {q : Polynomial (Polynomial ℝ)} {S : Finset ℝ}
def graph (g : GapStrands q S) (j : Fin (S.card + 1)) (i : Fin (g.k j)) : Chart :=
  Chart.graph (gap S j) (gap_ordConnected S j) (g.r j i) (g.continuousOn j i)
theorem graph_isGraph (g : GapStrands q S) (j : Fin (S.card + 1)) (i : Fin (g.k j)) :
    (g.graph j i).IsGraph q := fun t ht => ⟨rfl, (g.roots_iff j t ht _).mpr ⟨i, rfl⟩⟩
abbrev Index (g : GapStrands q S) := ↥S ⊕ (Σ j : Fin (S.card + 1), Fin (g.k j))
def chart (g : GapStrands q S) : g.Index → Chart
  | .inl x => Chart.vertical x.1
  | .inr ⟨j, i⟩ => g.graph j i
def charts (g : GapStrands q S) : Finset Chart := univ.image g.chart
theorem mem_charts {g : GapStrands q S} {c : Chart} : c ∈ g.charts ↔ ∃ a, g.chart a = c := by
  simp [charts]
theorem card_charts_le (g : GapStrands q S) :
    g.charts.card ≤ S.card + (S.card + 1) * q.natDegree := by
  have hsum : ∑ j, g.k j ≤ (S.card + 1) * q.natDegree := calc
    ∑ j, g.k j ≤ ∑ _j : Fin (S.card + 1), q.natDegree := sum_le_sum fun j _ => g.k_le j
    _ = _ := by simp
  calc
    g.charts.card ≤ Fintype.card g.Index := card_image_le.trans_eq card_univ
    _ ≤ _ := by simpa only [Index, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
                              Fintype.card_coe] using Nat.add_le_add_left hsum S.card
theorem chart_spec (g : GapStrands q S) {c : Chart} (hc : c ∈ g.charts) :
    c.IsGraph q ∨ ∃ x₀ ∈ S, c.IsVertical x₀ := by
  obtain ⟨a, rfl⟩ := mem_charts.mp hc
  rcases a with x | ⟨j, i⟩
  · exact Or.inr ⟨x.1, x.2, Chart.vertical_isVertical _⟩
  · exact Or.inl (g.graph_isGraph j i)
theorem covers_iff (g : GapStrands q S) (x y : ℝ) :
    (∃ c ∈ g.charts, c.Covers x y) ↔ x ∈ S ∨ (fiber q x).IsRoot y := by
  constructor
  · rintro ⟨c, hc, t, ht, he⟩
    obtain ⟨a, rfl⟩ := mem_charts.mp hc
    rcases a with s | ⟨j, i⟩
    · have hx : (s : ℝ) = x := congrArg Prod.fst he
      exact Or.inl (hx ▸ s.2)
    · change (t, g.r j i t) = (x, y) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact Or.inr ((g.roots_iff j _ ht _).mpr ⟨i, rfl⟩)
  · intro h
    by_cases hx : x ∈ S
    · exact ⟨_, mem_charts.mpr ⟨.inl ⟨x, hx⟩, rfl⟩, y, Set.mem_univ _, rfl⟩
    · obtain ⟨i, hi⟩ := (g.roots_iff (gapIndex S x) x (mem_gapIndex hx) y).mp (h.resolve_left hx)
      exact ⟨_, mem_charts.mpr ⟨.inr ⟨gapIndex S x, i⟩, rfl⟩, x, mem_gapIndex hx, Prod.ext rfl hi⟩
end GapStrands
def verticalFibers (q : Polynomial (Polynomial ℝ)) : Finset ℝ := (q.coeff 0).roots.toFinset
theorem card_verticalFibers_le (q : Polynomial (Polynomial ℝ)) {D : ℕ}
    (hw : WallResultant.Width q D) : (verticalFibers q).card ≤ D :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hw 0))
theorem isRoot_iff_mem_verticalFibers (q : Polynomial (Polynomial ℝ)) (hq : q ≠ 0)
    (hy : q.natDegree = 0) (x y : ℝ) : (fiber q x).IsRoot y ↔ x ∈ verticalFibers q := by
  obtain ⟨p, rfl⟩ := natDegree_eq_zero.mp hy
  have hp : p ≠ 0 := fun h => hq (by simp [h])
  simp [fiber, verticalFibers, mem_roots hp, IsRoot.def]
theorem exists_vertical_cover (q : Polynomial (Polynomial ℝ)) {D : ℕ} (hq : q ≠ 0)
    (hy : q.natDegree = 0) (hw : WallResultant.Width q D) :
    ∃ C : Finset Chart, C.card ≤ D ∧ (∀ c ∈ C, ∃ x₀, c.IsVertical x₀) ∧
      ∀ x y, (fiber q x).IsRoot y ↔ ∃ c ∈ C, c.Covers x y := by
  refine ⟨(verticalFibers q).image Chart.vertical, card_image_le.trans (card_verticalFibers_le q hw),
      ?_, ?_⟩
  · intro c hc
    obtain ⟨x, _, rfl⟩ := mem_image.mp hc
    exact ⟨x, Chart.vertical_isVertical x⟩
  · intro x y
    rw [isRoot_iff_mem_verticalFibers q hq hy]
    constructor
    · intro hx
      exact ⟨_, mem_image_of_mem Chart.vertical hx, (Chart.vertical_covers_iff x x y).mpr rfl⟩
    · rintro ⟨c, hc, hxy⟩
      obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hc
      exact (Chart.vertical_covers_iff _ _ _ |>.mp hxy) ▸ hx₀
def badBound (D : ℕ) : ℕ := D + (D + D) * D
def chartBound (D : ℕ) : ℕ := badBound D + (badBound D + 1) * D
theorem chartBound_eq (D : ℕ) : chartBound D = 2 * D^3 + 3 * D^2 + 2 * D := by
  unfold chartBound badBound
  ring
theorem exists_chart_cover (q : Polynomial (Polynomial ℝ)) {D : ℕ} (hq : Irreducible q)
    (hd : q.natDegree ≤ D) (hw : WallResultant.Width q D) :
    ∃ C : Finset Chart, C.card ≤ chartBound D ∧
      (∀ c ∈ C, (q.natDegree ≠ 0 ∧ c.IsGraph q) ∨ ∃ x₀, c.IsVertical x₀) ∧
      ∀ x y, (fiber q x).IsRoot y → ∃ c ∈ C, c.Covers x y := by
  by_cases hy : q.natDegree = 0
  · obtain ⟨C, hC, hkind, hcover⟩ := exists_vertical_cover q hq.ne_zero hy hw
    have hD : D ≤ badBound D := Nat.le_add_right ..
    exact ⟨C, hC.trans (hD.trans (Nat.le_add_right ..)), fun c hc => Or.inr (hkind c hc),
      fun x y => (hcover x y).mp⟩
  · obtain ⟨S, hS, _, ⟨g⟩⟩ := exists_gap_strands q hq hy hw
    have hb : S.card ≤ badBound D := hS.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right D (Nat.add_le_add hd hd)) D)
    refine ⟨g.charts, g.card_charts_le.trans
      (Nat.add_le_add hb (Nat.mul_le_mul (Nat.succ_le_succ hb) hd)), ?_,
      fun x y hxy => (g.covers_iff x y).mpr (Or.inr hxy)⟩
    intro c hc
    obtain h | ⟨x₀, _, h⟩ := g.chart_spec hc
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨x₀, h⟩
end WallStrands
