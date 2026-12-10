import Mathlib

/-! # Pruning a symmetric nonnegative weighted graph -/

namespace Erdos571.Reg

open scoped BigOperators

variable {V : Type*}

open scoped Classical in
noncomputable def wt (G : SimpleGraph V) (x y : V) : ℝ :=
  if G.Adj x y then 1 else 0

def deg (w : V → V → ℝ) (A : Finset V) (x : V) : ℝ :=
  ∑ y ∈ A, w x y

def cnt (w : V → V → ℝ) (A B : Finset V) : ℝ :=
  ∑ x ∈ A, deg w B x

theorem wt_symm (G : SimpleGraph V) (x y : V) : wt G x y = wt G y x := by
  by_cases h : G.Adj x y
  · simp [wt, h, h.symm]
  · have h' : ¬ G.Adj y x := fun hy => h hy.symm
    simp [wt, h, h']

theorem wt_nonneg (G : SimpleGraph V) (x y : V) : 0 ≤ wt G x y := by
  unfold wt
  split <;> norm_num

theorem deg_nonneg (w : V → V → ℝ) (hn : ∀ x y, 0 ≤ w x y) (A : Finset V) (x : V) :
    0 ≤ deg w A x := Finset.sum_nonneg fun y _ => hn x y

theorem deg_mono (w : V → V → ℝ) (hn : ∀ x y, 0 ≤ w x y) {A B : Finset V}
    (hAB : A ⊆ B) (x : V) : deg w A x ≤ deg w B x :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun y _ _ => hn x y

theorem cnt_nonneg (w : V → V → ℝ) (hn : ∀ x y, 0 ≤ w x y) (A B : Finset V) :
    0 ≤ cnt w A B := Finset.sum_nonneg fun x _ => deg_nonneg w hn B x

theorem cnt_comm (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (A B : Finset V) :
    cnt w A B = cnt w B A := by
  unfold cnt deg
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hs x y

@[simp] theorem cnt_singleton_left (w : V → V → ℝ) (x : V) (S : Finset V) :
    cnt w {x} S = deg w S x := by simp [cnt]

theorem cnt_sdiff_left (w : V → V → ℝ) [DecidableEq V] {X S : Finset V} (hXS : X ⊆ S)
    (B : Finset V) : cnt w (S \ X) B + cnt w X B = cnt w S B := Finset.sum_sdiff hXS

/-- The two counts of pairs touching the deleted vertices overlap precisely on `X × X`. -/
theorem cnt_sdiff (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) [DecidableEq V]
    {X S : Finset V} (hXS : X ⊆ S) :
    cnt w S S - cnt w (S \ X) (S \ X) = 2 * cnt w X S - cnt w X X := by
  have h₁ := cnt_sdiff_left w hXS S
  have h₂ := cnt_sdiff_left w hXS (S \ X)
  have h₃ := cnt_sdiff_left w hXS X
  rw [cnt_comm w hs S (S \ X)] at h₂
  rw [cnt_comm w hs (S \ X) X, cnt_comm w hs S X] at h₃
  linarith only [h₁, h₂, h₃]

theorem loss_le (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hn : ∀ x y, 0 ≤ w x y)
    [DecidableEq V] {X S : Finset V} (hXS : X ⊆ S) :
    cnt w S S - cnt w (S \ X) (S \ X) ≤ 2 * cnt w X S := by
  rw [cnt_sdiff w hs hXS]
  exact sub_le_self _ (cnt_nonneg w hn X X)

/-- Deleting a vertex of degree below `p` preserves the strict density hypothesis. -/
theorem exists_pruned (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x)
    (hn : ∀ x y, 0 ≤ w x y) (S : Finset V) (p : ℝ) (h : cnt w S S > 2 * p * S.card) :
    ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧ ∀ x ∈ T, p ≤ deg w T x := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hgood : ∀ x ∈ S, p ≤ deg w S x
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
        rintro rfl
        simp [cnt] at h)
      exact ⟨S, Finset.Subset.rfl, hne, hgood⟩
    · push Not at hgood
      obtain ⟨x, hx, hlow⟩ := hgood
      have hloss : cnt w S S - cnt w (S.erase x) (S.erase x) ≤ 2 * deg w S x := by
        simpa only [Finset.sdiff_singleton_eq_erase, cnt_singleton_left] using
          loss_le w hs hn (Finset.singleton_subset_iff.mpr hx)
      have hc : ((S.erase x).card : ℝ) + 1 = S.card := by
        exact_mod_cast Finset.card_erase_add_one hx
      have h' : cnt w (S.erase x) (S.erase x) > 2 * p * (S.erase x).card := by
        rw [← hc] at h
        linarith only [h, hloss, hlow]
      obtain ⟨T, hT, hne, hdeg⟩ := ih (S.erase x) (Finset.erase_ssubset hx) h'
      exact ⟨T, hT.trans (Finset.erase_subset x S), hne, hdeg⟩

theorem deg_wt_eq (G : SimpleGraph V) (T : Finset V) (x : T)
    [Fintype ((G.induce (T : Set V)).neighborSet x)] :
    deg (wt G) T x = ((G.induce (T : Set V)).degree x : ℝ) := by
  rw [deg, ← Finset.sum_coe_sort T (wt G x)]
  simp only [wt, Finset.sum_boole, SimpleGraph.degree]
  congr 2
  ext y
  simp

theorem deg_wt_univ (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x : V) :
    deg (wt G) Finset.univ x = (G.degree x : ℝ) := by
  rw [SimpleGraph.degree_eq_sum_if_adj]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y <;> simp [wt, h]

theorem cnt_univ (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    cnt (wt G) Finset.univ Finset.univ = 2 * (G.edgeFinset.card : ℝ) := by
  calc
    cnt (wt G) Finset.univ Finset.univ = ∑ x : V, (G.degree x : ℝ) :=
      Finset.sum_congr rfl fun x _ => deg_wt_univ G x
    _ = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges

end Erdos571.Reg
