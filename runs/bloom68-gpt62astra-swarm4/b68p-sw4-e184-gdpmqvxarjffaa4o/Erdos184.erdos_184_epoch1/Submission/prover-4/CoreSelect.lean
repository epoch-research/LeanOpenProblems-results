import Submission.CoreSeed
import Submission.CoreGrow
import Submission.ScaleGrowth

/-! # Selecting a cut-dense core with few heavy outsiders -/

namespace EG184

open Classical in
/-- A graph above the edge-density threshold has a large cut-dense core. Apart from a
controlled set of outsiders, few edges cross into the core. -/
theorem select_core (K Nmin : ℕ) : ∃ N : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      N ≤ Fintype.card V →
      (Fintype.card V) ^ 2 ≤ (orderScale (Fintype.card V)) ^ 8 * G.edgeFinset.card →
      ∃ (C H : Finset V) (t : ℕ), 100 ≤ t ∧ Nmin + (100 * t) ^ K ≤ C.card ∧
        Fintype.card V ≤ t * C.card ∧ CutDense (G.induce (C : Set V)) t ∧
        H ⊆ Cᶜ ∧ H.card ≤ (200 ^ 1024) * C.card ∧ t ^ 80 * cross G (Cᶜ \ H) C ≤ C.card ^ 2 := by
  classical
  obtain ⟨M, hM⟩ := scale_growth K Nmin
  refine ⟨M + 1, ?_⟩
  intro V _ _ G hN hm
  let n := Fintype.card V
  let t₀ := (orderScale n) ^ 8
  let t (j : ℕ) := t₀ ^ (200 ^ j)
  let A : ℕ := 200 ^ 1024
  have hpow (e : ℕ) : 0 < (200 : ℕ) ^ e := Nat.pow_pos (by decide : 0 < 200)
  have ht₀ : 100 ≤ t₀ := calc
    100 ≤ 1024 := by decide
    _ ≤ orderScale n := Nat.le_add_right ..
    _ ≤ t₀ := Nat.le_pow (by decide : 0 < 8)
  obtain ⟨C₀, hne, hseed, hd₀⟩ := exists_dense_seed G t₀ ((Nat.zero_lt_succ M).trans_le hN) hm
  -- At depth j the cardinality has grown by at least A^j and the parameter is t j.
  let candidates : Set (Finset V) :=
    {C | ∃ j : ℕ, A ^ j * C₀.card ≤ C.card ∧ DenseOn G C (t j)}
  have h₀ : C₀ ∈ candidates :=
    ⟨0, by rw [pow_zero, one_mul], by simpa only [t, pow_zero, pow_one] using hd₀⟩
  obtain ⟨C, ⟨j, hcard, hd⟩, hmax⟩ :=
    candidates.exists_max_image Finset.card candidates.toFinite ⟨C₀, h₀⟩
  have hj : A ^ j ≤ t₀ := Nat.le_of_mul_le_mul_right ((hcard.trans C.card_le_univ).trans hseed)
    (Finset.card_pos.mpr hne)
  have h₀C : C₀.card ≤ C.card := hmax C₀ h₀
  have ht : t₀ ≤ t j := Nat.le_pow (hpow j)
  have hsize : n ≤ t j * C.card := hseed.trans (Nat.mul_le_mul ht h₀C)
  -- The depth bound hj pays for the final size requirement already in the seed.
  have hbudget : Nmin + (100 * t j) ^ K ≤ C₀.card := by
    apply Nat.le_of_mul_le_mul_right (c := t₀) _ ((by decide : 0 < 100).trans_le ht₀)
    calc
      _ ≤ n := hM n (Nat.le_of_succ_le hN) j hj
      _ ≤ t₀ * C₀.card := hseed
      _ = C₀.card * t₀ := Nat.mul_comm ..
  let H := heavySet G C (t j)
  have ht₂ : 2 ≤ t j := (by decide : 2 ≤ 100).trans (ht₀.trans ht)
  refine ⟨C, H, t j, ht₀.trans ht, hbudget.trans h₀C, hsize, hd.cutDense_induce,
    Finset.filter_subset _ _, ?_, light_edges ht₂ hsize⟩
  -- If H were too large, adjoining it would give a larger candidate at depth j+1.
  change H.card ≤ A * C.card
  by_contra hH
  let D := C ∪ H
  have hHD : H.card ≤ D.card := Finset.card_le_card Finset.subset_union_right
  have hD : D ∈ candidates := by
    refine ⟨j + 1, ?_, ?_⟩
    · calc
        A ^ (j + 1) * C₀.card = A * (A ^ j * C₀.card) := by rw [pow_succ', Nat.mul_assoc]
        _ ≤ A * C.card := Nat.mul_le_mul_left _ hcard
        _ ≤ H.card := (lt_of_not_ge hH).le
        _ ≤ D.card := hHD
    · simpa only [t, pow_succ (200 : ℕ) j, pow_mul] using grow_core ht₂ hd hsize
  exact hH (hHD.trans ((hmax D hD).trans (Nat.le_mul_of_pos_left _ (hpow 1024))))

end EG184
