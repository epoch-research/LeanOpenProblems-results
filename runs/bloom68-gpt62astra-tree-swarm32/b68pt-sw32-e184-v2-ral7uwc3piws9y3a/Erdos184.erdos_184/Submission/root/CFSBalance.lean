import Submission.ClusterColour
import Submission.CFSPortalDefs

/-! # Sufficient capacity in each colour bin for a sparse cluster-pair family -/

namespace Erdos184.CFS
open SimpleGraph EG184 Filter
universe u

open scoped Classical in
/-- When no individual vertex accounts for too many edges between clusters, a single
five-colouring simultaneously supplies reserves for every ordered pair of clusters. -/
theorem exists_portal_coloring : ∃ N0 : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (cl : V → Fin k), N0 ≤ Fintype.card V →
    (k : ℝ) ≤ (Fintype.card V : ℝ) ^ (5 / 1000 : ℝ) → ∀ bad : Finset V,
    (∀ i j v, ⌈(Fintype.card V : ℝ) ^ (7 / 10 : ℝ)⌉₊ *
      ((portalPairs G bad cl i j).filter (fun z ↦ z.1 = v ∨ z.2 = v)).card ≤
        (portalPairs G bad cl i j).card) → ∃ col : V → Fin 5,
      (∀ a, 100 * (monoPairs G bad col cl a).card ≤ 5 * (portalPairs G bad cl a.2.1 a.2.2).card) ∧
      (∀ a, 7 * (portalPairs G bad cl a.2.1 a.2.2).card ≤ 100 * (portalOptions G bad col cl a).card) := by
  classical
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (69 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_gt_atTop 2000000)
  refine ⟨max 1 N, ?_⟩
  intro V _ _ G k cl hN0 hk bad hinc
  let n : ℝ := Fintype.card V
  let D : ℕ := ⌈n ^ (7 / 10 : ℝ)⌉₊
  have hn : (0 : ℝ) < n := by
    have h' : 1 ≤ Fintype.card V := le_trans (le_max_left 1 N) hN0
    dsimp only [n]
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have hD : 0 < (D : ℝ) := (Real.rpow_pos_of_pos hn _).trans_le (Nat.le_ceil _)
  have ha : 2000000 * (Fintype.card (Fin k × Fin k) : ℝ) < (D : ℝ) := by
    have h69 := hN (Fintype.card V) ((le_max_right 1 N).trans hN0)
    change (2000000 : ℝ) < n ^ (69 / 100 : ℝ) at h69
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    apply lt_of_lt_of_le _ (Nat.le_ceil _)
    calc
      2000000 * ((k : ℝ) * k) ≤ 2000000 * (n ^ (5 / 1000 : ℝ) * n ^ (5 / 1000 : ℝ)) := by gcongr
      _ = 2000000 * n ^ (1 / 100 : ℝ) := by rw [← Real.rpow_add hn]; norm_num
      _ < n ^ (69 / 100 : ℝ) * n ^ (1 / 100 : ℝ) := mul_lt_mul_of_pos_right h69 (Real.rpow_pos_of_pos hn _)
      _ = n ^ (7 / 10 : ℝ) := by rw [← Real.rpow_add hn]; norm_num
  let E (p : Fin k × Fin k) := portalPairs G bad cl p.1 p.2
  have hne (p : Fin k × Fin k) (e : V × V) (he : e ∈ E p) : e.1 ≠ e.2 := by
    simp only [E, portalPairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact he.2.2.2.1.ne
  have hdeg (p : Fin k × Fin k) (v : V) :
      (((E p).filter (fun z ↦ z.1 = v ∨ z.2 = v)).card : ℝ) ≤ (D : ℝ)⁻¹ * (E p).card := by
    rw [← div_eq_inv_mul, le_div_iff₀ hD, mul_comm]
    exact_mod_cast (hinc p.1 p.2 v)
  have hsize : 2000000 * (Fintype.card (Fin k × Fin k) : ℝ) * (D : ℝ)⁻¹ < 1 := by
    rwa [← div_eq_mul_inv, div_lt_iff₀ hD, one_mul]
  obtain ⟨col,hcol⟩ := Colour.five_colour_capacity E (D : ℝ)⁻¹ (by positivity) hne hdeg hsize
  refine ⟨col, ?_, ?_⟩
  · intro a
    have h : monoPairs G bad col cl a = (E a.2).filter (fun z ↦ col z.1 = a.1 ∧ col z.2 = a.1) := by
      ext z; simp [monoPairs, E, portalPairs]; tauto
    rw [h]; exact (hcol a.2).1 _
  · intro a
    have hnot : ∀ x : Fin 5, x + 1 ≠ x + 2 := by decide
    exact (hcol a.2).2 _ _ (hnot a.1)

end Erdos184.CFS
