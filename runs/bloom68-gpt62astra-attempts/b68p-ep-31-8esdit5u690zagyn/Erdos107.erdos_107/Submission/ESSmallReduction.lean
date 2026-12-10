import Submission.ESSmallQuad
import Submission.ESSmallChart

/-! # From a finite signotope implication to the geometric threshold -/

open EuclideanGeometry ES107Lower

namespace ES107Small

private lemma mul_pos_of_signs {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h : positive x = positive y) :
    0 < x*y := by
  have he := decide_eq_decide.mp h
  by_cases hp : 0 < x
  · exact mul_pos hp (he.mp hp)
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt hp) hx)
      (lt_of_le_of_ne (le_of_not_gt (mt he.mpr hp)) hy)

/-- Transport a good label set to an actual finite convexly independent set. -/
theorem hasConvexNGon_of_goodOn {n N : ℕ} (hn : 4 ≤ n) {P : Finset ℝ²}
    (hp : NonTrilinear (P : Set ℝ²)) (p : Fin N ↪ ℝ²) (hm : ∀ i, p i ∈ P)
    (S : Finset (Fin N)) (hc : S.card = n) (h : GoodOn (signs p) S) : HasConvexNGon n (P : Set ℝ²) := by
  classical
  refine ⟨S.map p, by simpa using hc, ?_, convexIndep_of_quadruples _ (by simpa [hc]) ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact hm i
  intro Q hQ hcQ
  obtain ⟨U,hUS,rfl⟩ := Finset.subset_map_iff.mp hQ
  have hu : U.card = 4 := by simpa using hcQ
  let e := U.orderEmbOfFin hu
  have hmU (i : Fin 4) : e i ∈ S := hUS (U.orderEmbOfFin_mem hu i)
  have hq := h _ (hmU 0) _ (hmU 1) _ (hmU 2) _ (hmU 3)
    (e.strictMono (by decide : (0 : Fin 4) < 1)) (e.strictMono (by decide : (1 : Fin 4) < 2))
    (e.strictMono (by decide : (2 : Fin 4) < 3))
  have ne (i j k : Fin 4) (hij : i < j) (hjk : j < k) : turn (p (e i)) (p (e j)) (p (e k)) ≠ 0 :=
    turn_ne hp (hm _) (hm _) (hm _) ((p.injective.comp e.injective).ne hij.ne)
      ((p.injective.comp e.injective).ne hjk.ne) ((p.injective.comp e.injective).ne (hij.trans hjk).ne)
  have eq : (↑(U.map p) : Set ℝ²) = {p (e 0), p (e 1), p (e 2), p (e 3)} := by
    rw [← Finset.map_orderEmbOfFin_univ U hu, Finset.map_map, Finset.coe_map, Finset.coe_univ, Set.image_univ]
    ext x
    simp only [Set.mem_range, Function.Embedding.trans_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one]
    simp [e, eq_comm]
  rw [eq]
  apply convexIndep_quad
  · exact mul_pos_of_signs (ne 0 1 2 (by decide) (by decide)) (ne 0 1 3 (by decide) (by decide)) hq.1
  · exact mul_pos_of_signs (ne 0 2 3 (by decide) (by decide)) (ne 1 2 3 (by decide) (by decide)) hq.2

/-- It suffices to prove `ForcesPolygon`, a problem solely about a finite Boolean table. -/
theorem geometric_upper {n N : ℕ} (hn : 4 ≤ n) (finite : ForcesPolygon n N)
    (P : Finset ℝ²) (hc : P.card = N) (hp : NonTrilinear (P : Set ℝ²)) : HasConvexNGon n (P : Set ℝ²) := by
  cases N with
  | zero =>
    let s : Table 0 := fun i => i.elim0
    obtain ⟨S, hS, _⟩ := finite s (fun i => i.elim0) (fun i => i.elim0)
    have h := S.card_le_univ
    simp only [Fintype.card_fin] at h
    omega
  | succ k =>
    obtain ⟨p, hm, hpacket, hroot⟩ := exists_rooted_signotope P hc hp
    obtain ⟨S, hS, hgood⟩ := finite (signs p) hpacket hroot
    exact hasConvexNGon_of_goodOn hn hp p hm S hS hgood

end ES107Small
