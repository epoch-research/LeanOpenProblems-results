import Submission.CostWeight

/-! # A local core retaining at least half the light set -/

open SimpleGraph
open scoped Classical

namespace EG
namespace LocalCore

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The number of ordered adjacent pairs with first vertex in `A` and second in `B`. -/
private noncomputable def incidences (A B : Finset V) : ℝ :=
  ∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℝ)

private theorem incidences_comm (A B : Finset V) : incidences G A B = incidences G B A := by
  have row (T : Finset V) (v : V) : ((G.neighborFinset v ∩ T).card : ℝ) =
      ∑ u ∈ T, if G.Adj v u then (1 : ℝ) else 0 := by
    have he : G.neighborFinset v ∩ T = T.filter (G.Adj v) := by
      ext u
      simp [and_comm]
    rw [Finset.sum_boole, he]
  unfold incidences
  simp_rw [row]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [G.adj_comm]

/-- Erasing `v` loses its row and its column. Their common diagonal entry is zero. -/
private theorem incidences_erase {Q : Finset V} {v : V} (hv : v ∈ Q) :
    incidences G Q Q = incidences G (Q.erase v) (Q.erase v) +
      2 * ((G.neighborFinset v ∩ Q).card : ℝ) := by
  have hrow (B : Finset V) : incidences G (Q.erase v) B +
      ((G.neighborFinset v ∩ B).card : ℝ) = incidences G Q B :=
    Finset.sum_erase_add Q _ hv
  have hself : G.neighborFinset v ∩ Q.erase v = G.neighborFinset v ∩ Q := by
    rw [Finset.inter_erase, Finset.erase_eq_of_notMem]
    exact fun h => G.notMem_neighborFinset_self v (Finset.mem_inter.mp h).1
  have h₂ := hrow (Q.erase v)
  rw [hself, incidences_comm G Q (Q.erase v)] at h₂
  linarith only [hrow Q, h₂]

/-- Maximize twice the number of induced edges minus `2t` per retained vertex.
Comparison with a single erasure gives minimum degree; comparison with the whole
set bounds the original (inside `H`) degree sum of all omitted vertices. -/
private theorem core_with_budget (H : Finset V) (t : ℝ) (ht : 0 ≤ t) :
    ∃ Q ⊆ H, (∀ v ∈ Q, t ≤ ((G.neighborFinset v ∩ Q).card : ℝ)) ∧
      incidences G (H \ Q) H ≤ 2 * t * H.card := by
  let score (A : Finset V) := incidences G A A - 2 * t * A.card
  obtain ⟨Q, hQ, hmax⟩ := H.powerset.exists_max_image score H.powerset_nonempty
  have hsub := Finset.mem_powerset.mp hQ
  refine ⟨Q, hsub, ?_, ?_⟩
  · intro v hv
    have he := hmax (Q.erase v) (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub))
    have hc : ((Q.erase v).card : ℝ) + 1 = Q.card := by
      exact_mod_cast Finset.card_erase_add_one hv
    dsimp only [score] at he
    rw [← hc, incidences_erase G hv] at he
    linarith only [he]
  · have he := hmax H (Finset.mem_powerset.mpr (Finset.Subset.refl H))
    dsimp only [score] at he
    have hsplit : incidences G (H \ Q) H + incidences G Q H = incidences G H H :=
      Finset.sum_sdiff hsub
    have hmono : incidences G Q Q ≤ incidences G Q H :=
      Finset.sum_le_sum fun _ _ => Nat.cast_le.mpr
        (Finset.card_le_card (Finset.inter_subset_inter_left hsub))
    have hnonneg : 0 ≤ 2 * t * (Q.card : ℝ) := by positivity
    linarith only [he, hsplit, hmono, hnonneg]

private theorem weight_nonneg (a : ℝ) (d : ℕ) : 0 ≤ wt a d := by
  unfold wt
  positivity

/-- For low degrees, bound the two factors `x` and `x^(1-a)` of the denominator
separately, using `x ≤ 64t` and `x ≤ 4s`, respectively. -/
private theorem low_degree_weight {a s : ℝ} (hs : 8 ≤ s) (ha0 : 0 < a) (ha1 : a < 1)
    {d : ℕ} (hd : (d : ℝ) ≤ 4 * s) (hdt : (d : ℝ) ≤ 64 * (4 * s) ^ a) :
    8 / s ≤ wt a d := by
  let x : ℝ := (max 1 d : ℕ)
  have hspos : 0 < s := by linarith
  have hb : 1 ≤ 4 * s := by linarith
  have ht : 1 ≤ (4 * s) ^ a := Real.one_le_rpow hb ha0.le
  have hx1 : 1 ≤ x := by dsimp only [x]; exact_mod_cast le_max_left 1 d
  have hx : 0 < x := by linarith
  have hxs : x ≤ 4 * s := by
    dsimp only [x]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hb hd
  have hxt : x ≤ 64 * (4 * s) ^ a := by
    dsimp only [x]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [ht]) hdt
  have hp : x ^ (2 - a) ≤ 256 * s := calc
    x ^ (2 - a) = x * x ^ (1 - a) := by
      rw [show 2 - a = 1 + (1 - a) by ring, Real.rpow_add hx, Real.rpow_one]
    _ ≤ (64 * (4 * s) ^ a) * (4 * s) ^ (1 - a) :=
      mul_le_mul hxt (Real.rpow_le_rpow hx.le hxs (sub_nonneg.mpr ha1.le))
        (Real.rpow_nonneg hx.le _) (by positivity)
    _ = 256 * s := by
      rw [mul_assoc, ← Real.rpow_add (by positivity : 0 < 4 * s),
        show a + (1 - a) = 1 by ring, Real.rpow_one]
      ring
  change 8 / s ≤ min 1 (2048 / x ^ (2 - a))
  apply le_min
  · exact (div_le_iff₀ hspos).mpr (by simpa using hs)
  · apply (div_le_div_iff₀ hspos (Real.rpow_pos_of_pos hx _)).mpr
    linarith only [hp]

end LocalCore

/-- A set with light total cost and small neighborhood has a locally dense core
in its hull which retains at least half of the set. -/
theorem local_core {V : Type*} [Fintype V] (G : SimpleGraph V) (a : ℝ) (ha0 : 0 < a)
    (ha1 : a < 1) (S H : Finset V) (hSH : S ⊆ H) (hh : H.card ≤ 4 * S.card)
    (hnei : ∀ v ∈ S, G.neighborFinset v ⊆ H) (hw : (∑ v ∈ S, wt a (G.degree v)) ≤ 2)
    (hs : 8 ≤ S.card) :
    ∃ Q : Finset V, Q ⊆ H ∧ (∀ v ∈ Q, (Q.card : ℝ) ^ a ≤ ((G.neighborFinset v ∩ Q).card : ℝ)) ∧
      S.card ≤ 2 * (S ∩ Q).card := by
  let s : ℝ := S.card
  let t : ℝ := (4 * s) ^ a
  have hs8 : 8 ≤ s := by dsimp only [s]; exact_mod_cast hs
  have hspos : 0 < s := by linarith
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hh' : (H.card : ℝ) ≤ 4 * s := by dsimp [s]; exact_mod_cast hh
  obtain ⟨Q, hQ, hmin, hrem⟩ := LocalCore.core_with_budget G H t ht.le
  refine ⟨Q, hQ, ?_, ?_⟩
  · intro v hv
    have hc : (Q.card : ℝ) ≤ H.card := by exact_mod_cast Finset.card_le_card hQ
    exact (Real.rpow_le_rpow (by positivity) (hc.trans hh') ha0.le).trans (hmin v hv)
  · let T := S \ Q
    have hTS : T ⊆ S := Finset.sdiff_subset
    have hdeg : (∑ v ∈ T, (G.degree v : ℝ)) ≤ 2 * t * H.card := calc
      _ = LocalCore.incidences G T H := Finset.sum_congr rfl fun v hv => by
        rw [Finset.inter_eq_left.mpr (hnei v (hTS hv)), G.card_neighborFinset_eq_degree]
      _ ≤ LocalCore.incidences G (H \ Q) H := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.sdiff_subset_sdiff_left Q hSH) (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ _ := hrem
    have hcost : (∑ v ∈ T, wt a (G.degree v)) ≤ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hTS
        (fun v _ _ => LocalCore.weight_nonneg a (G.degree v))).trans hw
    -- Each omitted vertex is paid for either by its degree or by its weight.
    have charge (v : V) (hv : v ∈ T) :
        64 * t ≤ (G.degree v : ℝ) + (8 * t * s) * wt a (G.degree v) := by
      by_cases high : 64 * t ≤ (G.degree v : ℝ)
      · exact high.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
          (LocalCore.weight_nonneg _ _)))
      · have hd : (G.degree v : ℝ) ≤ H.card := by
          exact_mod_cast Finset.card_le_card (hnei v (hTS hv))
        have hlow := LocalCore.low_degree_weight hs8 ha0 ha1 (hd.trans hh') (le_of_not_ge high)
        have h8 := (div_le_iff₀ hspos).mp hlow
        linarith only [mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 8 * t),
          Nat.cast_nonneg (α := ℝ) (G.degree v)]
    have hc := Finset.sum_le_sum charge
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hc
    have hmiss : 2 * (T.card : ℝ) ≤ s := by
      apply le_of_mul_le_mul_right (a := t) _ ht
      linarith only [hc, hdeg, mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 8 * t * s),
        mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 2 * t), mul_nonneg hspos.le ht.le]
    dsimp only [T, s] at hmiss
    have hnat : 2 * (S \ Q).card ≤ S.card := by exact_mod_cast hmiss
    have hsplit := Finset.card_sdiff_add_card_inter S Q
    omega

end EG
