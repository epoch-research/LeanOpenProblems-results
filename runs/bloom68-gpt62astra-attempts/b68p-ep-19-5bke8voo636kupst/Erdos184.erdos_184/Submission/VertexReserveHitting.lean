import Submission.Graph

/-! Greedy multicover. Each round builds a transversal among the remaining points.
A single pick reduces the number of unhit sets by a factor at most `exp (-q)`. -/

namespace EG.VertexReserve
open Finset

private theorem transversal {A : Vert} (hA : A.Nonempty) {F : Finset Vert}
    (T : Vert → Vert) (q : ℝ) (k : ℕ) (sub : ∀ i ∈ F, T i ⊆ A)
    (size : ∀ i ∈ F, q * A.card ≤ ((T i).card : ℝ)) (stop : (F.card : ℝ) < Real.exp (q*k)) :
    ∃ V ⊆ A, V.card ≤ k ∧ ∀ i ∈ F, ∃ x ∈ V, x ∈ T i := by
  classical
  let miss (V : Vert) := F.filter fun i => Disjoint (T i) V
  have pick (G : Finset Vert) (hG : G ⊆ F) :
      ∃ x ∈ A, q*G.card ≤ ((G.filter fun i => x ∈ T i).card : ℝ) := by
    apply exists_le_of_sum_le hA
    have count : ∑ x ∈ A, (G.filter fun i => x ∈ T i).card = ∑ i ∈ G, (T i).card := by
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun h => sub i (hG hi) h)
    have h : ∑ _i ∈ G, q * (A.card : ℝ) ≤ ∑ i ∈ G, ((T i).card : ℝ) :=
      sum_le_sum fun i hi => size i (hG hi)
    rw [← Nat.cast_sum, ← count, Nat.cast_sum] at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have build (j : ℕ) : ∃ V ⊆ A, V.card ≤ j ∧
      ((miss V).card : ℝ) ≤ F.card * Real.exp (-(q*j)) := by
    induction j with
    | zero => exact ⟨∅, empty_subset _, by simp, by simp [miss]⟩
    | succ j ih =>
      obtain ⟨V, hV, hlen, hm⟩ := ih
      let G := miss V
      obtain ⟨x, hx, hh⟩ := pick G (filter_subset ..)
      let hit := G.filter fun i => x ∈ T i
      have eq : miss (insert x V) = G \ hit := by
        ext i
        simp only [G, hit, miss, mem_filter, disjoint_insert_right, mem_sdiff]
        tauto
      have hc : ((miss (insert x V)).card : ℝ) + hit.card = G.card := by
        rw [eq]; exact_mod_cast card_sdiff_add_card_eq_card (show hit ⊆ G from filter_subset ..)
      refine ⟨insert x V, insert_subset hx hV, (card_insert_le ..).trans (Nat.add_le_add_right hlen 1), ?_⟩
      change q*G.card ≤ (hit.card : ℝ) at hh
      calc
        _ ≤ (1-q) * (G.card : ℝ) := by linarith only [hc, hh]
        _ ≤ Real.exp (-q) * G.card := mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (-q)]) (by positivity)
        _ ≤ Real.exp (-q) * (F.card * Real.exp (-(q*j))) := mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)
        _ = _ := by
          rw [Nat.cast_succ, show -(q*((j:ℝ)+1)) = -q + -(q*j) by ring, Real.exp_add]; ring
  obtain ⟨V, hV, hlen, hm⟩ := build k
  have hzero : (miss V).card = 0 := by
    have hone : (F.card : ℝ) * Real.exp (-(q*k)) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_lt_one (Real.exp_pos _)).mpr stop
    have : (miss V).card < 1 := by exact_mod_cast hm.trans_lt hone
    omega
  refine ⟨V, hV, hlen, ?_⟩
  intro i hi
  by_contra! hn
  have hm' : i ∈ miss V := mem_filter.mpr ⟨hi, Finset.disjoint_right.mpr hn⟩
  rw [card_eq_zero.mp hzero] at hm'
  exact notMem_empty _ hm'

/-- Provided there is room for `h` rounds of `k` picks, retain `h` distinct
points of every large set. Sets in the family need not all have the same size. -/
theorem multiHit {A : Vert} (hA : A.Nonempty) {F : Finset Vert} (q : ℝ) (k h : ℕ)
    (sub : ∀ T ∈ F, T ⊆ A) (size : ∀ T ∈ F, 2*(q*A.card) ≤ (T.card : ℝ))
    (room : (h:ℝ)*k ≤ q*A.card) (stop : (F.card : ℝ) < Real.exp (q*k)) :
    ∃ U ⊆ A, U.card ≤ h*k ∧ ∀ T ∈ F, h ≤ (T ∩ U).card := by
  classical
  have build (j : ℕ) (hj : j ≤ h) : ∃ U ⊆ A, U.card ≤ j*k ∧ ∀ T ∈ F, j ≤ (T ∩ U).card := by
    induction j with
    | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨U, hU, hcard, hhit⟩ := ih (by omega)
      have hsmall : (U.card : ℝ) ≤ q*A.card :=
        (by exact_mod_cast hcard.trans (Nat.mul_le_mul_right k (by omega : j ≤ h)) :
          (U.card : ℝ) ≤ (h:ℝ)*k).trans room
      have size' (T : Vert) (hT : T ∈ F) : q*A.card ≤ ((T \ U).card : ℝ) := by
        have hh : (T.card : ℝ) ≤ (T \ U).card + (U.card : ℝ) := by exact_mod_cast card_le_card_sdiff_add_card (s := T) (t := U)
        linarith only [hsmall, hh, size T hT]
      obtain ⟨V, hV, hlen, hh⟩ := transversal hA (fun T => T \ U) q k
        (fun T hT => sdiff_subset.trans (sub T hT)) size' stop
      refine ⟨U ∪ V, union_subset hU hV, (card_union_le ..).trans ((Nat.add_le_add hcard hlen).trans_eq (Nat.succ_mul ..).symm), ?_⟩
      intro T hT
      obtain ⟨x, hx, hxT⟩ := hh T hT
      obtain ⟨ht, hu⟩ := mem_sdiff.mp hxT
      have hb : insert x (T ∩ U) ⊆ T ∩ (U ∪ V) := insert_subset (mem_inter.mpr ⟨ht, mem_union_right _ hx⟩)
        (inter_subset_inter (Subset.rfl) subset_union_left)
      have hle := card_le_card hb
      rw [card_insert_of_notMem (fun hc => hu (mem_inter.mp hc).2)] at hle
      exact (Nat.add_le_add_right (hhit T hT) 1).trans hle
  exact build h le_rfl

end EG.VertexReserve
