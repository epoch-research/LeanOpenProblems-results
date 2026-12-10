import Submission.Score

/-! # Normalization of the Erdős--Sós permutation score -/
open Finset SimpleGraph Equiv
open scoped BigOperators
noncomputable section
namespace ESscore
variable {m : ℕ}

def epScore (G : SimpleGraph (V m)) : ℕ :=
  ∑ σ : Ω m, bit (G.Adj (σ (src m)) (σ (dst m)))

private lemma pair_perm (i j : V m) (h : i ≠ j) :
    ∃ π : Ω m, π (src m) = i ∧ π (dst m) = j := by
  let f : Bool → V m := fun b => if b then dst m else src m
  let g : Bool → V m := fun b => if b then j else i
  have hsd : src m ≠ dst m := fun h => by
    have := congrArg Fin.val h
    simp [src, dst] at this
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair f g
    (by intro a b h; cases a <;> cases b <;> simp_all [f, ne_comm])
    (by intro a b h'; cases a <;> cases b <;> simp_all [g, ne_comm])
  exact ⟨π,by simpa [f,g] using hπ false,by simpa [f,g] using hπ true⟩

private lemma endpoint_invariant (G : SimpleGraph (V m)) (i j : V m) :
    (∑ σ : Ω m, bit (G.Adj (σ i) (σ j))) = if i = j then 0 else epScore G := by
  classical
  by_cases h : i = j
  · subst j; simp
  obtain ⟨e,hei,hej⟩ := pair_perm i j h
  simpa [h, epScore, hei, hej] using sum_edit e
    (fun σ : Ω m => bit (G.Adj (σ (src m)) (σ (dst m))))

private lemma double_degree (G : SimpleGraph (V m)) :
    (∑ i : V m, ∑ j : V m, bit (G.Adj i j)) = 2 * G.edgeSet.ncard := by
  classical
  have H (i : V m) : (∑ j : V m, bit (G.Adj i j)) = G.degree i := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    simp [bit, Finset.sum_boole]
  simp_rw [H]
  rw [G.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card' _]
  rfl

/-- Double-count adjacency of a permutation on two distinct slots. -/
lemma endpoints_identity (G : SimpleGraph (V m)) :
    (m+2) * ((m+1) * epScore G) = Fintype.card (Ω m) * (2 * G.edgeSet.ncard) := by
  classical
  have hinner (i : V m) : (∑ j : V m, if i = j then 0 else epScore G) = (m+1) * epScore G := by
    simp_rw [← ite_not (i = _)]
    rw [← Finset.sum_filter]
    simp [← ne_eq, Finset.filter_ne, V]
  calc
    _ = ∑ i : V m, ∑ j : V m, if i = j then 0 else epScore G := by simp [hinner, V]
    _ = ∑ i : V m, ∑ j : V m, ∑ σ : Ω m, bit (G.Adj (σ i) (σ j)) := by simp_rw [endpoint_invariant]
    _ = ∑ σ : Ω m, ∑ i : V m, ∑ j : V m, bit (G.Adj (σ i) (σ j)) := by
      simp_rw [show ∀ i : V m, (∑ j : V m, ∑ σ : Ω m, bit (G.Adj (σ i) (σ j))) =
        ∑ σ : Ω m, ∑ j : V m, bit (G.Adj (σ i) (σ j)) from fun i => Finset.sum_comm]
      exact Finset.sum_comm
    _ = ∑ _σ : Ω m, 2 * G.edgeSet.ncard := by
      apply Finset.sum_congr rfl
      intro σ _
      have eqi (i : V m) : (∑ j : V m, bit (G.Adj (σ i) (σ j))) =
          ∑ j : V m, bit (G.Adj (σ i) j) :=
        Equiv.sum_comp σ (fun j => bit (G.Adj (σ i) j))
      simp_rw [eqi]
      rw [Equiv.sum_comp σ (fun i => ∑ j : V m, bit (G.Adj i j))]
      exact double_degree G
    _ = _ := by simp

/-- Normalize the sharp score bound. -/
lemma normalize_endpoints (G : SimpleGraph (V m)) (b : ℕ)
    (h : (m+1) * epScore G ≤ b * Fintype.card (Ω m)) :
    2 * G.edgeSet.ncard ≤ b * (m+2) := by
  have H := Nat.mul_le_mul_left (m+2) h
  rw [endpoints_identity, show (m+2)*(b*Fintype.card (Ω m)) = Fintype.card (Ω m)*(b*(m+2)) by ring] at H
  exact Nat.le_of_mul_le_mul_left H Fintype.card_pos

/-- For a missing rooted prefix prescribed by a dart, the score is maximal. -/
lemma endpoint_failure (G : SimpleGraph (V m)) (P : Pred m)
    (h : ∀ x y, G.Adj x y → ∀ s, x ∉ s → y ∉ s → ¬ P x s) :
    cost G P = (m+1) * epScore G := by
  classical
  rw [cost, epScore, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro σ _
  by_cases he : G.Adj (σ (src m)) (σ (dst m))
  · have H (j : ℕ) (hj : j ∈ Finset.range (m+1)) : bit (¬P (σ (src m)) (pref σ j)) = 1 := by
      have hj' := Finset.mem_range.mp hj
      have hn := h _ _ he (pref σ j) (notMem_prefix (u := src m) (by simp [src]; omega)) (notMem_prefix (u := dst m) (by simp [dst]; omega))
      simp [bit, hn]
    simp only [bit,he,if_true,one_mul,mul_one,wait]
    calc
      _ = ∑ _j ∈ range (m+1), 1 := Finset.sum_congr rfl H
      _ = _ := by simp
  · simp [he,bit]

end ESscore
