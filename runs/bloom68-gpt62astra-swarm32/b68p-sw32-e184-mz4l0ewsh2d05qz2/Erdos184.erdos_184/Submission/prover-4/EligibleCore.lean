import FormalConjecturesUtil

/-!
# Extracting a semidense core from a localized block

Maximizing `vol Q + 2*k*(B.card-Q.card)` simultaneously ensures minimum
degree `k` in `Q` and bounds the total `B`-degree of vertices pruned away.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos184Prep

variable {V : Type*}

private noncomputable def vol (G : SimpleGraph V) (s : Finset V) : ℕ :=
  ∑ v ∈ s, (G.neighborsWithin s v).card

private lemma withinDegree_erase [DecidableEq V] (G : SimpleGraph V) (s : Finset V) {x : V}
    (hx : x ∈ s) (v : V) :
    (G.neighborsWithin s v).card = (G.neighborsWithin (s.erase x) v).card +
      (if G.Adj v x then 1 else 0) := by
  classical
  unfold SimpleGraph.neighborsWithin
  rw [filter_erase]
  by_cases h : G.Adj v x
  · simpa only [if_pos h] using (card_erase_add_one (mem_filter.mpr ⟨hx, h⟩)).symm
  · simp [h]

private lemma vol_erase [DecidableEq V] (G : SimpleGraph V) (s : Finset V) {x : V}
    (hx : x ∈ s) :
    vol G (s.erase x) + 2 * (G.neighborsWithin s x).card = vol G s := by
  classical
  rw [vol, vol, ← sum_erase_add s _ hx]
  rw [sum_congr rfl (fun v (hv : v ∈ s.erase x) => withinDegree_erase G s hx v), sum_add_distrib]
  have hsum : (∑ v ∈ s.erase x, (if G.Adj v x then 1 else 0 : ℕ)) =
      (G.neighborsWithin s x).card := by
    rw [sum_boole]
    have heq : (s.erase x).filter (fun v => G.Adj v x) = G.neighborsWithin s x := by
      ext v
      simp only [mem_filter, mem_erase, SimpleGraph.neighborsWithin]
      constructor
      · exact fun h => ⟨h.1.2, h.2.symm⟩
      · exact fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2.symm⟩
    simp [heq]
  omega

/-- A `k`-core with a certificate bounding the loss of degree mass. -/
theorem exists_core_low_loss (G : SimpleGraph V) (B : Finset V) (k : ℕ) :
    ∃ Q : Finset V, Q ⊆ B ∧ (∀ x ∈ Q, k ≤ (G.neighborsWithin Q x).card) ∧
      ∑ v ∈ B \ Q, (G.neighborsWithin B v).card ≤ 2 * k * (B.card - Q.card) := by
  classical
  let score (Q : Finset V) := vol G Q + 2 * k * (B.card - Q.card)
  have hBB : B ∈ B.powerset := mem_powerset.mpr Subset.rfl
  obtain ⟨Q, hQ, hmax⟩ := B.powerset.exists_max_image score ⟨B, hBB⟩
  have hQB := mem_powerset.mp hQ
  refine ⟨Q, hQB, ?_, ?_⟩
  · intro x hx
    have h := hmax (Q.erase x) (mem_powerset.mpr <| (erase_subset _ _).trans hQB)
    have hcard := card_erase_add_one hx
    have heq : B.card - (Q.erase x).card = B.card - Q.card + 1 := by
      have := card_le_card hQB
      omega
    simp only [score, heq, Nat.mul_add, Nat.mul_one] at h
    have hv := vol_erase G Q hx
    omega
  · have h := hmax B hBB
    simp only [score, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at h
    have hsubset (v : V) : G.neighborsWithin Q v ⊆ G.neighborsWithin B v :=
      filter_subset_filter _ hQB
    have hvol : vol G Q ≤ ∑ v ∈ Q, (G.neighborsWithin B v).card :=
      sum_le_sum (fun v _ => card_le_card (hsubset v))
    have heq := sum_sdiff (f := fun v => (G.neighborsWithin B v).card) hQB
    change _ = vol G B at heq
    omega

private lemma degree_induce_eq_within [Fintype V] (G : SimpleGraph V) (Q : Finset V)
    (x : (Q : Set V)) :
    (G.induce (Q : Set V)).degree x = (G.neighborsWithin Q x.val).card := by
  classical
  have h := congrArg Finset.card (G.map_neighborFinset_induce x)
  simp only [Finset.card_map, card_neighborFinset_eq_degree] at h
  have irr (a b : Fintype ((G.induce (Q : Set V)).neighborSet x)) :
      @degree _ (G.induce (Q : Set V)) x a = @degree _ (G.induce (Q : Set V)) x b := by
    rw [Subsingleton.elim a b]
  refine (irr _ _).trans (h.trans ?_)
  congr 1
  ext y
  simp [neighborsWithin, and_comm]

/-- Suppose the vertices of a block `S` have all their neighbors in a set `B`
with `|B| ≤ 3|S|`. If their total inverse-degree weight is small, some induced
subgraph `Q` inside `B` is semidense and contains at least `|B|/4` vertices
of `S`. This uses the *same* exponent on the right as the one used in the
weight, since we fix a sufficiently small absolute bound on total weight. -/
theorem core_of_low_weight [Fintype V] (G : SimpleGraph V) {α : ℝ} (ha : 1 / 2 ≤ α)
    {S B : Finset V} (hS : S.Nonempty) (hSB : S ⊆ B) (hsize : B.card ≤ 3 * S.card)
    (hN : ∀ v ∈ S, ∀ u, G.Adj v u → u ∈ B)
    (hweight : ∑ v ∈ S, ((G.degree v : ℝ) + 1) ^ (-α⁻¹) ≤ 1 / 10000000) :
    ∃ Q : Finset V, Q ⊆ B ∧ B.card ≤ 4 * (S ∩ Q).card ∧
      ∀ x : (Q : Set V), (Q.card : ℝ) ^ α ≤ ((G.induce (Q : Set V)).degree x : ℝ) := by
  classical
  have hBpos : 0 < B.card := card_pos.mpr (hS.mono hSB)
  have hB1 : (1 : ℝ) ≤ B.card := by exact_mod_cast hBpos
  have ha0 : 0 < α := by linarith
  have ha2 : α⁻¹ ≤ (2 : ℝ) := (inv_le_iff_one_le_mul₀ ha0).mpr (by linarith)
  have ht : (1 : ℝ) ≤ (B.card : ℝ) ^ α := Real.one_le_rpow hB1 ha0.le
  let k : ℕ := ⌈(B.card : ℝ) ^ α⌉₊
  have hkpos : 0 < k := Nat.ceil_pos.mpr (by linarith)
  have hkle : (k : ℝ) ≤ 2 * (B.card : ℝ) ^ α := by
    have hc := Nat.ceil_lt_add_one (zero_le_one.trans ht)
    dsimp only [k]
    linarith
  let H := S.filter (fun v => 100 * k ≤ G.degree v)
  have hHS : H ⊆ S := filter_subset _ _
  have hpoint {v : V} (hv : v ∈ S \ H) :
      1 / (40000 * (B.card : ℝ)) ≤ ((G.degree v : ℝ) + 1) ^ (-α⁻¹) := by
    have hvlow : G.degree v + 1 ≤ 100 * k := by
      have hs := (mem_sdiff.mp hv).1
      have hn := (mem_sdiff.mp hv).2
      simp [H, hs] at hn
      omega
    have hbound : (G.degree v : ℝ) + 1 ≤ 200 * (B.card : ℝ) ^ α := by
      have h' : (G.degree v : ℝ) + 1 ≤ 100 * (k : ℝ) := by exact_mod_cast hvlow
      linarith
    rw [Real.rpow_neg (by positivity), one_div]
    apply inv_anti₀ (by positivity)
    calc
      ((G.degree v : ℝ) + 1) ^ α⁻¹ ≤ (200 * (B.card : ℝ) ^ α) ^ α⁻¹ :=
        Real.rpow_le_rpow (by positivity) hbound (inv_nonneg.mpr ha0.le)
      _ = (200 : ℝ) ^ α⁻¹ * (B.card : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
          mul_inv_cancel₀ ha0.ne', Real.rpow_one]
      _ ≤ 40000 * (B.card : ℝ) := by
        gcongr
        calc
          (200 : ℝ) ^ α⁻¹ ≤ 200 ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) ha2
          _ = _ := by norm_num
  have hsmall : 100 * (S \ H).card ≤ B.card := by
    have hreal : ((S \ H).card : ℝ) / (40000 * (B.card : ℝ)) ≤ 1 / 10000000 := calc
      _ = ∑ _v ∈ S \ H, (1 : ℝ) / (40000 * (B.card : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ S \ H, ((G.degree v : ℝ) + 1) ^ (-α⁻¹) :=
        sum_le_sum (fun _ hv => hpoint hv)
      _ ≤ ∑ v ∈ S, ((G.degree v : ℝ) + 1) ^ (-α⁻¹) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity)
      _ ≤ _ := hweight
    have h' := (div_le_iff₀ (show 0 < 40000 * (B.card : ℝ) by positivity)).mp hreal
    exact_mod_cast (show 100 * ((S \ H).card : ℝ) ≤ (B.card : ℝ) by linarith)
  obtain ⟨Q, hQB, hkQ, hsum⟩ := exists_core_low_loss G B k
  have hN' (v : V) (hv : v ∈ S) : (G.neighborsWithin B v).card = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp only [neighborsWithin, mem_filter, mem_neighborFinset, and_iff_right_iff_imp]
    exact hN v hv u
  have hlost : 100 * (H \ Q).card ≤ 2 * B.card := by
    apply Nat.le_of_mul_le_mul_right (c := k) _ hkpos
    calc
      100 * (H \ Q).card * k = ∑ _v ∈ H \ Q, 100 * k := by simp; ring
      _ ≤ ∑ v ∈ H \ Q, (G.neighborsWithin B v).card := by
        apply sum_le_sum
        intro v hv
        obtain ⟨hs, hd⟩ := mem_filter.mp (mem_sdiff.mp hv).1
        simpa only [hN' v hs] using hd
      _ ≤ ∑ v ∈ B \ Q, (G.neighborsWithin B v).card :=
        sum_le_sum_of_subset (sdiff_subset_sdiff_left _ (hHS.trans hSB))
      _ ≤ 2*k*(B.card - Q.card) := hsum
      _ ≤ 2*k*B.card := by gcongr; exact Nat.sub_le _ _
      _ = 2*B.card*k := by ring
  refine ⟨Q, hQB, ?_, ?_⟩
  · have hsz1 := card_sdiff_add_card_inter S H
    rw [inter_eq_right.mpr hHS] at hsz1
    have hsz2 := card_sdiff_add_card_inter H Q
    have hsub : H ∩ Q ⊆ S ∩ Q := inter_subset_inter_right hHS
    have hmono := card_le_card hsub
    omega
  · intro x
    rw [degree_induce_eq_within]
    calc
      (Q.card : ℝ) ^ α ≤ (B.card : ℝ) ^ α := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast card_le_card hQB) ha0.le
      _ ≤ (k : ℝ) := Nat.le_ceil _
      _ ≤ (G.neighborsWithin Q x.val).card := by exact_mod_cast hkQ x.val x.property

end Erdos184Prep
