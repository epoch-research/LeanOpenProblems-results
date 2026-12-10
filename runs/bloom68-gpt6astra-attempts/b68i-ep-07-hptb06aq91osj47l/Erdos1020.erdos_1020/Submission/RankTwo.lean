import Submission.CriticalReduction

/-! The rank-two Erdős matching formula, by singleton shifting and an elementary
count of the edges below a missing antidiagonal pair. No specification import. -/

namespace Erdos1020.RankTwo
open Shifting

private lemma prefix_card (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun x : Fin n ↦ x.val < m)).card = m := by
  classical
  rw [← Finset.card_range m]
  apply Finset.card_bij (fun x _ ↦ x.val)
  · intro x hx
    apply Finset.mem_range.mpr
    simpa only [Finset.card_range] using (Finset.mem_filter.mp hx).2
  · intro a _ b _ h
    exact Fin.ext h
  · intro b hb
    have hb' : b < m := Finset.mem_range.mp hb
    exact ⟨⟨b, lt_of_lt_of_le hb' hm⟩, by simp [hb'], rfl⟩

/-- Downward closure for ordered pairs, including equality in either coordinate. -/
lemma pair_down {n : ℕ} {F : Finset (Finset (Fin n))} (hs : Shifted F)
    {a b i j : Fin n} (hab : a < b) (hij : i < j) (hia : i ≤ a) (hjb : j ≤ b)
    (he : {a,b} ∈ F) : {i,j} ∈ F := by
  classical
  have hib : i < b := lt_of_le_of_lt hia hab
  have he' : {i,b} ∈ F := by
    rcases eq_or_lt_of_le hia with h | h
    · simpa [h] using he
    · have h' := hs i a h {a,b} he (by simp) (by simp [ne_of_lt h, ne_of_lt hib])
      simpa [Finset.erase_insert, ne_of_lt hab, ne_of_gt hab] using h'
  rcases eq_or_lt_of_le hjb with h | h
  · simpa [h] using he'
  · have h' := hs j b h {i,b} he' (by simp) (by simp [ne_of_gt hij, ne_of_lt h])
    rw [Finset.erase_insert_of_ne (ne_of_lt hib), Finset.erase_singleton] at h'
    simpa only [Finset.insert_empty, Finset.pair_comm] using h'

/-- One of the `k` disjoint antidiagonal pairs is absent. -/
lemma missing_pair {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n)
    {F : Finset (Finset (Fin n))} (hm : MatchingFree k F) :
    ∃ i : ℕ, i < k ∧ ∃ (a b : Fin n), a.val = i ∧ b.val = 2*k-1-i ∧
      {a,b} ∉ F := by
  classical
  let a : Fin k → Fin n := fun i ↦ ⟨i.val, by have := i.isLt; omega⟩
  let b : Fin k → Fin n := fun i ↦ ⟨2*k-1-i.val, by have := i.isLt; omega⟩
  let e : Fin k → Finset (Fin n) := fun i ↦ {a i, b i}
  have hinj : Function.Injective e := by
    intro i j hij
    have h : a i ∈ e j := hij ▸ (by simp [e])
    simp only [e, Finset.mem_insert, Finset.mem_singleton] at h
    have hi := i.isLt
    have hj := j.isLt
    rcases h with h | h
    · apply Fin.ext
      have hv := congrArg (fun x : Fin n ↦ x.val) h
      exact hv
    · have hv := congrArg Fin.val h
      dsimp [a,b] at hv
      omega
  by_contra h
  have hall : ∀ i, e i ∈ F := by
    intro i
    by_contra hi
    exact h ⟨i.val, i.isLt, a i, b i, rfl, rfl, hi⟩
  apply hm
  refine ⟨Finset.univ.image e, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact hall i
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro s hs t ht hst
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    have hij : i ≠ j := fun h ↦ hst (congrArg e h)
    have hi := i.isLt
    have hj := j.isLt
    change Disjoint (e i) (e j)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    all_goals
      have hv := congrArg Fin.val (hx.symm.trans hy)
      dsimp [a,b] at hv
      have hv' : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      omega

/-- Count the clique plus the rectangle forced by one missing pair. -/
lemma card_bound {n i m : ℕ} (him : i < m) (hmn : m < n)
    {a b : Fin n} (ha : a.val = i) (hb : b.val = m)
    {F : Finset (Finset (Fin n))} (hu : Uniform 2 F) (hs : Shifted F)
    (hmiss : {a,b} ∉ F) : F.card ≤ m.choose 2 + i*(n-m) := by
  classical
  let P := Finset.univ.filter (fun x : Fin n ↦ x.val < m)
  let I := Finset.univ.filter (fun x : Fin n ↦ x.val < i)
  let Q := Finset.univ \ P
  have hP : P.card = m := prefix_card n m (by omega)
  have hI : I.card = i := prefix_card n i (by omega)
  have hQ : Q.card = n-m := by
    dsimp [Q]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hP]
  have hsub : F ⊆ P.powersetCard 2 ∪ ((I ×ˢ Q).image (fun p ↦ ({p.1,p.2} : Finset (Fin n)))) := by
    intro s he
    obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp (hu s he)
    wlog hlt : x < y generalizing x y
    · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxy)
      simpa only [Finset.pair_comm] using this y x hxy.symm
        (by simpa only [Finset.pair_comm] using he) hyx
    by_cases hym : y.val < m
    · apply Finset.mem_union_left
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, by simp [hxy]⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_trans hlt hym
      · simpa [P] using hym
    · have hxi : x.val < i := by
        by_contra hxi
        apply hmiss
        exact pair_down hs hlt (by change a.val < b.val; omega)
          (by change a.val ≤ x.val; omega) (by change b.val ≤ y.val; omega) he
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨(x,y), by simp [I,Q,P,hxi,hym], rfl⟩
  calc
    F.card ≤ (P.powersetCard 2 ∪ ((I ×ˢ Q).image (fun p ↦ ({p.1,p.2} : Finset (Fin n))))).card :=
      Finset.card_le_card hsub
    _ ≤ (P.powersetCard 2).card + ((I ×ˢ Q).image (fun p ↦ ({p.1,p.2} : Finset (Fin n)))).card :=
      Finset.card_union_le _ _
    _ ≤ (P.powersetCard 2).card + (I ×ˢ Q).card := Nat.add_le_add_left (Finset.card_image_le) _
    _ = m.choose 2 + i*(n-m) := by rw [Finset.card_powersetCard, Finset.card_product, hP,hI,hQ]

/-- The quadratic clique-plus-rectangle bound is at most its larger endpoint. -/
lemma endpoint_bound (n k i : ℕ) (hk : 0 < k) (hn : 2*k ≤ n) (hi : i < k) :
    (2*k-1-i).choose 2 + i*(n-(2*k-1-i)) ≤
      max ((2*k-1).choose 2) (n.choose 2 - (n-k+1).choose 2) := by
  have hkn : k ≤ n := by omega
  have hmn : 2*k-1-i ≤ n := by omega
  have hc : (n-k+1).choose 2 ≤ n.choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  have hcast : (↑(n.choose 2 - (n-k+1).choose 2) : ℚ) =
      (n:ℚ)*(n-1)/2 - ((n:ℚ)-k+1)*((n:ℚ)-k)/2 := by
    rw [Nat.cast_sub hc, Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast [Nat.cast_sub hkn]
    ring
  have hcastU : (↑((2*k-1-i).choose 2 + i*(n-(2*k-1-i))) : ℚ) =
      ((2*(k:ℚ)-1-i)*(2*k-2-i))/2 + i*(n-(2*k-1-i)) := by
    have h1 : 1 ≤ 2*k := by omega
    have h2 : i ≤ 2*k-1 := by omega
    push_cast [Nat.cast_sub hmn, Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_choose_two]
    ring
  have hcastA : (↑((2*k-1).choose 2) : ℚ) = (2*(k:ℚ)-1)*(2*k-2)/2 := by
    rw [Nat.cast_choose_two]
    push_cast [Nat.cast_sub (show 1 ≤ 2*k by omega)]
    ring
  have hik : (i:ℚ) ≤ k-1 := by
    have h : (i:ℚ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by omega)
    linarith
  have hi0 : (0:ℚ) ≤ i := Nat.cast_nonneg _
  have hk1 : (1:ℚ) ≤ k := by exact_mod_cast hk
  have hquad : (i:ℚ)^2 ≤ (k-1)*i := by nlinarith
  by_cases hkeq : k = 1
  · subst k
    have hi0 : i = 0 := by omega
    simp [hi0]
  have hkgt : (1:ℚ) < k := by exact_mod_cast (show 1 < k by omega)
  by_cases hAB : (2*k-1).choose 2 ≤ n.choose 2 - (n-k+1).choose 2
  · rw [max_eq_right hAB]
    have hAB' : (↑((2*k-1).choose 2) : ℚ) ≤ ↑(n.choose 2 - (n-k+1).choose 2) := by exact_mod_cast hAB
    rw [hcastA,hcast] at hAB'
    apply_mod_cast (show (↑((2*k-1-i).choose 2 + i*(n-(2*k-1-i))) : ℚ) ≤
      (↑(n.choose 2 - (n-k+1).choose 2) : ℚ) from ?_)
    rw [hcastU,hcast]
    have hslope : 0 ≤ 2*(n:ℚ)-5*k+2 := by nlinarith
    have hprod := mul_nonneg (show 0 ≤ (k:ℚ)-1-i by linarith) hslope
    nlinarith
  · rw [max_eq_left (le_of_not_ge hAB)]
    have hAB' : (↑(n.choose 2 - (n-k+1).choose 2) : ℚ) ≤ ↑((2*k-1).choose 2) := by
      exact_mod_cast (le_of_not_ge hAB)
    rw [hcastA,hcast] at hAB'
    apply_mod_cast (show (↑((2*k-1-i).choose 2 + i*(n-(2*k-1-i))) : ℚ) ≤
      (↑((2*k-1).choose 2) : ℚ) from ?_)
    rw [hcastU,hcastA]
    have hslope : 2*(n:ℚ)-5*k+2 ≤ 0 := by nlinarith
    have hprod := mul_nonpos_of_nonneg_of_nonpos hi0 hslope
    nlinarith

/-- The extremal upper bound for shifted graphs. -/
theorem shifted_card_bound {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n)
    {F : Finset (Finset (Fin n))} (hu : Uniform 2 F)
    (hm : MatchingFree k F) (hs : Shifted F) :
    F.card ≤ max ((2*k-1).choose 2) (n.choose 2 - (n-k+1).choose 2) := by
  obtain ⟨i, hi, a, b, ha, hb, hmiss⟩ := missing_pair hk hn hm
  exact (card_bound (by omega) (by omega) ha hb hu hs hmiss).trans
    (endpoint_bound n k i hk hn hi)

end Erdos1020.RankTwo

namespace Erdos1020

/-- All forbidden matching sizes in rank two (the graph matching theorem). -/
theorem formula_rank_two (k n : ℕ) (hk : 0 < k) (hn : 2*k-1 ≤ n) :
    sSup (admissibleEdgeCounts n 2 k) =
      max ((2*k-1).choose 2) (n.choose 2 - (n-k+1).choose 2) := by
  by_cases hlt : n < 2*k
  · have heq : n = 2*k-1 := by omega
    subst n
    exact formula_at_min_n 2 k (by decide) hk
  · refine le_antisymm ?_ (max_lower_bound n 2 k (by decide) hk hn)
    apply csSup_le'
    intro c hc
    obtain ⟨F, hcard, hu, hm, hs⟩ := Shifting.exists_shifted_of_admissibleEdgeCounts hc
    rw [← hcard]
    exact RankTwo.shifted_card_bound hk (by omega) hu hm hs

namespace CriticalReduction

/-- The rank-two base in the safe-subtraction convention. -/
theorem formula_rank_two (k : ℕ) (hk : 0 < k) : Formula 2 k := by
  intro n hn
  rw [A, B_eq_original n 2 k hk (by omega)]
  exact Erdos1020.formula_rank_two k n hk hn

end CriticalReduction
end Erdos1020
