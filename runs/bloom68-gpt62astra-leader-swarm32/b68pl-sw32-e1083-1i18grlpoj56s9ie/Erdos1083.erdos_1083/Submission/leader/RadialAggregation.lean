import Mathlib

/-! Finite incidence aggregation used in the radial direction estimate. All
algebraic geometry is represented by explicit, separately checkable hypotheses. -/

open Finset

namespace Erdos1083.Radial

variable {α ι β γ : Type*}

private def hit [DecidableEq α] (s : Finset α) (x : α) : ℕ := if x ∈ s then 1 else 0

private theorem sum_hit [DecidableEq α] (A s : Finset α) (hs : s ⊆ A) :
    ∑ x ∈ A, hit s x = s.card := by
  simp [hit, inter_eq_right.mpr hs]

private theorem hit_mul [DecidableEq α] (a b : Finset α) (x : α) :
    hit a x * hit b x = hit (a ∩ b) x := by
  by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> simp [hit, ha, hb]

/-- Large subsets of a finite host with small pairwise overlaps have at most
 twice the total host population, counting multiplicities. -/
theorem heavy_host_packing [DecidableEq α]
    (A : Finset α) (K : Finset ι) (host : ι → Finset α) (T U : ℕ)
    (hs : ∀ k ∈ K, host k ⊆ A) (hlarge : ∀ k ∈ K, T ≤ (host k).card)
    (hpair : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (host i ∩ host j).card ≤ U)
    (hscale : 2 * A.card * U ≤ T ^ 2) :
    ∑ i ∈ K, (host i).card ≤ 2 * A.card := by
  classical
  let S := ∑ i ∈ K, (host i).card
  let d x := ∑ i ∈ K, hit (host i) x
  have hS : ∑ x ∈ A, d x = S := by
    dsimp [d, S]
    rw [sum_comm]
    exact sum_congr rfl fun i hi => sum_hit A (host i) (hs i hi)
  have hsquare : ∑ x ∈ A, (d x)^2 = ∑ i ∈ K, ∑ j ∈ K, (host i ∩ host j).card := by
    dsimp [d]
    simp_rw [pow_two, sum_mul, mul_sum, hit_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    exact sum_congr rfl fun j hj => sum_hit A _ (inter_subset_left.trans (hs i hi))
  have hsecond : ∑ x ∈ A, (d x)^2 ≤ S + K.card ^ 2 * U := by
    rw [hsquare]
    calc
      _ ≤ ∑ i ∈ K, ∑ j ∈ K, ((if j = i then (host i).card else 0) + U) := by
        apply sum_le_sum; intro i hi; apply sum_le_sum; intro j hj
        by_cases he : j = i
        · simp [he]
        · simpa [he] using hpair i hi j hj (Ne.symm he)
      _ = _ := by simp [sum_add_distrib, sum_ite_eq', S, pow_two, mul_assoc]
  have hc := (sq_sum_le_card_mul_sum_sq (s := A) (f := d)).trans (Nat.mul_le_mul_left _ hsecond)
  rw [hS] at hc
  have hKT : K.card * T ≤ S := by simpa [S] using K.card_nsmul_le_sum (fun i => (host i).card) T hlarge
  have hf : 2 * (A.card * (K.card ^ 2 * U)) ≤ S ^ 2 := calc
    _ = K.card ^ 2 * (2 * A.card * U) := by ring
    _ ≤ K.card ^ 2 * T ^ 2 := Nat.mul_le_mul_left _ hscale
    _ = (K.card * T) ^ 2 := by ring
    _ ≤ S ^ 2 := Nat.pow_le_pow_left hKT 2
  change S ≤ _
  by_contra! hn
  have hh : 2 * A.card * S < S * S := Nat.mul_lt_mul_of_pos_right hn (by omega)
  nlinarith

/-- Finite weighted host packing. The sets indexed by `K` are carriers, `mass`
 is their assigned population, and `C` bounds the population of every carrier
 with more than `T` hosts. -/
theorem weighted_host_sum [DecidableEq α]
    (A : Finset α) (K : Finset ι) (host : ι → Finset α) (mass : ι → ℕ)
    (T U C : ℕ) (hs : ∀ i ∈ K, host i ⊆ A)
    (hpop : ∀ i ∈ K, T < (host i).card → mass i ≤ C)
    (hpair : ∀ i ∈ K, T < (host i).card → ∀ j ∈ K, T < (host j).card →
      i ≠ j → (host i ∩ host j).card ≤ U)
    (hscale : 2 * A.card * U ≤ T ^ 2) :
    ∑ i ∈ K, (host i).card * mass i ≤
      T * (∑ i ∈ K, mass i) + 2 * A.card * C := by
  classical
  let H := K.filter fun i => T < (host i).card
  have hpack : ∑ i ∈ H, (host i).card ≤ 2 * A.card :=
    heavy_host_packing A H host T U
      (fun i hi => hs i (mem_filter.mp hi).1)
      (fun _ hi => (mem_filter.mp hi).2.le)
      (fun i hi j hj => hpair i (mem_filter.mp hi).1 (mem_filter.mp hi).2
        j (mem_filter.mp hj).1 (mem_filter.mp hj).2) hscale
  calc
    _ ≤ ∑ i ∈ K, (T * mass i + if T < (host i).card then (host i).card * C else 0) := by
      apply sum_le_sum; intro i hi
      by_cases h : T < (host i).card
      · simp only [if_pos h]
        exact (Nat.mul_le_mul_left _ (hpop i hi h)).trans (by omega)
      · simpa [h] using Nat.mul_le_mul_right (mass i) (le_of_not_gt h)
    _ = T * (∑ i ∈ K, mass i) + (∑ i ∈ H, (host i).card) * C := by
      simp only [sum_add_distrib, mul_sum, sum_mul, H, sum_filter, ite_mul, zero_mul]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right C hpack) _

/-- Raw incidences at a fixed degree scale. The finite set `Q a` is the set
 of points selected by the query cone at pin `a`; `bag i` is the population
 assigned to the `i`-th covering curve, and `host i` lists the pins whose cone
 contains that curve. Only proper intersections invoke the degree test. -/
theorem incidence_of_curve_cover [DecidableEq α] [DecidableEq β]
    (A : Finset α) (K : Finset ι) (Q : α → Finset β) (bag : ι → Finset β)
    (host : ι → Finset α) (deg : ι → ℕ) (h T U C : ℕ)
    (hcov : ∀ a ∈ A, Q a ⊆ K.biUnion bag)
    (hs : ∀ i ∈ K, host i ⊆ A)
    (hproper : ∀ a ∈ A, ∀ i ∈ K, a ∉ host i → (Q a ∩ bag i).card ≤ h * deg i)
    (hpop : ∀ i ∈ K, T < (host i).card → (bag i).card ≤ C)
    (hpair : ∀ i ∈ K, T < (host i).card → ∀ j ∈ K, T < (host j).card →
      i ≠ j → (host i ∩ host j).card ≤ U)
    (hscale : 2 * A.card * U ≤ T ^ 2) :
    ∑ a ∈ A, (Q a).card ≤ A.card * h * (∑ i ∈ K, deg i) +
      T * (∑ i ∈ K, (bag i).card) + 2 * A.card * C := by
  classical
  have hq a (ha : a ∈ A) : (Q a).card ≤ ∑ i ∈ K, (Q a ∩ bag i).card := by
    apply le_trans (b := (K.biUnion fun i => Q a ∩ bag i).card) _ card_biUnion_le
    apply card_le_card
    intro x hx
    rcases mem_biUnion.mp (hcov a ha hx) with ⟨i, hi, hix⟩
    exact mem_biUnion.mpr ⟨i, hi, mem_inter.mpr ⟨hx,hix⟩⟩
  have hby i (hi : i ∈ K) :
      ∑ a ∈ A, (Q a ∩ bag i).card ≤ A.card * (h * deg i) + (host i).card * (bag i).card := by
    calc
      _ ≤ ∑ a ∈ A, (h * deg i + hit (host i) a * (bag i).card) := by
        apply sum_le_sum; intro a ha
        by_cases hh : a ∈ host i
        · simpa [hit,hh] using (card_le_card (inter_subset_right (s₁ := Q a) (s₂ := bag i))).trans
            (Nat.le_add_left (bag i).card (h * deg i))
        · simpa [hit,hh] using hproper a ha i hi hh
      _ = _ := by rw [sum_add_distrib, sum_const, ← sum_mul, sum_hit A _ (hs i hi)]; simp
  calc
    _ ≤ ∑ a ∈ A, ∑ i ∈ K, (Q a ∩ bag i).card := sum_le_sum hq
    _ = ∑ i ∈ K, ∑ a ∈ A, (Q a ∩ bag i).card := sum_comm
    _ ≤ ∑ i ∈ K, (A.card * (h * deg i) + (host i).card * (bag i).card) := sum_le_sum hby
    _ = A.card * h * (∑ i ∈ K, deg i) + (∑ i ∈ K, (host i).card * (bag i).card) := by
      simp [sum_add_distrib, mul_sum, mul_assoc]
    _ ≤ _ := by
      rw [add_assoc]
      exact Nat.add_le_add_left (weighted_host_sum A K host (fun i => (bag i).card) T U C
        hs hpop hpair hscale) _

/-- Convenient normalized version: on degree-`h` queries, assume total cover
 degree at most `E`, total bag mass at most `n`, heavy threshold `h*T₀`,
 heavy bag population at most `h*C₀`, and at most `n` pins. The output is
 linear in `h` as required for dyadic pigeonholing. -/
theorem incidence_at_scale [DecidableEq α] [DecidableEq β]
    (A : Finset α) (K : Finset ι) (Q : α → Finset β) (bag : ι → Finset β)
    (host : ι → Finset α) (deg : ι → ℕ) (h T₀ U C₀ E n : ℕ)
    (hcov : ∀ a ∈ A, Q a ⊆ K.biUnion bag)
    (hs : ∀ i ∈ K, host i ⊆ A)
    (hproper : ∀ a ∈ A, ∀ i ∈ K, a ∉ host i → (Q a ∩ bag i).card ≤ h * deg i)
    (hpop : ∀ i ∈ K, h * T₀ < (host i).card → (bag i).card ≤ h * C₀)
    (hpair : ∀ i ∈ K, h * T₀ < (host i).card → ∀ j ∈ K, h * T₀ < (host j).card →
      i ≠ j → (host i ∩ host j).card ≤ U)
    (hscale : 2 * A.card * U ≤ (h * T₀)^2)
    (hE : ∑ i ∈ K, deg i ≤ E) (hn : A.card ≤ n) (hN : ∑ i ∈ K, (bag i).card ≤ n) :
    ∑ a ∈ A, (Q a).card ≤ h * (n * (E + T₀ + 2 * C₀)) := by
  calc
    _ ≤ _ := incidence_of_curve_cover A K Q bag host deg h (h*T₀) U (h*C₀)
      hcov hs hproper hpop hpair hscale
    _ ≤ n * h * E + h * T₀ * n + 2 * n * (h*C₀) := by gcongr
    _ = _ := by ring

/-- Select one bad query per pin and bin by its positive integer degree. If
 every possible assignment of degree at most `h` has total cost at most
 `h*V`, all except at most `2*V*(log₂ W+1)/cap` pins satisfy *every*
 query of degree up to `W`, with individual bound `cap*degree`. Neither the
 set of queries nor the admissible family is required to be finite. -/
theorem typical_pins [Nonempty γ] (A : Finset α) (adm : α → γ → Prop)
    (deg cost : α → γ → ℕ) (W cap V : ℕ)
    (havg : ∀ B ⊆ A, ∀ (j : ℕ) (pick : α → γ),
      (∀ a ∈ B, adm a (pick a) ∧ deg a (pick a) ≤ 2 ^ (j+1)) →
      (∑ a ∈ B, cost a (pick a)) ≤ 2 ^ (j+1) * V) :
    ∃ Bad ⊆ A, Bad.card * cap ≤ 2 * V * (W.log2+1) ∧
      ∀ a ∈ A, a ∉ Bad → ∀ q, adm a q → 0 < deg a q → deg a q ≤ W →
      cost a q ≤ cap * deg a q := by
  classical
  let pred := fun a => ∃ q, adm a q ∧ 0 < deg a q ∧ deg a q ≤ W ∧ cap * deg a q < cost a q
  let Bad := A.filter pred
  let pick : α → γ := fun a => if h : pred a then Classical.choose h else Classical.ofNonempty
  have hw a (ha : a ∈ Bad) : adm a (pick a) ∧ 0 < deg a (pick a) ∧ deg a (pick a) ≤ W ∧
      cap * deg a (pick a) < cost a (pick a) := by
    have hp : pred a := (mem_filter.mp ha).2
    simpa [pick, hp] using Classical.choose_spec hp
  let bucket : α → ℕ := fun a => (deg a (pick a)).log2
  have hj a (ha : a ∈ Bad) : bucket a ∈ range (W.log2+1) := by
    rcases hw a ha with ⟨_,hpos,hle,_⟩
    apply mem_range.mpr; exact Nat.lt_succ_of_le <| (Nat.le_log2 (by omega)).mpr
      ((Nat.log2_self_le (Nat.ne_of_gt hpos)).trans hle)
  have hbin (j : ℕ) :
      ∑ a ∈ Bad.filter (fun a => bucket a = j), cap ≤ 2 * V := by
    let B := Bad.filter fun a => bucket a = j
    have hp a (ha : a ∈ B) : adm a (pick a) ∧ 0 < deg a (pick a) ∧ deg a (pick a) ≤ W ∧
        cap * deg a (pick a) < cost a (pick a) := hw a (mem_filter.mp ha).1
    have hb a (ha : a ∈ B) : (deg a (pick a)).log2 = j := (mem_filter.mp ha).2
    have hu := havg B (Subset.trans (filter_subset ..) (filter_subset ..)) j pick (by
      intro a ha
      refine ⟨(hp a ha).1, le_of_lt ?_⟩
      apply (Nat.log2_lt (Nat.ne_of_gt (hp a ha).2.1)).mp
      simp [hb a ha])
    have hl : 2 ^ j * (∑ a ∈ B, cap) ≤ ∑ a ∈ B, cost a (pick a) := by
      rw [mul_sum]; apply sum_le_sum; intro a ha
      have ha₀ : 2 ^ j ≤ deg a (pick a) := by
        rw [← hb a ha]; exact Nat.log2_self_le (Nat.ne_of_gt (hp a ha).2.1)
      exact (Nat.mul_le_mul_right cap ha₀).trans (by rw [mul_comm]; exact (hp a ha).2.2.2.le)
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ j) _ (Nat.pow_pos (by decide))
    change 2 ^ j * (∑ a ∈ B, cap) ≤ _
    calc _ ≤ _ := hl.trans hu
         _ = _ := by rw [pow_succ]; ring
  refine ⟨Bad, filter_subset .., ?_, ?_⟩
  · calc
      Bad.card * cap = ∑ a ∈ Bad, cap := by simp
      _ = ∑ j ∈ range (W.log2+1), ∑ a ∈ Bad.filter (fun a => bucket a = j), cap :=
        (sum_fiberwise_of_maps_to hj (fun _ => cap)).symm
      _ ≤ ∑ _ ∈ range (W.log2+1), 2 * V := sum_le_sum fun j _ => hbin j
      _ = _ := by simp [mul_comm]
  · intro a ha hn q hq hpos hle
    by_contra! hex
    exact hn (mem_filter.mpr ⟨ha, ⟨q, hq, hpos, hle, hex⟩⟩)

end Erdos1083.Radial
