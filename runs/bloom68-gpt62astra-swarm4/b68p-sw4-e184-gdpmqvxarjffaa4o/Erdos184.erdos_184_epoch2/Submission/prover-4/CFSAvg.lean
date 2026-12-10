import Submission.CFSTypes
import Submission.CFSAvBlocks
import Submission.CFSAvPeel

/-! # From vertex order to average degree

After removing long cycles we partition into blocks whose orders are `O(d+1)`
and whose total order is at most `2*n`. A single scale, obtained by rounding
up a 100th root, therefore suffices for every application of `VertexInput`.
-/

namespace EG.CFS.Avg

variable {V : Type*} [DecidableEq V]

private theorem reduces_union {A B : Finset (Sym2 V)} {c₁ c₂ m₁ m₂ : ℕ}
    (hd : Disjoint A B) (ha : Reduces A c₁ m₁) (hb : Reduces B c₂ m₂) :
    Reduces (A ∪ B) (c₁+c₂) (m₁+m₂) := by
  obtain ⟨G,hGA,hcG,hmG⟩ := ha
  obtain ⟨H,hHB,hcH,hmH⟩ := hb
  refine ⟨G ∪ H, Finset.union_subset_union hGA hHB,
    (cost_union_le (hd.mono hGA hHB)).trans (Nat.add_le_add hcG hcH), ?_⟩
  have hrem : (A ∪ B) \ (G ∪ H) ⊆ (A \ G) ∪ (B \ H) := by
    intro e he
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at he ⊢
    tauto
  exact (Finset.card_le_card hrem).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hmG hmH))

private theorem disjoint_allEdges {A : Finset (Sym2 V)} {P : List (Block V)}
    (h : ∀ z ∈ P, Disjoint A z.1) : Disjoint A (allEdges P) := by
  induction P with
  | nil => simp [allEdges]
  | cons z P ih =>
    obtain ⟨hz,ht⟩ := List.forall_mem_cons.mp h
    exact Finset.disjoint_union_right.mpr ⟨hz,ih ht⟩

/-- Sum both budgets of the reductions on disjoint edge sets. -/
private theorem reduce_blocks (P : List (Block V)) (K M : ℕ)
    (hd : P.Pairwise (fun a b ↦ Disjoint a.1 b.1))
    (h : ∀ z ∈ P, Reduces z.1 (K*z.2.card) (M*z.2.card)) :
    Reduces (allEdges P) (K*totalOrder P) (M*totalOrder P) := by
  induction P with
  | nil =>
    refine ⟨∅, by simp, ?_, ?_⟩
    · exact (cost_le_card _).trans (Nat.zero_le _)
    · simp [allEdges, totalOrder]
  | cons z P ih =>
    obtain ⟨hz,ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨hzd,hdt⟩ := List.pairwise_cons.mp hd
    change Reduces (z.1 ∪ allEdges P) (K*(z.2.card + totalOrder P)) (M*(z.2.card + totalOrder P))
    rw [Nat.mul_add, Nat.mul_add]
    exact reduces_union (disjoint_allEdges hzd) hz (ih hdt ht)

/-- Integer budgets at any admissible common scale: the cycle peel costs at
most `n` and the remaining blocks cost at most `2*K*n` in total. -/
private theorem reduce_at_scale {K r₀ : ℕ} (hv : VertexInput V K r₀)
    (E : Finset (Sym2 V)) (n d r : ℕ) (hs : simple E) (hn : (verts E).card ≤ n)
    (hnd : E.card ≤ n*d) (hr : r₀ ≤ r) (hm : 3*(d+3+1) ≤ r^100) :
    ∃ F ⊆ E, cost (E \ F) ≤ (1+2*K)*n ∧ F.card ≤ 2*K*n*r^99 := by
  let L := d+3
  obtain ⟨H,hHE,hpeel,hshort⟩ := peel E L (by dsimp [L]; omega)
  have hcheap : cost (E \ H) ≤ n := Nat.le_of_mul_le_mul_right
    (hpeel.trans (hnd.trans (Nat.mul_le_mul_left n (by dsimp [L]; omega)))) (by dsimp [L]; omega)
  obtain ⟨P,hP⟩ := localize H (verts E) L (Finset.biUnion_subset_biUnion_of_subset_left _ hHE) hshort
  have hred := reduce_blocks P K (K*r^99) hP.separate (by
    intro z hz
    obtain ⟨he,hvZ,hmZ⟩ := hP.part z hz
    rw [Nat.mul_right_comm K (r^99) z.2.card]
    exact hv r hr z.1 z.2 (fun x hx ↦ hs x (hHE (he hx))) hvZ (hmZ.trans hm))
  rw [hP.unite] at hred
  obtain ⟨G,hGH,hc,hf⟩ := hred
  have htotal : totalOrder P ≤ 2*n := hP.total.trans (Nat.mul_le_mul_left _ hn)
  have hcost : cost G ≤ 2*K*n := calc
    _ ≤ K*(2*n) := hc.trans (Nat.mul_le_mul_left _ htotal)
    _ = _ := by ac_rfl
  have hcard : (H \ G).card ≤ 2*K*n*r^99 := calc
    _ ≤ (K*r^99)*(2*n) := hf.trans (Nat.mul_le_mul_left _ htotal)
    _ = _ := by ac_rfl
  have hFH : H \ G ⊆ H := Finset.sdiff_subset
  refine ⟨H \ G, hFH.trans hHE, ?_, hcard⟩
  have hu := Finset.sdiff_union_sdiff_cancel hHE hFH
  rw [Finset.sdiff_sdiff_eq_self hGH] at hu
  calc
    cost (E \ (H \ G)) = cost ((E \ H) ∪ G) := congrArg cost hu.symm
    _ ≤ cost (E \ H) + cost G := cost_union_le (Finset.sdiff_disjoint.mono_right hGH)
    _ ≤ n + 2*K*n := Nat.add_le_add hcheap hcost
    _ = (1+2*K)*n := by rw [Nat.add_mul, Nat.one_mul]

/-- Round the 100th root up at a cost depending only on `r₀`. -/
private theorem scale (d r₀ : ℕ) :
    ∃ r : ℕ, r₀ ≤ r ∧ 3*(d+3+1) ≤ r^100 ∧
      ((r^99 : ℕ) : ℝ) ≤ (((2*(r₀+12))^99 : ℕ) : ℝ) * (1+(d:ℝ))^(99/100 : ℝ) := by
  let b := 1 + (d : ℝ)
  let t := b^(1/100 : ℝ)
  let N := ⌈t⌉₊
  let r := (r₀+12)*N
  have hb : 1 ≤ b := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have ht : 1 ≤ t := Real.one_le_rpow hb (by norm_num)
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have htN : t ≤ (N : ℝ) := Nat.le_ceil _
  have hN : 1 ≤ N := by exact_mod_cast ht.trans htN
  have hpow (k : ℕ) : t^k = b^((1/100 : ℝ)*k) := by
    rw [Real.rpow_mul hb₀, Real.rpow_natCast]
  have ht100 : t^100 = b := by rw [hpow]; norm_num
  have ht99 : t^99 = b^(99/100 : ℝ) := by rw [hpow]; norm_num
  have hbN : d+1 ≤ N^100 := by
    have h : (d:ℝ)+1 ≤ (N:ℝ)^100 := by
      rw [add_comm (d:ℝ)]; exact ht100.symm.le.trans (pow_le_pow_left₀ ht₀ htN _)
    exact_mod_cast h
  refine ⟨r, ?_, ?_, ?_⟩
  · calc
      r₀ ≤ (r₀+12)*1 := by simp
      _ ≤ r := Nat.mul_le_mul_left _ hN
  · calc
      3*(d+3+1) ≤ 12*(d+1) := by omega
      _ ≤ (r₀+12)^100 * N^100 := Nat.mul_le_mul
        ((by omega : 12 ≤ r₀+12).trans (Nat.le_self_pow (by decide : 100 ≠ 0) _)) hbN
      _ = r^100 := (mul_pow ..).symm
  · have hN' : (N:ℝ) ≤ 2*t := by
      have := Nat.ceil_lt_add_one ht₀
      change (⌈t⌉₊ : ℝ) ≤ 2*t
      linarith
    have hr' : (r:ℝ) ≤ ((2*(r₀+12) : ℕ) : ℝ)*t := calc
      (r:ℝ) = ((r₀+12 : ℕ) : ℝ)*N := Nat.cast_mul ..
      _ ≤ ((r₀+12 : ℕ) : ℝ)*(2*t) := mul_le_mul_of_nonneg_left hN' (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
    calc
      ((r^99 : ℕ) : ℝ) = (r:ℝ)^99 := Nat.cast_pow ..
      _ ≤ (((2*(r₀+12) : ℕ) : ℝ)*t)^99 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr' _
      _ = _ := by rw [mul_pow, ht99, Nat.cast_pow]

private theorem price (k n b : ℕ) (z : ℝ) :
    ((k*n : ℕ) : ℝ) * ((b:ℝ)*z) = ((k*b : ℕ) : ℝ) * n * z := by
  rw [Nat.cast_mul, Nat.cast_mul]; ring

end EG.CFS.Avg

namespace EG

open CFS CFS.Avg in
/-- A uniform reduction for graphs supported on at most `r^100` vertices gives
a power-saving reduction in the average-degree parameter, with exponent `99/100`. -/
theorem degreeReduction_of_vertex {V : Type*} [DecidableEq V]
    (hv : ∃ K r₀, CFS.VertexInput V K r₀) :
    ∃ (C : ℕ) (a : ℝ), 0 < a ∧ a < 1 ∧
    ∀ (E : Finset (Sym2 V)) (n d : ℕ), simple E → (verts E).card ≤ n → E.card ≤ n*d →
      ∃ F ⊆ E, cost (E \ F) ≤ C*n ∧ (F.card : ℝ) ≤ (C : ℝ)*n*(1+(d : ℝ))^a := by
  obtain ⟨K,r₀,hv⟩ := hv
  let b := (2*(r₀+12))^99
  let C := (1+2*K)*b
  have hb : 1 ≤ b := Nat.one_le_pow _ _ (by omega)
  have hKcost : 1+2*K ≤ C := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (1+2*K) hb
  have hKrem : (2*K)*b ≤ C := Nat.mul_le_mul_right b (by omega)
  refine ⟨C, 99/100, by norm_num, by norm_num, ?_⟩
  intro E n d hs hn hnd
  obtain ⟨r,hr,hm,hr'⟩ := scale d r₀
  obtain ⟨F,hFE,hc,hcard⟩ := reduce_at_scale hv E n d r hs hn hnd hr hm
  refine ⟨F, hFE, hc.trans (Nat.mul_le_mul_right n hKcost), ?_⟩
  have hKremR : (((2*K)*b : ℕ) : ℝ) ≤ (C:ℝ) := Nat.cast_le.mpr hKrem
  have hp : 0 ≤ (1+(d:ℝ))^(99/100 : ℝ) := Real.rpow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg d)) _
  calc
    (F.card : ℝ) ≤ ((2*K*n : ℕ) : ℝ) * ((r^99 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ((2*K*n : ℕ) : ℝ) * ((b:ℝ) * (1+(d:ℝ))^(99/100:ℝ)) :=
      mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _)
    _ = (((2*K)*b : ℕ) : ℝ) * n * (1+(d:ℝ))^(99/100:ℝ) := price _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKremR (Nat.cast_nonneg n)) hp

end EG
