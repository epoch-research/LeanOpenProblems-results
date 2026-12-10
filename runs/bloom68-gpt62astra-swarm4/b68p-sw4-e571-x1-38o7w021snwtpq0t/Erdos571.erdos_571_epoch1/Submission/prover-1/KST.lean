import FormalConjecturesUtil

/-! # An asymmetric Kővári–Sós–Turán bound

Counting stars with distinct leaves gives a polynomial purely in the sizes of the parts.
We apply this inequality to the extremal number of complete bipartite graphs.
-/

open SimpleGraph Finset Fintype Filter Asymptotics

namespace Erdos571.KST

/-- The complete bipartite graph with `s` and `t` vertices in its parts. -/
abbrev K (s t : ℕ) := completeBipartiteGraph (Fin s) (Fin t)

section Counting
variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Double-count stars with centers in `A` and `s` distinct leaves in `B`. -/
lemma count_stars {s t : ℕ} (h : (K s t).Free G) (A B : Finset V) :
    ∑ v ∈ A, (#(B.filter (G.Adj v))).choose s ≤ (t - 1) * (#B).choose s := by
  classical
  let r (v : V) (S : Finset V) := S ⊆ B.filter (G.Adj v)
  have eq (v : V) : (B.powersetCard s).bipartiteAbove r v = (B.filter (G.Adj v)).powersetCard s := by
    ext S
    simp only [mem_bipartiteAbove, mem_powersetCard, r]
    constructor
    · rintro ⟨⟨_, hcard⟩, hsub⟩
      exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨hsub.trans (filter_subset _ _), hcard⟩, hsub⟩
  have below (S : Finset V) (hS : S ∈ B.powersetCard s) : #(A.bipartiteBelow r S) ≤ t - 1 := by
    by_contra! hb
    have ht : t ≤ #(A.bipartiteBelow r S) := by omega
    obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq ht
    refine h (completeBipartiteGraph_isContained_iff.mpr ⟨S, T, by simpa using (mem_powersetCard.mp hS).2, by simpa using hcard, ?_⟩)
    intro x hx v hv
    have hsub := (mem_bipartiteBelow r).mp (hT hv)
    exact ((mem_filter.mp (hsub.2 hx)).2).symm
  calc
    _ = ∑ v ∈ A, #((B.powersetCard s).bipartiteAbove r v) := by simp_rw [eq, card_powersetCard]
    _ = ∑ S ∈ B.powersetCard s, #(A.bipartiteBelow r S) := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _S ∈ B.powersetCard s, (t - 1) := sum_le_sum below
    _ = _ := by simp [Nat.mul_comm]

/-- KST, in integral form. The subtraction accounts for small degrees. -/
lemma count_pow {s t : ℕ} (h : (K (s+1) t).Free G) (A B : Finset V) :
    (∑ v ∈ A, (#(B.filter (G.Adj v)) - s)) ^ (s+1) ≤ #A ^ s * ((t - 1) * #B ^ (s+1)) := by
  have hs := count_stars h A B
  have hp : ∑ v ∈ A, (#(B.filter (G.Adj v)) - s) ^ (s+1) ≤ (t - 1) * #B ^ (s+1) := calc
    _ ≤ ∑ v ∈ A, (#(B.filter (G.Adj v))).descFactorial (s+1) := by
      apply sum_le_sum
      intro v _
      simpa only [Nat.add_sub_add_right] using Nat.pow_sub_le_descFactorial (#(B.filter (G.Adj v))) (s+1)
    _ = (s+1).factorial * ∑ v ∈ A, (#(B.filter (G.Adj v))).choose (s+1) := by
      simp_rw [Nat.descFactorial_eq_factorial_mul_choose, mul_sum]
    _ ≤ (s+1).factorial * ((t - 1) * (#B).choose (s+1)) := Nat.mul_le_mul_left _ hs
    _ = (t - 1) * (#B).descFactorial (s+1) := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  exact (pow_sum_le_card_mul_sum_pow (s := A) (fun v _ => Nat.zero_le (#(B.filter (G.Adj v)) - s)) s).trans
    (Nat.mul_le_mul_left _ hp)

/-- Asymmetric KST estimate for the number of ordered edges from `A` into `B`. -/
lemma asymmetric {s t : ℕ} (h : (K (s+1) t).Free G) (A B : Finset V) :
    (∑ v ∈ A, #(B.filter (G.Adj v)) : ℕ) ≤
      (#A : ℝ) * s + (#A : ℝ) ^ ((s : ℝ)/(s+1)) * #B * ((t - 1 : ℕ) : ℝ) ^ ((s+1 : ℕ) : ℝ)⁻¹ := by
  let z := ∑ v ∈ A, (#(B.filter (G.Adj v)) - s)
  have hp : (z:ℝ) ^ (s+1) ≤ (#A : ℝ) ^ s * (((t - 1 : ℕ) : ℝ) * (#B : ℝ) ^ (s+1)) := by
    exact_mod_cast count_pow h A B
  have hA : ((#A : ℝ) ^ ((s : ℝ)/(s+1))) ^ (s+1) = (#A : ℝ) ^ s := by
    rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_add_one, div_mul_cancel₀, Real.rpow_natCast]
    positivity
  have hz : (z:ℝ) ≤ (#A : ℝ) ^ ((s : ℝ)/(s+1)) * #B * ((t - 1 : ℕ) : ℝ) ^ ((s+1 : ℕ) : ℝ)⁻¹ := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero s) (by positivity)
    rw [mul_pow, mul_pow, hA, Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero _)]
    simpa only [mul_left_comm, mul_assoc, mul_comm] using hp
  have h0 : ∑ v ∈ A, #(B.filter (G.Adj v)) ≤ #A * s + z := calc
    _ ≤ ∑ v ∈ A, (s + (#(B.filter (G.Adj v)) - s)) := by apply sum_le_sum; intros; omega
    _ = _ := by simp [z, sum_add_distrib]
  exact (show (∑ v ∈ A, #(B.filter (G.Adj v)) : ℕ) ≤ (#A : ℝ) * s + (z : ℝ) by exact_mod_cast h0).trans
    (add_le_add_right hz _)

end Counting

/-- Complete bipartite graphs have upper Turán exponent `2 - 1 / (s+1)`. -/
theorem upper (s t : ℕ) : IsBigO atTop (fun n : ℕ ↦ (extremalNumber n (K (s+1) t) : ℝ))
    (fun n : ℕ ↦ (n : ℝ) ^ (2 - ((s+1 : ℕ) : ℝ)⁻¹)) := by
  let c := ((t - 1 : ℕ) : ℝ) ^ ((s+1 : ℕ) : ℝ)⁻¹
  apply IsBigO.of_bound ((s:ℝ) + c)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (by dsimp [c]; positivity)).mpr
  intro G _ h
  have hc := asymmetric h univ univ
  simp only [← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree,
    G.sum_degrees_eq_twice_card_edges, card_univ, Fintype.card_fin] at hc
  simp only [Fintype.card_fin]
  have hr : (2 - ((s+1 : ℕ) : ℝ)⁻¹) = 1 + (s:ℝ)/(s+1) := by push_cast; field_simp; ring
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hle : (n:ℝ) ≤ (n:ℝ)^(2 - ((s+1 : ℕ) : ℝ)⁻¹) := by
    nth_rw 1 [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by rw [hr]; exact le_add_of_nonneg_right (by positivity))
  rw [hr, Real.rpow_add (by positivity)]; rw [Real.rpow_one]
  rw [hr, Real.rpow_add (by positivity), Real.rpow_one] at hle
  change ((2 * #G.edgeFinset : ℕ) : ℝ) ≤ (n:ℝ)*s + (n:ℝ)^((s:ℝ)/(s+1)) * n * c at hc
  rw [Nat.cast_mul, Nat.cast_ofNat] at hc
  nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) s), show 0 ≤ (c:ℝ) by dsimp [c]; positivity]

end Erdos571.KST
