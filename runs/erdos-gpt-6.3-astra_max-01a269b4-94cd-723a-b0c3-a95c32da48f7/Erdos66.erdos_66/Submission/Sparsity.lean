import Submission.DistantBase

/-! Counting and progression bounds for reflected distant blocks. -/
namespace Erdos66
open Finset Real
noncomputable section

theorem mem_farSet_lt {q : Params} {b₀ b a : ℕ} (h : a ∈ farSet q b₀ b) : a < b := by
  classical
  obtain ⟨ha, hc⟩ := mem_filter.mp h
  refine lt_of_le_of_ne (mem_Icc.mp ha).2 ?_
  rintro rfl
  exact hc (q.refl _)

private lemma block_index_le {a c : ℕ} {x : ℤ} (ha : x ∈ block a) (hc : x ∈ block c) : a ≤ c := by
  have h := exp_lt_exp.mp ((mem_block.mp ha).1.trans_lt (mem_block.mp hc).2)
  exact Nat.le_of_lt_succ (by exact_mod_cast h)

/-- Reflecting each cell exchanges the two blocks. The resulting sets are disjoint
because the reflected partner of a point determines its earlier block. -/
theorem pool_count {q : Params} {A : ℕ → Finset ℤ} {b₀ b : ℕ} (hfit : Fits A) (n : ℤ) :
    (∑ a ∈ farSet q b₀ b, actual A a b n) = 2 * ((pool A q b₀ b n ∩ A b).card : ℝ) := by
  let F (a : ℕ) := cells n (A b) (A a)
  have hun : pool A q b₀ b n ∩ A b = (farSet q b₀ b).biUnion F := by
    ext y
    simp only [pool, mem_inter, mem_filter, mem_biUnion, F, mem_cells]
    constructor
    · rintro ⟨⟨_, a, ha, hx⟩, hy⟩
      exact ⟨a, ha, hy, hx⟩
    · rintro ⟨a, ha, hy, hx⟩
      exact ⟨⟨hfit b hy, a, ha, hx⟩, hy⟩
  have hd : (↑(farSet q b₀ b) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun y hi hj ↦ hij ?_
    have hx := hfit i (mem_cells.mp hi).2
    have hx' := hfit j (mem_cells.mp hj).2
    exact le_antisymm (block_index_le hx hx') (block_index_le hx' hx)
  rw [hun, card_biUnion hd, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  have hc : #(cells n (A a) (A b)) = #(F a) := by
    refine card_bij' (fun x _ ↦ n - x) (fun y _ ↦ n - y) ?_ ?_ ?_ ?_ <;> simp [F, and_comm]
  simp [actual, ords, (mem_farSet_lt ha).ne, hc]

private lemma far_range {q : Params} {A : ℕ → Finset ℤ} {b₀ b a : ℕ} {x : ℤ}
    (hfit : Fits A) (ha : a ∈ farSet q b₀ b) (hx : x ∈ A a) :
    0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ reach q b := by
  classical
  obtain ⟨hl, hu⟩ := mem_block.mp (hfit a hx)
  have hgap : 3/2 * q.α * b < (b : ℝ) - a :=
    not_le.mp fun h ↦ (mem_filter.mp ha).2 ⟨(mem_farSet_lt ha).le, h⟩
  exact ⟨(exp_pos _).le.trans hl, hu.le.trans (exp_le_exp.mpr (by linarith only [hgap]))⟩

/-- On a single residue class the Euclidean quotient is injective. -/
private lemma residue_size {s : Finset ℤ} {N : ℝ} {J : ℕ} {r : ℤ}
    (hN : 0 ≤ N) (hJ : 0 < J)
    (hs : ∀ x ∈ s, 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ N ∧ x % J = r) :
    (#s : ℝ) ≤ 1 + N / J := by
  have hp : 0 < (J : ℤ) := by exact_mod_cast hJ
  have hm : Set.MapsTo (fun x : ℤ ↦ x / J) ↑s ↑(Icc (0 : ℤ) ⌊N / J⌋) := by
    intro x hx
    obtain ⟨hl, hu, _⟩ := hs x hx
    refine mem_Icc.mpr ⟨Int.ediv_nonneg (by exact_mod_cast hl) hp.le, Int.le_floor.mpr ?_⟩
    rw [le_div_iff₀ (by positivity : 0 < (J : ℝ))]
    exact le_trans (by exact_mod_cast Int.ediv_mul_le x hp.ne') hu
  have hi : Set.InjOn (fun x : ℤ ↦ x / J) ↑s := by
    intro x hx y hy h
    change x / (J : ℤ) = y / (J : ℤ) at h
    calc
      x = x % J + (J : ℤ) * (x / J) := (Int.emod_add_mul_ediv _ _).symm
      _ = y % J + (J : ℤ) * (y / J) := by rw [h, (hs x hx).2.2, (hs y hy).2.2]
      _ = y := Int.emod_add_mul_ediv _ _
  refine (Nat.cast_le.mpr (card_le_card_of_injOn _ hm hi)).trans ?_
  have h0 : 0 ≤ ⌊N / J⌋ := Int.floor_nonneg.mpr (by positivity)
  rw [Int.card_Icc, sub_zero, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega),
    Int.cast_add, Int.cast_one, add_comm]
  exact add_le_add_right (Int.floor_le _) _

open scoped Pointwise

/-- Partition ordered pairs of a subset by their sum. Each fiber injects into
one of the representation cells of the ambient set. -/
private lemma square_le_reps {s t : Finset ℤ} {M : ℝ} (ht : t ⊆ s)
    (hc : ∀ n : ℤ, (#(cells n s s) : ℝ) ≤ M) : (#t : ℝ)^2 ≤ (#(t + t) : ℝ) * M := by
  have hm : Set.MapsTo (fun p : ℤ × ℤ ↦ p.1 + p.2) ↑(t ×ˢ t) ↑(t + t) := fun _ hp ↦
    add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2
  rw [sq, ← Nat.cast_mul, ← card_product, card_eq_sum_card_fiberwise hm, Nat.cast_sum,
    ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun n _ ↦ (Nat.cast_le.mpr ?_).trans (hc n)
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    exact mem_cells.mpr ⟨ht hx, by rw [← he, add_sub_cancel_left]; exact ht hy⟩
  · intro p hp p' hp' he
    have h : p.1 + p.2 = p'.1 + p'.2 := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
    rw [he] at h
    exact Prod.ext he (add_left_cancel h)

/-- A single residue in one block has all its pair sums in a single residue
in an interval of twice the length. -/
private lemma block_prog {s : Finset ℤ} {N : ℝ} {J b : ℕ} (hN : 0 ≤ N) (hJ : 0 < J)
    (hs : ∀ x ∈ s, 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ N)
    (hc : ∀ n : ℤ, (#(cells n s s) : ℝ) ≤ 1000 * (b + 1 : ℝ)) (r : ℤ) :
    (#(s.filter fun x ↦ x % J = r) : ℝ) ≤ 50 * (b + 1 : ℝ) * √(1 + N / J) := by
  let t := s.filter fun x ↦ x % J = r
  have hu : (#(t + t) : ℝ) ≤ 1 + 2 * N / J := by
    refine residue_size (r := (r + r) % J) (by positivity) hJ ?_
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    obtain ⟨hx, hxr⟩ := mem_filter.mp hx
    obtain ⟨hy, hyr⟩ := mem_filter.mp hy
    rw [Int.cast_add, two_mul, Int.add_emod, hxr, hyr]
    exact ⟨add_nonneg (hs x hx).1 (hs y hy).1, add_le_add (hs x hx).2 (hs y hy).2, rfl⟩
  rw [mul_div_assoc] at hu
  have h₁ : (#(t + t) : ℝ) ≤ 2 * (1 + N / J) := by linarith only [hu]
  have h₂ : 1000 * (b + 1 : ℝ) ≤ 1250 * (b + 1 : ℝ)^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  refine (square_le_reps (t := t) (filter_subset _ _) hc).trans ?_
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

/-- Reflection preserves the span and sends a progression to a progression.
Bound its intersection with each earlier block before summing over blocks. -/
theorem sparse_pool {q : Params} {A : ℕ → Finset ℤ} {b₀ b : ℕ}
    (hfit : Fits A) (hp : Past A b₀ b) (n : ℤ) : Sparse q b (pool A q b₀ b n) := by
  classical
  constructor
  · have h (y : ℤ) (hy : y ∈ pool A q b₀ b n) :
        0 ≤ (n : ℝ) - y ∧ (n : ℝ) - y ≤ reach q b := by
      obtain ⟨a, ha, hx⟩ := (mem_filter.mp hy).2
      simpa only [Int.cast_sub] using far_range hfit ha hx
    intro x hx y hy
    rw [abs_le]
    constructor <;> linarith only [h x hx, h y hy]
  · intro J hJ r
    let T (a : ℕ) := (A a).filter fun x ↦ x % J = (n % J - r) % J
    have hsub : #((pool A q b₀ b n).filter fun y ↦ y % J = r) ≤
        #((farSet q b₀ b).biUnion T) := by
      refine card_le_card_of_injOn (fun y : ℤ ↦ n - y) ?_ (fun _ _ _ _ h ↦ sub_right_inj.mp h)
      intro y hy
      obtain ⟨hy, hr⟩ := mem_filter.mp hy
      obtain ⟨a, ha, hx⟩ := (mem_filter.mp hy).2
      exact mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hx, by rw [Int.sub_emod, hr]⟩⟩
    have hcard : (#(farSet q b₀ b) : ℝ) ≤ (b : ℝ) + 1 := by
      have h : farSet q b₀ b ⊆ range (b + 1) := fun _ ha ↦
        mem_range.mpr (Nat.lt_succ_of_lt (mem_farSet_lt ha))
      simpa using (Nat.cast_le (α := ℝ)).mpr (card_le_card h)
    refine (Nat.cast_le.mpr (hsub.trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (50 * (b + 1 : ℝ) * √(1 + reach q b / J)) ?_).trans ?_
    · intro a ha
      have hmem : a ∈ Ico b₀ b :=
        mem_Ico.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1, mem_farSet_lt ha⟩
      exact block_prog (exp_pos _).le hJ (fun _ hx ↦ far_range hfit ha hx) (hp a hmem) _
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
      calc
        _ = 50 * (b + 1 : ℝ)^2 * √(1 + reach q b / J) := by ring
        _ ≤ _ := by gcongr; norm_num

end
end Erdos66
