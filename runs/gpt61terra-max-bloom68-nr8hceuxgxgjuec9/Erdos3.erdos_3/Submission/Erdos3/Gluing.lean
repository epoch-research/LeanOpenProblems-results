import Submission.Erdos3.Progressions

/-!
# Gluing progression-free blocks

The scaled separation lemma rules out progressions that cross between a lower
region and a sufficiently separated upper block.  It glues free blocks at
every other dyadic scale for all `k ≥ 3`; the two parity classes are handled
separately in the summability proof.
-/

namespace Erdos3Reduction.Gluing

/-- A progression of at least three terms cannot cross from `[1,p]` into
    `(l,u]` if the gap and upper bound satisfy these inequalities. -/
theorem separated (p l u a d k : ℕ)
    (ha : 0 < a) (hjump : 2 * p ≤ l) (hback : u + p ≤ 2 * l)
    (hk : 3 ≤ k)
    (hmem : ∀ i : ℕ, i < k →
      a + i*d ≤ p ∨ (l < a + i*d ∧ a + i*d ≤ u)) :
    a + (k - 1)*d ≤ p ∨ l < a := by
  by_contra hn
  have hnfirst : ¬ l < a := fun hx => hn (Or.inr hx)
  have hzero : a ≤ p := by
    rcases hmem 0 (by omega) with h | h
    · simpa using h
    · simp only [Nat.zero_mul, Nat.add_zero] at h
      exact (hnfirst h.1).elim
  have h1 := hmem 1 (by omega)
  simp only [Nat.one_mul] at h1
  rcases h1 with hlow | hhigh
  · -- If the first two terms are low, the step is too small to cross the gap.
    have hall : ∀ i : ℕ, i < k → a+i*d ≤ p := by
      intro i
      induction i with
      | zero => simpa using fun _ => hzero
      | succ i ih =>
        intro hi
        have hp := ih (by omega)
        have hnext := hmem (i+1) hi
        have heq : a+(i+1)*d = a+i*d+d := by
          simp only [Nat.add_mul, Nat.one_mul]
          omega
        rw [heq] at hnext
        rcases hnext with h | h
        · simpa only [Nat.succ_eq_add_one, heq] using h
        · omega
    exact hn (Or.inl (hall (k-1) (by omega)))
  · -- If the second term is high, the third overshoots the upper bound.
    have h2 : l < a+2*d ∧ a+2*d ≤ u := by
      rcases hmem 2 (by omega) with h | h
      · omega
      · exact h
    omega

/-- Infinite gluing with interval endpoints given using a common integer
    denominator `q`.  Any progression is contained in its highest block. -/
theorem scaled_iUnion_free (S : ℕ → Set ℕ) (p l u : ℕ → ℕ) (k q : ℕ)
    (hk : 3 ≤ k)
    (hjump : ∀ j, 2*p j ≤ l j)
    (hback : ∀ j, u j + p j ≤ 2*l j)
    (hupp : ∀ j x, x ∈ S j → l j < q*x ∧ q*x ≤ u j)
    (hbelow : ∀ i j, i < j → ∀ x, x ∈ S i → q*x ≤ p j)
    (hfree : ∀ j, ¬ standardAP (S j) k) :
    ¬ standardAP (⋃ j, S j) k := by
  classical
  rintro ⟨a, d, hd, hm⟩
  have hkpos : 0 < k := by omega
  have hx : ∀ i : Fin k, ∃ j : ℕ, a + (i : ℕ)*d ∈ S j := by
    intro i
    simpa only [Set.mem_iUnion] using hm (i : ℕ) i.isLt
  choose f hf using hx
  obtain ⟨imax, -, himax⟩ := Finset.exists_max_image Finset.univ f
    ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩
  let J := f imax
  have hJ (v : Fin k) : f v ≤ J := himax v (Finset.mem_univ v)
  let v0 : Fin k := ⟨0, hkpos⟩
  have haq : 0 < q*a := by
    have h0 : a ∈ S (f v0) := by simpa [v0] using hf v0
    have hh0 := (hupp (f v0) a h0).1
    omega
  have hmem : ∀ i : ℕ, i < k →
      q*a + i*(q*d) ≤ p J ∨
        (l J < q*a + i*(q*d) ∧ q*a + i*(q*d) ≤ u J) := by
    intro i hi
    let v : Fin k := ⟨i, hi⟩
    have hloc : a+i*d ∈ S (f v) := by simpa [v] using hf v
    have heq : q*(a+i*d) = q*a+i*(q*d) := by ring
    rcases lt_or_eq_of_le (hJ v) with hlt | heqj
    · left
      have hb := hbelow (f v) J hlt (a+i*d) hloc
      rwa [heq] at hb
    · right
      rw [heqj] at hloc
      have ht := hupp J (a+i*d) hloc
      simpa only [heq] using ht
  rcases separated (p J) (l J) (u J) (q*a) (q*d) k haq
      (hjump J) (hback J) hk hmem with hlast | hfirst
  · have hi : (imax : ℕ) ≤ k-1 := by have := imax.isLt; omega
    have hmul := Nat.mul_le_mul_right (q*d) hi
    have hlow : q*a + (imax : ℕ)*(q*d) ≤ p J := by omega
    have htop := (hupp J _ (hf imax)).1
    have heq : q*(a+(imax : ℕ)*d) = q*a+(imax : ℕ)*(q*d) := by ring
    rw [heq] at htop
    have hs := hjump J
    omega
  · apply hfree J
    refine ⟨a, d, hd, ?_⟩
    intro i hi
    let v : Fin k := ⟨i, hi⟩
    have hloc : a+i*d ∈ S (f v) := by simpa [v] using hf v
    have heq : q*(a+i*d) = q*a+i*(q*d) := by ring
    have hhigh : l J < q*(a+i*d) := by rw [heq]; omega
    have heqj : f v = J := by
      by_contra hne
      have hlt : f v < J := by have := hJ v; omega
      have hlow := hbelow (f v) J hlt (a+i*d) hloc
      have hs := hjump J
      omega
    rwa [heqj] at hloc

/-- Translation preserves positive-step progression freeness. -/
theorem translated_free (E : Set ℕ) (t k : ℕ) (hk : 0 < k)
    (hfree : ¬ standardAP E k) : ¬ standardAP {n | ∃ x ∈ E, n = t+x} k := by
  rintro ⟨a, d, hd, hm⟩
  have h0 := hm 0 hk
  simp only [Nat.zero_mul, Nat.add_zero, Set.mem_ofPred_eq] at h0
  obtain ⟨x, hx, ha⟩ := h0
  have ht : t ≤ a := by omega
  apply hfree
  refine ⟨a-t, d, hd, ?_⟩
  intro i hi
  obtain ⟨y, hy, he⟩ := hm i hi
  have hy_eq : a-t+i*d = y := by omega
  rwa [hy_eq]

/-- A block on one parity of the dyadic scales, translated by `floor(5L/3)`. -/
def parityBlock (E : ℕ → Set ℕ) (r j : ℕ) : Set ℕ :=
  {n | ∃ x ∈ E j, n = (5*2^(r+2*j))/3 + x}

/-- Exact scaled endpoints for a translated parity block. -/
theorem parity_block_bounds (E : ℕ → Set ℕ) (r j n : ℕ)
    (hE : ∀ x ∈ E j, 0 < x ∧ x ≤ 2^(r+2*j))
    (hn : n ∈ parityBlock E r j) :
    5*2^(r+2*j) < 3*n ∧ 3*n ≤ 8*2^(r+2*j) := by
  obtain ⟨x, hx, rfl⟩ := hn
  let L := 2^(r+2*j)
  have hlow := Nat.lt_mul_div_succ (5*L) (by decide : 0 < 3)
  have hupp := Nat.mul_div_le (5*L) 3
  have hxlo : 1 ≤ x := by have := (hE x hx).1; omega
  have hxhi := (hE x hx).2
  change 5*L < 3*((5*L)/3+x) ∧ 3*((5*L)/3+x) ≤ 8*L
  constructor
  · omega
  · dsimp [L] at hupp ⊢
    omega

/-- Independently chosen `k`-free blocks can be glued on every other dyadic
    scale using the shift `floor(5L/3)`.  The separation rules out a crossing
    for every `k ≥ 3`, even in an infinite union. -/
theorem parity_gluing (E : ℕ → Set ℕ) (r k : ℕ) (hk : 3 ≤ k)
    (hE : ∀ j x, x ∈ E j → 0 < x ∧ x ≤ 2^(r+2*j))
    (hfree : ∀ j, ¬ standardAP (E j) k) :
    ¬ standardAP (⋃ j, parityBlock E r j) k := by
  refine scaled_iUnion_free (fun j => parityBlock E r j)
    (fun j => 2*2^(r+2*j)) (fun j => 5*2^(r+2*j))
    (fun j => 8*2^(r+2*j)) k 3 hk ?_ ?_ ?_ ?_ ?_
  · intro j
    omega
  · intro j
    omega
  · intro j n hn
    exact parity_block_bounds E r j n (hE j) hn
  · intro i j hij n hn
    have hbound := (parity_block_bounds E r i n (hE i) hn).2
    have hpow : 4*2^(r+2*i) ≤ 2^(r+2*j) := by
      have ht : (2:ℕ)^(r+2*i+2) ≤ 2^(r+2*j) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      simpa [pow_add, Nat.mul_comm] using ht
    have hprod := Nat.mul_le_mul_left 2 hpow
    have he : 8*2^(r+2*i) = 2*(4*2^(r+2*i)) := by ring
    rw [he] at hbound
    exact hbound.trans hprod
  · intro j
    exact translated_free (E j) ((5*2^(r+2*j))/3) k (by omega) (hfree j)

end Erdos3Reduction.Gluing
