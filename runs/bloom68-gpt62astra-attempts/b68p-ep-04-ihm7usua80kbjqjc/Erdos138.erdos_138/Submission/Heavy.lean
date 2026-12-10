import Submission.QuadData

/-! # Counting masked bits on heavy rows

In a row of size `s ≥ L`, the `s / L` disjoint full blocks cover more than
half the row. Count matching *positions* in these blocks: distinct matching
keys give a lower bound, even if a key occurs at several positions.
-/

namespace E138
open Finset

/-- Count selected pairs by their first coordinate. -/
private theorem sum_card_sections {I A : Type*} [Fintype I] [Fintype A]
    (P : I × A → Prop) [DecidablePred P] :
    (∑ i : I, (univ.filter fun a : A => P (i, a)).card) = (univ.filter P).card := by
  calc
    _ = ∑ i : I, ∑ a : A, if P (i, a) then 1 else 0 := by simp
    _ = ∑ p : I × A, if P p then 1 else 0 :=
      (Fintype.sum_prod_type (fun p : I × A => if P p then (1 : ℕ) else 0)).symm
    _ = _ := by simp

/-- Pay for the whole row from its disjoint full blocks. `S` contains all
positions on the row whose key satisfies `P`. -/
private theorem count_row_blocks {Z : Type*} {k R E L m : ℕ}
    (w : Fin k → Z) (q : Fin k → Fin (R + 1)) (z : Z) (d : ℕ)
    (P : Fin (E + 1) → Prop) [DecidablePred P] (S : Finset (Fin k))
    (hS : ∀ t, w t = z → P (residue E d (q t).val) → t ∈ S)
    (hL : 0 < L) (hz : L ≤ freq w z)
    (hblock : ∀ j0 (hj : j0 + L ≤ freq w z),
      L ≤ 32 * m * ((blockKeys w q z E d j0 L hj).filter P).card) :
    freq w z ≤ 64 * m * S.card := by
  let n := freq w z / L
  let start (i : Fin n) := i.val * L
  have hspan : n * L ≤ freq w z := Nat.div_mul_le_self _ _
  have hbound (i : Fin n) : start i + L ≤ freq w z := calc
    _ = (i.val + 1) * L := (Nat.succ_mul ..).symm
    _ ≤ n * L := Nat.mul_le_mul_right L i.isLt
    _ ≤ _ := hspan
  let loc (p : Fin n × Fin L) : Fin (freq w z) :=
    ⟨start p.1 + p.2.val, (Nat.add_lt_add_left p.2.isLt _).trans_le (hbound p.1)⟩
  let time (p : Fin n × Fin L) := idx w z (loc p)
  let key (p : Fin n × Fin L) := residue E d (q (time p)).val
  let pos (i : Fin n) := univ.filter fun a : Fin L => P (key (i, a))
  have hpos (i : Fin n) : L ≤ 32 * m * (pos i).card := by
    refine (hblock (start i) (hbound i)).trans (Nat.mul_le_mul_left _ ?_)
    change ((univ.image fun a : Fin L => key (i, a)).filter P).card ≤ (pos i).card
    rw [filter_image]
    exact card_image_le
  -- The *times*, not necessarily the keys, are distinct across the block grid.
  have ht : Function.Injective time := by
    intro p p' he
    have hl : loc p = loc p' := (idx w z).injective he
    apply finProdFinEquiv.injective
    apply Fin.ext
    change p.2.val + L * p.1.val = p'.2.val + L * p'.1.val
    simpa only [loc, start, Nat.add_comm, Nat.mul_comm] using congrArg Fin.val hl
  have hsum : (∑ i : Fin n, (pos i).card) ≤ S.card := calc
    _ = (univ.filter fun p => P (key p)).card := sum_card_sections (fun p => P (key p))
    _ ≤ S.card := card_le_card_of_injOn time
      (fun p hp => hS (time p) (idx_mem w z (loc p)) (mem_filter.mp hp).2) ht.injOn
  have hcovered : n * L ≤ 32 * m * S.card := calc
    n * L = ∑ _i : Fin n, L := by simp
    _ ≤ ∑ i : Fin n, 32 * m * (pos i).card := sum_le_sum fun i _ => hpos i
    _ = 32 * m * (∑ i : Fin n, (pos i).card) := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hsum
  have hfirst : L ≤ n * L := by
    simpa using Nat.mul_le_mul_right L (Nat.div_pos hz hL : 1 ≤ n)
  have hhalf : freq w z < 2 * (n * L) := by
    have hsplit : n * L + freq w z % L = freq w z := Nat.div_add_mod' _ _
    have hrest := Nat.mod_lt (freq w z) hL
    omega
  calc
    _ ≤ 2 * (n * L) := hhalf.le
    _ ≤ 2 * (32 * m * S.card) := Nat.mul_le_mul_left _ hcovered
    _ = _ := by ring

private theorem ct_eq_card_filter {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    ct P = (univ.filter P).card := by
  unfold ct
  apply congrArg Finset.card
  ext t
  simp

/-- In a non-diffuse word with no long row and few positions on rows with
`ell z ∣ H`, blockwise balance forces both XOR bits to occur often, for any default. -/
theorem heavy_xor_count {Z : Type*} [Finite Z] {H k R L T m E : ℕ}
    (w : Fin k → Z) (q : Fin k → Fin (R + 1)) (ell : Z → ℕ)
    (c : Z → Bool) (g : Z → Fin (E + 1) → Bool)
    (hL : 0 < L) (_hm : 0 < m) (hshort : ∀ z, freq w z < T)
    (hnd : 2 * ct (fun t => freq w (w t) < L) < k)
    (hdiv : 64 * ct (fun t => freq w (w t) < T ∧ ell (w t) ∣ H) ≤ k)
    (hblocks : ∀ z, L ≤ freq w z → ¬ ell z ∣ H → ∀ j0 (hj : j0 + L ≤ freq w z) (b : Bool),
      L ≤ 32 * m * ((blockKeys w q z E (ell z) j0 L hj).filter (fun u => g z u = b)).card)
    (j : Bool) :
    k ≤ 512 * m * ct (fun t => Bool.xor (c (w t))
      (g (w t) (residue E (ell (w t)) (q t).val)) = j) := by
  classical
  let := Fintype.ofFinite Z
  let rows := univ.filter fun z => L ≤ freq w z ∧ ¬ ell z ∣ H
  let good := univ.filter fun t => w t ∈ rows
  let light := univ.filter fun t => freq w (w t) < L
  let bad := univ.filter fun t => freq w (w t) < T ∧ ell (w t) ∣ H
  let hits := univ.filter fun t => Bool.xor (c (w t))
    (g (w t) (residue E (ell (w t)) (q t).val)) = j
  simp only [ct_eq_card_filter] at hnd hdiv ⊢
  change 2 * light.card < k at hnd
  change 64 * bad.card ≤ k at hdiv
  change k ≤ 512 * m * hits.card
  have cover : univ ⊆ light ∪ bad ∪ good := by
    intro t _
    by_cases hs : freq w (w t) < L
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hs⟩))
    by_cases hd : ell (w t) ∣ H
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hshort _, hd⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
        mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_gt hs, hd⟩⟩)
  have htotal : k ≤ light.card + bad.card + good.card := calc
    k = (univ : Finset (Fin k)).card := by simp
    _ ≤ (light ∪ bad ∪ good).card := card_le_card cover
    _ ≤ (light ∪ bad).card + good.card := card_union_le ..
    _ ≤ _ := Nat.add_le_add_right (card_union_le ..) _
  have hmass : k ≤ 8 * good.card := by omega
  have hrow (z : Z) (hz : z ∈ rows) :
      freq w z ≤ 64 * m * (hits.filter fun t => w t = z).card := by
    obtain ⟨hs, hd⟩ := (mem_filter.mp hz).2
    let b := Bool.xor (c z) j
    refine count_row_blocks w q z (ell z) (fun u => g z u = b) _ ?_ hL hs ?_
    · intro t ht hp
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ht⟩
      simp only [ht, hp, b, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    · exact fun j0 hj => hblocks z hs hd j0 hj b
  have hgood : good.card ≤ 64 * m * hits.card := calc
    good.card = ∑ z ∈ rows, freq w z := (sum_card_fiberwise_eq_card_filter univ rows w).symm
    _ ≤ ∑ z ∈ rows, 64 * m * (hits.filter fun t => w t = z).card := sum_le_sum hrow
    _ = 64 * m * (∑ z ∈ rows, (hits.filter fun t => w t = z).card) := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ ((sum_card_fiberwise_eq_card_filter hits rows w).le.trans
      (card_filter_le ..))
  calc
    k ≤ 8 * good.card := hmass
    _ ≤ 8 * (64 * m * hits.card) := Nat.mul_le_mul_left _ hgood
    _ = _ := by ring

end E138
