import Submission.FlagComplexBase

/-! # High-codegree pruning with reciprocal weights

For an ordered high pair with `k` surviving supporters use the potential `k-b`
(truncated in ℕ). Removing an oriented flag costs at most twice the number of its
surviving partners with `k>b`. Each such partner later contributes exactly one
unit of flux, split into `k-1` equal pieces.
-/

namespace FlagComplex
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The distinct, high point pairs in the *original* host. -/
def High (G : SimpleGraph V) (L : ℕ) (x z : V) : Prop := x ≠ z ∧ L ≤ cd G x z

theorem high_comm (G : SimpleGraph V) (L : ℕ) (x z : V) : High G L x z ↔ High G L z x := by
  simp [High, cd_comm G x z, ne_comm]

noncomputable def highPairs (G : SimpleGraph V) (L : ℕ) : ℕ :=
  ∑ x, ∑ z, if High G L x z then 1 else 0

/-- `b` counts the required *other* supporters (so the pair threshold is `B=b+1`). -/
noncomputable def highPartners (G : SimpleGraph V) (L b : ℕ) (S : Finset (V × V))
    (f : V × V) : Finset V := univ.filter (fun z =>
  High G L f.1 z ∧ f.2 ∈ supporters S f.1 z ∧ b < (supporters S f.1 z).card)

theorem mem_highPartners {G : SimpleGraph V} {L b : ℕ} {S : Finset (V × V)} {f : V × V} {z : V} :
    z ∈ highPartners G L b S f ↔ High G L f.1 z ∧ f.2 ∈ supporters S f.1 z ∧
      b < (supporters S f.1 z).card := by simp only [highPartners, mem_filter, mem_univ, true_and]

private noncomputable def flux (G : SimpleGraph V) (L b : ℕ) (S : Finset (V × V))
    (f g : V × V) : ℝ := if g.1 ∈ highPartners G L b S f then
    if g.2 ∈ (supporters S f.1 g.1).erase f.2 then 1 / ((supporters S f.1 g.1).card - 1 : ℕ)
    else 0 else 0

private theorem flux_nonneg (G : SimpleGraph V) (L b : ℕ) (S : Finset (V × V))
    (f g : V × V) : 0 ≤ flux G L b S f g := by unfold flux; split_ifs <;> positivity

private theorem flux_symm (G : SimpleGraph V) (L b : ℕ) (S : Finset (V × V)) (f g : V × V) :
    flux G L b S f g = flux G L b S g f := by
  simp only [flux, mem_highPartners, supporters_comm S g.1 f.1, high_comm G L g.1 f.1,
    mem_erase, ne_comm (a := g.2) (b := f.2)]
  split_ifs <;> tauto

private theorem flux_first (G : SimpleGraph V) (L b : ℕ) (S : Finset (V × V))
    (hb : 0 < b) (f : V × V) (z : V) :
    ∑ u, flux G L b S f (z,u) = if z ∈ highPartners G L b S f then 1 else 0 := by
  by_cases h : z ∈ highPartners G L b S f
  · obtain ⟨_,hy,hk⟩ := mem_highPartners.mp h
    have hp : 0 < (supporters S f.1 z).card - 1 := by omega
    simp only [flux, h, if_true, sum_ite_mem, univ_inter, sum_const,
      card_erase_of_mem hy, nsmul_eq_mul]
    field_simp
  · simp [flux,h]

private theorem flux_second (G : SimpleGraph V) (L b : ℕ) (S : Finset (V × V))
    (hb : 0 < b) (f : V × V) (v : V) :
    ∑ z, flux G L b S f (z,v) ≤ (highPartners G L b S f).card * (1 / (b : ℝ)) := by
  calc
    _ ≤ ∑ z, if z ∈ highPartners G L b S f then 1 / (b : ℝ) else 0 := by
      apply sum_le_sum; intro z _
      by_cases h : z ∈ highPartners G L b S f
      · simp only [flux, h, if_true]
        split
        · apply one_div_le_one_div_of_le (by exact_mod_cast hb)
          have hk := (mem_highPartners.mp h).2.2
          exact_mod_cast (show b ≤ (supporters S f.1 z).card - 1 by omega)
        · positivity
      · simp [flux,h]
    _ = _ := by simp [sum_ite_mem, nsmul_eq_mul]

/-- A nonempty flag slice with `A` partners per flag, each pair having at least `b+1`
supporters, gives a diffuse complex on *exactly* those flags. -/
theorem exists_high_of_partners (G : SimpleGraph V) (L A b : ℕ) (hA : 0 < A) (hb : 0 < b)
    (S : Finset (V × V)) (hS : S ⊆ flags G) (hne : S.Nonempty)
    (hdeg : ∀ f ∈ S, A ≤ (highPartners G L b S f).card) :
    ∃ C : FlagWalk.Complex G, C.flags = S ∧ C.diffuse (1 / (A : ℝ) + 1 / (b : ℝ)) := by
  apply exists_diffuse_of_flux G S hS hne (flux G L b S)
    (fun f => ((highPartners G L b S f).card : ℝ)) _
    (flux_nonneg G L b S) (flux_symm G L b S)
  · intro f hf; exact_mod_cast hA.trans_le (hdeg f hf)
  · intro f _; rw [Fintype.sum_prod_type]; simp [flux_first G L b S hb]
  · intro f _ g hp
    unfold flux at hp
    split at hp <;> try linarith
    rename_i hz
    split at hp <;> try linarith
    rename_i hu
    have hs := mem_supporters.mp (mem_erase.mp hu).2
    have hs' := mem_supporters.mp (mem_highPartners.mp hz).2.1
    exact ⟨hs.2, hs.1, hs'.2⟩
  · intro f hf v
    have hle : (A : ℝ) ≤ (highPartners G L b S f).card := by exact_mod_cast hdeg f hf
    have hA' : (0 : ℝ) < A := by exact_mod_cast hA
    have hfirst : (∑ u, flux G L b S f (v,u)) ≤ 1 := by
      rw [flux_first G L b S hb]; split <;> norm_num
    have h1 : (1 : ℝ) ≤ (highPartners G L b S f).card / A := (le_div_iff₀ hA').mpr (by simpa only [one_mul] using hle)
    calc
      _ ≤ _ := add_le_add (hfirst.trans h1) (flux_second G L b S hb f v)
      _ = _ := by ring

private noncomputable def cell (G : SimpleGraph V) (L b : ℕ) (S : Finset (V × V))
    (x z : V) : ℕ := if High G L x z then (supporters S x z).card - b else 0

/-- The sum of truncated supporter counts over the original high pairs. -/
noncomputable def highPotential (G : SimpleGraph V) (L b : ℕ) (S : Finset (V × V)) : ℕ :=
  ∑ x, ∑ z, cell G L b S x z

private theorem supporters_erase (S : Finset (V × V)) (f : V × V) (x z : V) :
    supporters (S.erase f) x z = if x = f.1 ∨ z = f.1 then (supporters S x z).erase f.2
    else supporters S x z := by
  ext v
  rcases f with ⟨a,y⟩
  simp only [mem_supporters, mem_erase, ne_eq, Prod.mk.injEq]
  by_cases h : x = a ∨ z = a
  · simp only [if_pos h, mem_erase, mem_supporters]; tauto
  · simp only [if_neg h, mem_supporters]; tauto

private noncomputable def charge (G : SimpleGraph V) (L b : ℕ) (S : Finset (V × V))
    (f : V × V) (x z : V) : ℕ :=
  if x = f.1 then (if z ∈ highPartners G L b S f then 1 else 0) else 0

private theorem charge_sum (G : SimpleGraph V) (L b : ℕ) (S : Finset (V × V)) (f : V × V) :
    ∑ x, ∑ z, charge G L b S f x z = (highPartners G L b S f).card := by
  simp [charge, Finset.sum_ite_irrel]

private theorem cell_erase (G : SimpleGraph V) (L b : ℕ) (S : Finset (V × V)) (f : V × V)
    (x z : V) : cell G L b S x z ≤ cell G L b (S.erase f) x z +
      (charge G L b S f x z + charge G L b S f z x) := by
  by_cases hh : High G L x z
  · simp only [cell, hh, if_true, supporters_erase]
    by_cases hd : b < (supporters S x z).card
    · by_cases ha : x = f.1 ∨ z = f.1
      · rw [if_pos ha]
        by_cases hy : f.2 ∈ supporters S x z
        · rw [card_erase_of_mem hy]
          rcases ha with h | h
          · subst x
            have hk : z ∈ highPartners G L b S f := mem_highPartners.mpr ⟨hh,hy,hd⟩
            simp [charge,hk]; omega
          · subst z
            rw [supporters_comm S x f.1] at hy hd
            have hk : x ∈ highPartners G L b S f := mem_highPartners.mpr
              ⟨(high_comm G L ..).mp hh,hy,hd⟩
            simp [charge,hk]; omega
        · simp [erase_eq_of_notMem hy]
      · simp [ha]
    · omega
  · simp [cell,hh]

private theorem potential_erase (G : SimpleGraph V) (L b : ℕ) (S : Finset (V × V)) (f : V × V) :
    highPotential G L b S ≤ highPotential G L b (S.erase f) +
      2 * (highPartners G L b S f).card := by
  calc
    _ ≤ ∑ x, ∑ z, (cell G L b (S.erase f) x z +
        (charge G L b S f x z + charge G L b S f z x)) :=
      sum_le_sum fun x _ => sum_le_sum fun z _ => cell_erase G L b S f x z
    _ = _ := by
      simp only [highPotential, sum_add_distrib]
      rw [sum_comm (f := fun x z => charge G L b S f z x), charge_sum]; omega

@[simp] theorem highPotential_empty (G : SimpleGraph V) (L b : ℕ) : highPotential G L b ∅ = 0 := by
  simp [highPotential, cell, supporters]

/-- Finite thinning statement. Truncating the pair counts first makes repeated
flag and pair deletions compatible; no regularity assumption on the host is needed. -/
theorem exists_high_slice (G : SimpleGraph V) (L A b : ℕ)
    (hs : mass G * (2*A) < highPotential G L b (flags G)) :
    ∃ S ⊆ flags G, S.Nonempty ∧ ∀ f ∈ S, A ≤ (highPartners G L b S f).card := by
  apply exists_pruned (flags G) (highPotential G L b) _ (2*A) (highPotential_empty ..)
  · intro S _ f _ hf
    exact (potential_erase G L b S f).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (Nat.le_of_lt (not_le.mp hf))) _)
  · simpa only [card_flags] using hs

/-- At most `b` per original ordered high pair is lost in the initial truncation. -/
theorem heavySum_le_potential (G : SimpleGraph V) (L b : ℕ) : heavySum G L ≤
    highPotential G L b (flags G) + highPairs G L * b := by
  simp only [heavySum, highPotential, highPairs, sum_mul, ← sum_add_distrib]
  apply sum_le_sum; intro x _; apply sum_le_sum; intro z _
  unfold cell High
  split_ifs <;> simp [cd]; omega

/-- With `2*b ≤ L`, the initial potential retains at least half the ordered heavy mass. -/
theorem heavySum_le_twice_potential (G : SimpleGraph V) (L b : ℕ) (hL : 2*b ≤ L) :
    heavySum G L ≤ 2 * highPotential G L b (flags G) := by
  simp only [heavySum, highPotential, mul_sum]
  apply sum_le_sum; intro x _; apply sum_le_sum; intro z _
  unfold cell High
  split_ifs with h
  · have hc := h.2; unfold cd at hc; simp [cd]; omega
  · simp

/-- Ordered heavy-codegree criterion at arbitrary per-flag and per-pair thresholds. -/
theorem exists_high_complex (G : SimpleGraph V) (L A B : ℕ) (hA : 0 < A) (hB : 1 < B)
    (hexcess : mass G * (2*A) + highPairs G L * (B-1) < heavySum G L) :
    ∃ C : FlagWalk.Complex G, C.diffuse (1 / (A : ℝ) + 1 / ((B : ℝ)-1)) := by
  have hi := heavySum_le_potential G L (B-1)
  obtain ⟨S,hS,hne,hd⟩ := exists_high_slice G L A (B-1) (by omega)
  obtain ⟨C,_,hC⟩ := exists_high_of_partners G L A (B-1) hA (by omega) S hS hne hd
  exact ⟨C, by simpa only [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one] using hC⟩

/-- Every ordered pair counted by `highPairs` contributes at least `L`. -/
theorem highPairs_mul_le (G : SimpleGraph V) (L : ℕ) : highPairs G L * L ≤ heavySum G L := by
  simp only [highPairs,heavySum,sum_mul]
  apply sum_le_sum; intro x _; apply sum_le_sum; intro z _
  unfold High; split_ifs with h
  · simpa only [one_mul] using h.2
  · simp

/-- Pair-count-free bound with no rounding/division: when no diffuse complex exists,
`Λ*(L-b) ≤ (2*mass*A)*L` for any `0 < b ≤ L` other supporters per pair. -/
theorem heavySum_mul_le_of_no_complex (G : SimpleGraph V) (L A b : ℕ) (hA : 0 < A) (hb : 0 < b)
    (hL : b ≤ L) (hno : ¬ ∃ C : FlagWalk.Complex G, C.diffuse (1 / (A : ℝ) + 1 / (b : ℝ))) :
    heavySum G L * (L-b) ≤ (2 * mass G * A) * L := by
  have hp : highPotential G L b (flags G) ≤ mass G * (2*A) := by
    by_contra! h
    obtain ⟨S,hS,hne,hd⟩ := exists_high_slice G L A b h
    obtain ⟨C,_,hC⟩ := exists_high_of_partners G L A b hA hb S hS hne hd
    exact hno ⟨C,hC⟩
  have h1 := Nat.mul_le_mul_right L ((heavySum_le_potential G L b).trans
    (Nat.add_le_add_right hp _))
  have h2 := Nat.mul_le_mul_right b (highPairs_mul_le G L)
  have he := congrArg (heavySum G L * ·) (Nat.sub_add_cancel hL)
  rw [Nat.mul_add] at he
  nlinarith only [h1,h2,he]

/-- Useful homogeneous version: if no such diffuse complex exists, the ordered
heavy mass is at most `4 * (#oriented flags) * A`. -/
theorem heavySum_le_of_no_complex (G : SimpleGraph V) (L A b : ℕ)
    (hA : 0 < A) (hb : 0 < b) (hL : 2*b ≤ L)
    (hno : ¬ ∃ C : FlagWalk.Complex G, C.diffuse (1 / (A : ℝ) + 1 / (b : ℝ))) :
    heavySum G L ≤ 4 * mass G * A := by
  by_contra! hh
  have hi := heavySum_le_twice_potential G L b hL
  have hex : mass G * (2*A) < highPotential G L b (flags G) := by nlinarith
  obtain ⟨S,hS,hne,hd⟩ := exists_high_slice G L A b hex
  obtain ⟨C,_,hC⟩ := exists_high_of_partners G L A b hA hb S hS hne hd
  exact hno ⟨C,hC⟩

end FlagComplex
