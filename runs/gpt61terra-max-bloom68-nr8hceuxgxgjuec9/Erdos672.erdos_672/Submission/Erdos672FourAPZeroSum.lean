import Submission.Erdos672RankSeven
import Submission.Erdos672ZeroSum

/-!
# Four-index zero sums and the 33-index rank obstruction

The Lean theorems here prove the AP/valuation reduction.  The 33-index
finite-coloring statement is kept as an explicit hypothesis, because its
independently checked DRAT certificate is not replayed by the Lean kernel.
The certificate, separate encoding audit, and sharp length-32 model are under
`/workspace/erdos672_rank33/`.
-/

set_option maxHeartbeats 0
open scoped BigOperators
namespace Erdos672FourAPZeroSum

/-- Every four-term index progression has a nonzero small-prime valuation
sum in a hypothetical primitive square-product progression. -/
theorem four_index_AP_small_rows_nonzero {k n d q a h : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hh : 0 < h) (ha : a+3*h < k)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d))=q^2) :
    ¬ (∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+a*d) : ZMod 2) +
      (padicValNat r (n+(a+h)*d) : ZMod 2) +
      (padicValNat r (n+(a+2*h)*d) : ZMod 2) +
      (padicValNat r (n+(a+3*h)*d) : ZMod 2) = 0) := by
  intro hsum
  let I : Finset ℕ := (Finset.range 4).image (fun j => a+j*h)
  have hinj : Function.Injective (fun j : ℕ => a+j*h) := by
    intro x y heq
    exact Nat.mul_right_cancel hh (Nat.add_left_cancel heq)
  have hsub : I ⊆ Finset.range k := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j,hj,rfl⟩
    have hj4 : j < 4 := Finset.mem_range.mp hj
    apply Finset.mem_range.mpr
    nlinarith
  have hrows : ∀ r ∈ Nat.primesBelow k,
      ∑ i ∈ I, (padicValNat r (n+i*d) : ZMod 2) = 0 := by
    intro r hr
    dsimp [I]
    rw [Finset.sum_image hinj.injOn]
    simpa [Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc,
      add_comm, add_left_comm, add_assoc] using hsum r hr
  obtain ⟨z,hz⟩ := Erdos672ZeroSum.subproduct_power_of_small_row_sums
    hn (by omega : 0 < k) hcop hprod I hsub hrows
  have hfactor : (∏ i ∈ I, (n+i*d)) =
      (n+a*d)*((n+a*d)+h*d)*((n+a*d)+2*(h*d))*((n+a*d)+3*(h*d)) := by
    dsimp [I]
    rw [Finset.prod_image hinj.injOn]
    simp [Finset.prod_range_succ] <;> ring
  have hf := ConcordantDescent.euler_four_square_product (n+a*d) (h*d) z
    (by positivity) (by positivity)
  exact hf (hfactor.symm.trans hz)

/-- The finite additive-combinatorial statement verified by the external
DRAT certificate.  It is an explicit hypothesis, not an axiom in Lean. -/
def ZeroSumFourAP33 : Prop :=
  ∀ v : Fin 33 → ZMod 2 × ZMod 2,
    ∃ (a h : ℕ) (ha : a+3*h < 33), 0 < h ∧
      v ⟨a,by omega⟩ + v ⟨a+h,by omega⟩ +
      v ⟨a+2*h,by omega⟩ + v ⟨a+3*h,ha⟩ = 0

/-- Given the 33-index finite lemma, every hypothetical square witness of
length at least 33 has valuation rank at least three. -/
theorem hypothetical_square_rank_at_least_three_of_finite_lemma
    (H : ZeroSumFourAP33) {k n d q : ℕ}
    (hk : 33 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d))=q^2) :
    3 ≤ Erdos672RankZeroSum.apValueRank k n d 2 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra! hrank
  let v : ℕ → Nat.primesBelow k → ZMod 2 :=
    fun i r => (padicValNat r.val (n+i*d) : ZMod 2)
  let V := Submodule.span (ZMod 2) (v '' (Finset.range k : Set ℕ))
  have hrank' : Module.finrank (ZMod 2) V ≤ 2 := by
    simpa [Erdos672RankZeroSum.apValueRank, Erdos672RankZeroSum.valueRank, V, v] using
      (show Erdos672RankZeroSum.apValueRank k n d 2 ≤ 2 by omega)
  have hdim : Module.finrank (ZMod 2) V ≤
      Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) := by
    simpa [Module.finrank_prod] using hrank'
  obtain ⟨f,hf⟩ := (finrank_le_iff_exists_linearMap (R := ZMod 2)
    (M := V) (M' := ZMod 2 × ZMod 2)).mp hdim
  let lift (i : Fin 33) : V := ⟨v i.val, Submodule.subset_span
    ⟨i.val,Finset.mem_range.mpr (by have := i.isLt; omega),rfl⟩⟩
  obtain ⟨a,h,ha,hh,hsum⟩ := H (fun i => f (lift i))
  let i0 : Fin 33 := ⟨a,by omega⟩
  let i1 : Fin 33 := ⟨a+h,by omega⟩
  let i2 : Fin 33 := ⟨a+2*h,by omega⟩
  let i3 : Fin 33 := ⟨a+3*h,ha⟩
  have hsumV : lift i0+lift i1+lift i2+lift i3=0 := by
    apply hf
    simpa only [map_add, map_zero, i0, i1, i2, i3] using hsum
  have hrows : ∀ r ∈ Nat.primesBelow k,
      (padicValNat r (n+a*d) : ZMod 2) +
      (padicValNat r (n+(a+h)*d) : ZMod 2) +
      (padicValNat r (n+(a+2*h)*d) : ZMod 2) +
      (padicValNat r (n+(a+3*h)*d) : ZMod 2) = 0 := by
    intro r hr
    have hh' := congrArg (fun x : V => (x : Nat.primesBelow k → ZMod 2) ⟨r,hr⟩) hsumV
    simpa [lift,v,i0,i1,i2,i3,Submodule.coe_add] using hh'
  exact four_index_AP_small_rows_nonzero hn hd hcop hh (by omega) hprod hrows

#print axioms four_index_AP_small_rows_nonzero
#print axioms hypothetical_square_rank_at_least_three_of_finite_lemma

end Erdos672FourAPZeroSum
