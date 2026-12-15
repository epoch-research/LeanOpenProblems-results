import Submission.Erdos672ClassRank
import Submission.Erdos672Shortening
import Mathlib.Combinatorics.HalesJewett

/-!
# Finite van der Waerden bounds and hypothetical valuation rank

Mathlib's Hales--Jewett theorem yields a finite (not numerically evaluated)
length bound for every fixed finite number of colors.  Applied to the
valuation-column span, this proves that witnesses of a fixed prime exponent
and bounded rank have bounded length.  It does not give a rank upper bound
for arbitrary hypothetical witnesses.
-/

set_option maxHeartbeats 0
open scoped BigOperators
namespace Erdos672FiniteVDW

/-- A finitary van der Waerden consequence, with a bound depending only on
progression length and the finite color type. -/
theorem finite_vdw (m : ℕ) (hm : 0 < m) (κ : Type) [Finite κ] :
    ∃ K : ℕ, ∀ c : ℕ → κ, ∃ a h : ℕ,
      0 < h ∧ a+(m-1)*h < K ∧ ∀ j < m, c (a+j*h) = c a := by
  classical
  obtain ⟨ι, hιfin, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin m) κ
  letI : Fintype ι := hιfin
  refine ⟨Fintype.card ι*m+1, ?_⟩
  intro c
  have hbound (w : ι → Fin m) : (∑ i, (w i).val) < Fintype.card ι*m+1 := by
    have hle : (∑ i, (w i).val) ≤ ∑ _i : ι, m := by
      apply Finset.sum_le_sum
      intro i hi
      exact (w i).isLt.le
    simpa using Nat.lt_succ_of_le hle
  obtain ⟨l,col,hcol⟩ := hι (fun w => c (∑ i, (w i).val))
  let s : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  let h := s.card
  let a := ∑ i, ((l.idxFun i).map Fin.val).getD 0
  have hpos : 0 < h := by
    obtain ⟨i,hi⟩ := l.proper
    apply Finset.card_pos.mpr
    exact ⟨i, by simp [s,hi]⟩
  have hpoint (j : Fin m) (i : ι) :
      (l j i).val = ((l.idxFun i).map Fin.val).getD 0 +
        if l.idxFun i = none then j.val else 0 := by
    cases hi : l.idxFun i with
    | none => simp [Combinatorics.Line.coe_apply,hi]
    | some x => simp [Combinatorics.Line.coe_apply,hi]
  have hline (j : Fin m) : (∑ i, (l j i).val) = a+j.val*h := by
    simp_rw [hpoint, Finset.sum_add_distrib]
    dsimp [a,h,s]
    simp [Finset.sum_ite, Nat.mul_comm]
  let last : Fin m := ⟨m-1,by omega⟩
  have hlast := hbound (l last)
  rw [hline] at hlast
  have hlast' : a+(m-1)*h < Fintype.card ι*m+1 := by simpa [last] using hlast
  refine ⟨a,h,hpos,hlast',?_⟩
  intro j hj
  let x : Fin m := ⟨j,hj⟩
  let x0 : Fin m := ⟨0,hm⟩
  have heq := (hcol x).trans (hcol x0).symm
  change c (∑ i, (l x i).val) = c (∑ i, (l x0 i).val) at heq
  rw [hline,hline] at heq
  simpa [x,x0] using heq

/-- At any fixed rank bound, sufficiently long valuation columns have a
monochromatic index progression.  No perfect-power assumption is needed. -/
theorem bounded_rank_forces_same_class_AP (p R m : ℕ) [Fact p.Prime]
    (hm : 0 < m) :
    ∃ K : ℕ, ∀ k n d : ℕ, K ≤ k →
      Erdos672RankZeroSum.apValueRank k n d p ≤ R →
      ∃ a h : ℕ, 0 < h ∧ a+(m-1)*h < k ∧
        ∀ j < m, ∀ r ∈ Nat.primesBelow k,
          (padicValNat r (n+(a+j*h)*d) : ZMod p) = padicValNat r (n+a*d) := by
  classical
  obtain ⟨K,hK⟩ := finite_vdw m hm (Fin R → ZMod p)
  refine ⟨K,?_⟩
  intro k n d hk hrank
  let v : ℕ → Nat.primesBelow k → ZMod p :=
    fun i r => (padicValNat r.val (n+i*d) : ZMod p)
  let V := Submodule.span (ZMod p) (v '' (Finset.range k : Set ℕ))
  have hrank' : Module.finrank (ZMod p) V ≤ R := by
    simpa [Erdos672RankZeroSum.apValueRank, Erdos672RankZeroSum.valueRank, V, v] using hrank
  have hdim : Module.finrank (ZMod p) V ≤ Module.finrank (ZMod p) (Fin R → ZMod p) := by
    simpa [Module.finrank_fintype_fun_eq_card] using hrank'
  obtain ⟨f,hf⟩ := (finrank_le_iff_exists_linearMap (R := ZMod p)
    (M := V) (M' := Fin R → ZMod p)).mp hdim
  let lift (i : ℕ) : V := if hi : i < k then
    ⟨v i, Submodule.subset_span ⟨i,Finset.mem_range.mpr hi,rfl⟩⟩ else 0
  obtain ⟨a,h,hh,hend,hmono⟩ := hK (fun i => f (lift i))
  have ha : a < k := by omega
  have hi (j : ℕ) (hj : j < m) : a+j*h < k := by
    have hjle : j ≤ m-1 := by omega
    have hm := Nat.mul_le_mul_right h hjle
    omega
  refine ⟨a,h,hh,by omega,?_⟩
  intro j hj r hr
  have hv : lift (a+j*h) = lift a := hf (hmono j hj)
  have heq := congrArg (fun x : V => (x : Nat.primesBelow k → ZMod p) ⟨r,hr⟩) hv
  simpa [lift,hi j hj,ha,v] using heq

/-- A genuine bounded-rank witness transformation: for a fixed prime `p`,
rank bound `R`, and target length `m` divisible by `p`, sufficiently long
primitive `p`th-power product witnesses yield primitive witnesses of length
`m`.  The divisibility hypothesis is exactly what makes gcd-normalization
valid.  No uniform rank bound is asserted. -/
theorem bounded_rank_reduces_to_multiple_length (p R m : ℕ) [Fact p.Prime]
    (hm : 0 < m) (hdiv : p ∣ m) :
    ∃ K : ℕ, ∀ k n d q : ℕ, K ≤ k → 0 < n → 0 < d → n.Coprime d →
      (∏ t ∈ Finset.range k, (n+t*d))=q^p →
      Erdos672RankZeroSum.apValueRank k n d p ≤ R →
      m < k ∧ Erdos672Shortening.HasWitness m p := by
  obtain ⟨K,hK⟩ := bounded_rank_forces_same_class_AP p R m hm
  refine ⟨max K (m+1),?_⟩
  intro k n d q hk hn hd hcop hprod hrank
  have hk' : K ≤ k := (le_max_left K (m+1)).trans hk
  have hmk : m < k := lt_of_lt_of_le (Nat.lt_succ_self m) ((le_max_right K (m+1)).trans hk)
  obtain ⟨a,h,hh,hend,hclass⟩ := hK k n d hk' hrank
  let I : Finset ℕ := (Finset.range m).image (fun j => a+j*h)
  have hinj : Function.Injective (fun j : ℕ => a+j*h) := by
    intro x y heq
    exact Nat.mul_right_cancel hh (Nat.add_left_cancel heq)
  have hsub : I ⊆ Finset.range k := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j,hj,rfl⟩
    have hjm := Finset.mem_range.mp hj
    have hjle : j ≤ m-1 := by omega
    have hjh := Nat.mul_le_mul_right h hjle
    apply Finset.mem_range.mpr
    omega
  have hmz : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hdiv
  have hrows : ∀ r ∈ Nat.primesBelow k,
      ∑ i ∈ I, (padicValNat r (n+i*d) : ZMod p) = 0 := by
    intro r hr
    dsimp [I]
    rw [Finset.sum_image hinj.injOn]
    calc
      (∑ j ∈ Finset.range m, (padicValNat r (n+(a+j*h)*d) : ZMod p)) =
          ∑ _j ∈ Finset.range m, (padicValNat r (n+a*d) : ZMod p) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hclass j (Finset.mem_range.mp hj) r hr
      _ = 0 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hmz, zero_mul]
  obtain ⟨z,hz⟩ := Erdos672ZeroSum.subproduct_power_of_small_row_sums
    hn (by omega : 0 < k) hcop hprod I hsub hrows
  have hselected : (∏ j ∈ Finset.range m, (n+(a+j*h)*d)) = z^p := by
    dsimp [I] at hz
    rw [Finset.prod_image hinj.injOn] at hz
    exact hz
  obtain ⟨n',d',z',hn',hd',hc',hp'⟩ :=
    Erdos672Shortening.primitive_power_from_index_subprogression
      k m p n d a h z hn hd hh (Fact.out : p.Prime).pos hdiv hend hselected
  exact ⟨hmk,n',d',z',hn',hd',hc',hp'⟩

/-- In particular the bounded-rank transformation may choose the prime
exponent itself as a strictly shorter target length. -/
theorem bounded_rank_reduces_to_prime_length (p R : ℕ) [Fact p.Prime] :
    ∃ K : ℕ, ∀ k n d q : ℕ, K ≤ k → 0 < n → 0 < d → n.Coprime d →
      (∏ t ∈ Finset.range k, (n+t*d))=q^p →
      Erdos672RankZeroSum.apValueRank k n d p ≤ R →
      p < k ∧ Erdos672Shortening.HasWitness p p :=
  bounded_rank_reduces_to_multiple_length p R p (Fact.out : p.Prime).pos (dvd_refl p)

/-- Conditional on a no-three-positive-powers theorem, fixed prime exponent
and bounded valuation rank force bounded witness length. -/
theorem bounded_rank_excludes_long_of_no_three (p R : ℕ) [Fact p.Prime]
    (hno : Erdos672Classes.NoThreeRationalPowers p) :
    ∃ K : ℕ, ∀ k n d q : ℕ, K ≤ k → 0 < n → 0 < d → n.Coprime d →
      (∏ t ∈ Finset.range k, (n+t*d))=q^p →
      R < Erdos672RankZeroSum.apValueRank k n d p := by
  obtain ⟨K,hK⟩ := bounded_rank_forces_same_class_AP p R 3 (by omega)
  refine ⟨K,?_⟩
  intro k n d q hk hn hd hcop hprod
  by_contra! hrank
  obtain ⟨a,h,hh,hend,hclass⟩ := hK k n d hk hrank
  apply Erdos672Classes.class_no_three_of_no_three (Fact.out : p.Prime)
    hn hd hcop hprod hno hh (by omega : a+2*h < k)
  · intro r hr
    simpa using hclass 1 (by omega) r hr
  · intro r hr
    simpa using hclass 2 (by omega) r hr

/-- Unconditional cube specialization, using the Lean-proved rational-cube
descent rather than the external Darmon--Merel theorem. -/
theorem bounded_rank_excludes_long_cubic (R : ℕ) :
    ∃ K : ℕ, ∀ k n d q : ℕ, K ≤ k → 0 < n → 0 < d → n.Coprime d →
      (∏ t ∈ Finset.range k, (n+t*d))=q^3 →
      R < Erdos672RankZeroSum.apValueRank k n d 3 := by
  exact bounded_rank_excludes_long_of_no_three 3 R Erdos672Classes.noThreeRationalCubes

/-- The square specialization uses four equal classes, not the false claim
that three squares in AP are impossible. -/
theorem bounded_rank_excludes_long_square (R : ℕ) :
    ∃ K : ℕ, ∀ k n d q : ℕ, K ≤ k → 0 < n → 0 < d → n.Coprime d →
      (∏ t ∈ Finset.range k, (n+t*d))=q^2 →
      R < Erdos672RankZeroSum.apValueRank k n d 2 := by
  obtain ⟨K,hK⟩ := bounded_rank_forces_same_class_AP 2 R 4 (by omega)
  refine ⟨K,?_⟩
  intro k n d q hk hn hd hcop hprod
  by_contra! hrank
  obtain ⟨a,h,hh,hend,hclass⟩ := hK k n d hk hrank
  apply Erdos672Classes.square_class_no_four hn hd hcop hprod hh
    (by omega : a+3*h < k)
  · intro r hr
    simpa using hclass 1 (by omega) r hr
  · intro r hr
    simpa using hclass 2 (by omega) r hr
  · intro r hr
    simpa using hclass 3 (by omega) r hr

#print axioms finite_vdw
#print axioms bounded_rank_forces_same_class_AP
#print axioms bounded_rank_reduces_to_multiple_length
#print axioms bounded_rank_reduces_to_prime_length
#print axioms bounded_rank_excludes_long_of_no_three
#print axioms bounded_rank_excludes_long_cubic
#print axioms bounded_rank_excludes_long_square
end Erdos672FiniteVDW
