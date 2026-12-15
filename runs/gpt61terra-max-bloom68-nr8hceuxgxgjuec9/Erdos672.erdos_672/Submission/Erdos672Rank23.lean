import Submission.Erdos672FourAPZeroSum
import Submission.Erdos672SparseBlockRows

/-!
# A strengthened 23-index square-rank obstruction

The arithmetic implication is kernel checked.  The finite coloring lemma is
an explicit hypothesis: it has an independently audited DRAT/LRAT certificate
under `/workspace/erdos672_rank23/`, but that certificate is not replayed in
the Lean kernel.  The lemma combines zero-sum 4-APs with two sparse
8-index block identities; its 22-index abstract coloring model is sharp.
-/

set_option maxHeartbeats 0
open scoped BigOperators
namespace Erdos672Rank23

/-- The four indices of an arithmetic progression. -/
def fourPattern (a h : ℕ) : Finset ℕ :=
  (Finset.range 4).image (fun j => a+j*h)

/-- A concrete 22-position coloring witnessing sharpness of the abstract
23-index statement.  The pair coordinates represent the bits of the model. -/
def sharp22 : Fin 22 → ZMod 2 × ZMod 2 :=
  ![(0,0),(0,1),(1,1),(0,0),(1,1),(0,1),(1,1),(1,0),(1,0),(1,0),
    (0,1),(1,0),(1,1),(0,1),(1,0),(1,1),(1,1),(1,1),(0,1),(0,0),(0,1),(1,1)]

/-- The 22-coloring avoids zero-sum 4-term index progressions. -/
theorem sharp22_no_four_AP (a h : ℕ) (ha : a+3*h < 22) (hh : 0 < h) :
    sharp22 ⟨a,by omega⟩ + sharp22 ⟨a+h,by omega⟩ +
      sharp22 ⟨a+2*h,by omega⟩ + sharp22 ⟨a+3*h,ha⟩ ≠ 0 := by
  have hab : a ≤ 21 := by omega
  have hhb : h ≤ 7 := by omega
  interval_cases a <;> interval_cases h <;> norm_num [sharp22] at * <;>
    (first | omega | decide)

/-- The 22-coloring also avoids the first sparse eight-index pattern. -/
theorem sharp22_no_first_eight (a h : ℕ) (ha : a+15*h < 22) (hh : 0 < h) :
    sharp22 ⟨a,by omega⟩ + sharp22 ⟨a+3*h,by omega⟩ +
      sharp22 ⟨a+5*h,by omega⟩ + sharp22 ⟨a+6*h,by omega⟩ +
      sharp22 ⟨a+9*h,by omega⟩ + sharp22 ⟨a+10*h,by omega⟩ +
      sharp22 ⟨a+12*h,by omega⟩ + sharp22 ⟨a+15*h,ha⟩ ≠ 0 := by
  have heq : h=1 := by omega
  subst h
  have hab : a ≤ 6 := by omega
  interval_cases a <;> norm_num [sharp22] at * <;> (first | omega | decide)

/-- It avoids the second sparse eight-index pattern as well. -/
theorem sharp22_no_second_eight (a h : ℕ) (ha : a+20*h < 22) (hh : 0 < h) :
    sharp22 ⟨a,by omega⟩ + sharp22 ⟨a+5*h,by omega⟩ +
      sharp22 ⟨a+8*h,by omega⟩ + sharp22 ⟨a+9*h,by omega⟩ +
      sharp22 ⟨a+11*h,by omega⟩ + sharp22 ⟨a+12*h,by omega⟩ +
      sharp22 ⟨a+15*h,by omega⟩ + sharp22 ⟨a+20*h,ha⟩ ≠ 0 := by
  have heq : h=1 := by omega
  subst h
  have hab : a ≤ 1 := by omega
  interval_cases a <;> norm_num [sharp22] at * <;> (first | omega | decide)

/-- All the shapes appearing in the finite 23-index statement. -/
def Allowed23 (S : Finset ℕ) : Prop :=
  (∃ a h, 0 < h ∧ a+3*h < 23 ∧ S = fourPattern a h) ∨
  (∃ a h, 0 < h ∧ a+15*h < 23 ∧ S = Erdos672SparseBlockRows.eightPattern a h) ∨
  (∃ a h, 0 < h ∧ a+20*h < 23 ∧ S = Erdos672SparseBlockRows.eightPatternSecond a h)

/-- Extend a coloring by zero outside the 23-element interval. -/
def colorAt (v : Fin 23 → ZMod 2 × ZMod 2) (i : ℕ) : ZMod 2 × ZMod 2 :=
  if hi : i < 23 then v ⟨i,hi⟩ else 0

/-- The finite statement, without a normalization on the first color. -/
def ZeroSum23 : Prop :=
  ∀ v : Fin 23 → ZMod 2 × ZMod 2,
    ∃ S : Finset ℕ, Allowed23 S ∧ (∑ i ∈ S, colorAt v i) = 0

/-- The exact normalized statement encoded in the LRAT certificate. -/
def NormalizedZeroSum23 : Prop :=
  ∀ v : Fin 23 → ZMod 2 × ZMod 2, v 0 = 0 →
    ∃ S : Finset ℕ, Allowed23 S ∧ (∑ i ∈ S, colorAt v i) = 0

theorem fourPattern_subset_range {a h k : ℕ} (ha : a+3*h < k) :
    fourPattern a h ⊆ Finset.range k := by
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨j,hj,rfl⟩
  have hjle : j ≤ 3 := by
    have := Finset.mem_range.mp hj
    omega
  have hm : j*h ≤ 3*h := Nat.mul_le_mul_right h hjle
  apply Finset.mem_range.mpr
  omega

theorem allowed_subset_range {S : Finset ℕ} (h : Allowed23 S) :
    S ⊆ Finset.range 23 := by
  rcases h with ⟨a,t,ht,ha,rfl⟩ | ⟨a,t,ht,ha,rfl⟩ | ⟨a,t,ht,ha,rfl⟩
  · exact fourPattern_subset_range ha
  · exact Erdos672SparseBlockRows.eightPattern_subset_range ha
  · exact Erdos672SparseBlockRows.eightPatternSecond_subset_range ha

/-- Every allowed shape has an even cardinality, in fact four or eight. -/
theorem allowed_card_four_or_eight {S : Finset ℕ} (h : Allowed23 S) :
    S.card = 4 ∨ S.card = 8 := by
  have hinj (a t : ℕ) (ht : 0 < t) : Function.Injective (fun i : ℕ => a+i*t) := by
    intro x y heq
    exact Nat.mul_right_cancel ht (Nat.add_left_cancel heq)
  rcases h with ⟨a,t,ht,ha,rfl⟩ | ⟨a,t,ht,ha,rfl⟩ | ⟨a,t,ht,ha,rfl⟩
  · left
    unfold fourPattern
    rw [Finset.card_image_of_injective _ (hinj a t ht)]
    simp
  · right
    unfold Erdos672SparseBlockRows.eightPattern
    rw [Finset.card_image_of_injective _ (hinj a t ht)]
    decide
  · right
    unfold Erdos672SparseBlockRows.eightPatternSecond
    rw [Finset.card_image_of_injective _ (hinj a t ht)]
    decide

/-- Translating all colors by the first color removes the normalization:
every allowed pattern has even size and the color group has exponent two. -/
theorem normalized_implies_full (H : NormalizedZeroSum23) : ZeroSum23 := by
  classical
  intro v
  let w : Fin 23 → ZMod 2 × ZMod 2 := fun i => v i-v 0
  have hw : w 0 = 0 := by simp [w]
  obtain ⟨S,hshape,hsum⟩ := H w hw
  have hsub := allowed_subset_range hshape
  have hsplit : (∑ i ∈ S, colorAt w i) =
      (∑ i ∈ S, colorAt v i) - ∑ _i ∈ S, v 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi23 := Finset.mem_range.mp (hsub hi)
    simp [colorAt,hi23,w]
  have h4 : ∀ c : ZMod 2 × ZMod 2, 4 • c = 0 := by decide
  have h8 : ∀ c : ZMod 2 × ZMod 2, 8 • c = 0 := by decide
  have hconst : (∑ _i ∈ S, v 0) = 0 := by
    rw [Finset.sum_const]
    rcases allowed_card_four_or_eight hshape with hc | hc
    · rw [hc]; exact h4 _
    · rw [hc]; exact h8 _
  refine ⟨S,hshape,?_⟩
  rw [hsplit,hconst,sub_zero] at hsum
  exact hsum

/-- A four-index pattern has a nonsquare product even without primitivity. -/
theorem fourPattern_not_square (n d a h z : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hh : 0 < h) :
    (∏ i ∈ fourPattern a h, (n+i*d)) ≠ z^2 := by
  have hinj : Function.Injective (fun i : ℕ => a+i*h) := by
    intro x y heq
    exact Nat.mul_right_cancel hh (Nat.add_left_cancel heq)
  have hfactor : (∏ i ∈ fourPattern a h, (n+i*d)) =
      (n+a*d)*((n+a*d)+h*d)*((n+a*d)+2*(h*d))*((n+a*d)+3*(h*d)) := by
    unfold fourPattern
    rw [Finset.prod_image hinj.injOn]
    simp [Finset.prod_range_succ] <;> ring
  intro heq
  have hf := ConcordantDescent.euler_four_square_product (n+a*d) (h*d) z
    (by positivity) (by positivity)
  exact hf (hfactor.symm.trans heq)

/-- Any allowed shape has a nonsquare subproduct of a positive AP. -/
theorem allowed_not_square {S : Finset ℕ} (h : Allowed23 S)
    (n d z : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (∏ i ∈ S, (n+i*d)) ≠ z^2 := by
  rcases h with ⟨a,t,ht,ha,rfl⟩ | ⟨a,t,ht,ha,rfl⟩ | ⟨a,t,ht,ha,rfl⟩
  · exact fourPattern_not_square n d a t z hn hd ht
  · exact Erdos672SparseBlockRows.translated_sparse_eight_not_square n d a t z hn hd ht
  · exact Erdos672SparseBlockRows.translated_second_sparse_eight_not_square n d a t z hn hd ht

/-- The independently certified finite lemma implies square valuation rank at
least three for every hypothetical primitive square-product AP of length 23
or more.  The finite lemma remains a hypothesis, not a Lean axiom. -/
theorem hypothetical_square_rank_at_least_three_of_finite_lemma
    (H : ZeroSum23) {k n d q : ℕ}
    (hk : 23 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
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
  let lift (i : ℕ) : V := if hi : i < k then
    ⟨v i, Submodule.subset_span ⟨i,Finset.mem_range.mpr hi,rfl⟩⟩ else 0
  let col : Fin 23 → ZMod 2 × ZMod 2 := fun i => f (lift i.val)
  obtain ⟨S,hshape,hsum⟩ := H col
  have hsub : S ⊆ Finset.range 23 := allowed_subset_range hshape
  have hi23 (i : ℕ) (hi : i ∈ S) : i < 23 := Finset.mem_range.mp (hsub hi)
  have hiK (i : ℕ) (hi : i ∈ S) : i < k := by have := hi23 i hi; omega
  have hcoord (i : ℕ) (hi : i ∈ S) : colorAt col i = f (lift i) := by
    simp [colorAt, hi23 i hi, col]
  have hsumF : (∑ i ∈ S, f (lift i)) = 0 := by
    calc
      (∑ i ∈ S, f (lift i)) = ∑ i ∈ S, colorAt col i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hcoord i hi).symm
      _ = 0 := hsum
  have hsumV : (∑ i ∈ S, lift i) = 0 := by
    apply hf
    simpa only [map_sum, map_zero] using hsumF
  have hrows : ∀ r ∈ Nat.primesBelow k,
      ∑ i ∈ S, (padicValNat r (n+i*d) : ZMod 2) = 0 := by
    intro r hr
    have heval := congrArg (fun z : V => (z : Nat.primesBelow k → ZMod 2) ⟨r,hr⟩) hsumV
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_zero, Pi.zero_apply] at heval
    calc
      (∑ i ∈ S, (padicValNat r (n+i*d) : ZMod 2)) =
          ∑ i ∈ S, ((lift i : V) : Nat.primesBelow k → ZMod 2) ⟨r,hr⟩ := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [lift, hiK i hi, v]
      _ = 0 := heval
  have hsubK : S ⊆ Finset.range k := by
    intro i hi
    exact Finset.mem_range.mpr (hiK i hi)
  obtain ⟨z,hz⟩ := Erdos672ZeroSum.subproduct_power_of_small_row_sums
    hn (by omega : 0 < k) hcop hprod S hsubK hrows
  exact allowed_not_square hshape n d z hn hd hz

/-- The exact normalized finite hypothesis from the certificate also implies
the rank bound; its normalization has been removed in Lean above. -/
theorem hypothetical_square_rank_at_least_three_of_normalized_lemma
    (H : NormalizedZeroSum23) {k n d q : ℕ}
    (hk : 23 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d))=q^2) :
    3 ≤ Erdos672RankZeroSum.apValueRank k n d 2 :=
  hypothetical_square_rank_at_least_three_of_finite_lemma
    (normalized_implies_full H) hk hn hd hcop hprod

#print axioms sharp22_no_four_AP
#print axioms sharp22_no_first_eight
#print axioms sharp22_no_second_eight
#print axioms fourPattern_subset_range
#print axioms allowed_subset_range
#print axioms allowed_card_four_or_eight
#print axioms normalized_implies_full
#print axioms hypothetical_square_rank_at_least_three_of_normalized_lemma
#print axioms fourPattern_not_square
#print axioms allowed_not_square
#print axioms hypothetical_square_rank_at_least_three_of_finite_lemma
end Erdos672Rank23
