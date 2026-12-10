import Submission.PrivateCells
import Submission.FunctionHeight

/-!
# Signed layers at actual normalized function-field places

The marked spokes determine a finite active place set. At those places the site pole and
pair agreement assumptions of `Diagram.signed_private_estimate` follow from ordinary height
bounds. Potentials computed there can be extended by zero at every other place.
-/

noncomputable section
namespace Erdos104.GaugeLayer

open TauCeti TauCeti.AlgebraicGeometry Finset Erdos104.FunctionHeight
attribute [local instance] Classical.propDecidable Classical.decEq
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The gauge order API for an actual place. -/
def placeOrder (v : Place k F) : Ord F where
  val := v.ord
  zero := v.ord_zero
  neg := v.ord_neg
  inv := v.ord_inv
  mul := v.ord_mul
  tri := by
    intro x y h
    have H := v.min_ord_le_ord_add (f:=x) (g:=-y) (by simpa only [←sub_eq_add_neg] using h)
    simpa only [v.ord_neg, ←sub_eq_add_neg] using H

@[simp] lemma placeOrder_val (v : Place k F) (x : F) : (placeOrder v).val x = v.ord x := rfl

/-- Positive orders can be summed even across poles, by first restricting to the nonnegative
places in the test set. -/
theorem pos_order_budget [IsAlgClosed k] (hF : IsFunctionField k F) (S : Finset (Place k F)) (x : F) :
    ∑ v : S, (v.val.ord x).toNat ≤ (height hF x).toNat := by
  rw [sum_coe_sort S (fun v => (v.ord x).toNat)]
  let S' := S.filter (fun v => 0 ≤ v.ord x)
  have hx : ∑ v ∈ S', (v.ord x).toNat = ∑ v ∈ S, (v.ord x).toNat := by
    apply sum_subset (filter_subset ..); intro v hv hn
    have h : ¬ 0 ≤ v.ord x := fun hh => hn (mem_filter.mpr ⟨hv,hh⟩)
    omega
  rw [←hx]
  have h := sum_order_le hF x S' (fun v => (v.ord x).toNat) fun v hv => by
    rw [Int.toNat_of_nonneg (mem_filter.mp hv).2]
  rw [←Nat.cast_sum] at h
  omega

/-- Total pole multiplicity on any tested places is bounded by the height of the function. -/
theorem pole_budget [IsAlgClosed k] (hF : IsFunctionField k F) (S : Finset (Place k F)) (x : F) :
    ∑ v : S, (placeOrder v.val).pole x ≤ (height hF x).toNat := by
  simpa [Ord.pole] using pos_order_budget hF S x⁻¹

namespace Diagram
variable {I E : Type*} [Fintype I] [Fintype E] (D : Diagram F I E)

/-- The canonical nonzero field unit of the marked first-coordinate spoke. -/
def unitSpoke (e : E) (a : Fin 3) : Fˣ := Units.mk0 (D.u e a) (D.u_ne e a)

variable (hF : IsFunctionField k F)

/-- A single finite set includes the support of *every* quotient between marked spokes. -/
def places : Finset (Place k F) := univ.biUnion fun e => univ.biUnion fun a : Fin 3 =>
  (Divisor.principal hF (D.unitSpoke e a)).support

lemma zero_off {v : Place k F} (hv : v ∉ D.places hF) (e : E) (a : Fin 3) :
    v.ord (D.u e a) = 0 := by
  have hn : v ∉ (Divisor.principal hF (D.unitSpoke e a)).support := fun h =>
    hv (mem_biUnion.mpr ⟨e,mem_univ _,mem_biUnion.mpr ⟨a,mem_univ _,h⟩⟩)
  exact (Divisor.coeff_principal hF (D.unitSpoke e a) v).symm.trans (Finsupp.notMem_support_iff.mp hn)

/-- Largest possible needed layer: sum over all actual active signed-spoke poles, finite. -/
def depthCut (S : Finset (Place k F)) : ℕ := ∑ v : S, ∑ e, ∑ a, (
  (placeOrder v.val).pole (D.u e a) + (placeOrder v.val).pole (D.flip.u e a))

theorem depthCut_spec (S : Finset (Place k F)) (v : S) (e : E) (a : Fin 3) :
    (placeOrder v.val).pole (D.u e a) ≤ D.depthCut S ∧ (placeOrder v.val).pole (D.flip.u e a) ≤ D.depthCut S := by
  let f (w : S) (q : E) (i : Fin 3) :=
    (placeOrder w.val).pole (D.u q i)+(placeOrder w.val).pole (D.flip.u q i)
  have ha := single_le_sum (f := f v e) (fun _ _ => Nat.zero_le _) (mem_univ a)
  have he := single_le_sum (f := fun j => ∑ i, f v j i) (fun _ _ => Nat.zero_le _) (mem_univ e)
  have hv := single_le_sum (f := fun w => ∑ j, ∑ i, f w j i) (fun _ _ => Nat.zero_le _) (mem_univ v)
  have hall : f v e a ≤ D.depthCut S := ha.trans (he.trans hv)
  dsimp only [f] at hall
  omega

/-- The site coordinate bounds from the pinned model give both needed all-place energy bounds. -/
theorem site_budgets [IsAlgClosed k] (S : Finset (Place k F)) {x : I → F} {H : ℕ}
    (hx : ∀ i, height hF (x i) ≤ H) :
    (∑ v : S, ∑ i, (placeOrder v.val).pole (x i)) ≤ Fintype.card I * H ∧
    ∀ i j, (∑ v : S, (v.val.ord (x i-x j)).toNat) ≤ 2*H := by
  constructor
  · rw [sum_comm]
    apply le_trans _ (ge_of_eq (show Fintype.card I*H = ∑ _ : I, H by simp))
    apply sum_le_sum; intro i _
    have hh := pole_budget hF S (x i)
    have bound := hx i
    omega
  · intro i j
    have hc := pos_order_budget hF S (x i-x j)
    have hh := height_sub hF (x i) (x j)
    have h₁ := hx i; have h₂ := hx j
    omega

/-- All first-coordinate spokes may be viewed as field units. -/
abbrev gain (e : E) (a b : Fin 3) : Fˣ := D.unitSpoke e a / D.unitSpoke e b

/-- The local order family on the common active place set. -/
abbrev orders := fun v : D.places hF => placeOrder v.val

/-- The canonical active depth cutoff. -/
abbrev cutoff := D.depthCut (D.places hF)

/-- Finitely supported signed potentials, extended by zero outside ALL active places. -/
def siteDiv (M : ℕ) (i : I) : Divisor k F := Finsupp.indicator (D.places hF) fun v hv =>
  D.signedPotential (D.orders hF) (D.cutoff hF) M ⟨v,hv⟩ i

/-- Actual principal divisor discrepancy at a marked pair. -/
def deltaDiv (M : ℕ) (e : E) (a b : Fin 3) := Divisor.principal hF (D.gain e a b) -
  (D.siteDiv hF M (D.site e a) - D.siteDiv hF M (D.site e b))

/-- Natural-number ℓ¹ mass of an integral divisor. -/
def dmass {P : Type*} (v : P →₀ ℤ) : ℕ := v.sum fun _ n => n.natAbs

private lemma deltaDiv_eval (M : ℕ) {v : Place k F} (hv : v ∈ D.places hF) (e : E) (a b : Fin 3) :
    D.deltaDiv hF M e a b v = v.ord (D.u e a / D.u e b) -
      (D.signedPotential (D.orders hF) (D.cutoff hF) M ⟨v,hv⟩ (D.site e a) -
       D.signedPotential (D.orders hF) (D.cutoff hF) M ⟨v,hv⟩ (D.site e b)) := by
  simp only [deltaDiv, siteDiv, Finsupp.sub_apply, Finsupp.indicator_of_mem hv]
  have H := Divisor.coeff_principal hF (D.gain e a b) v
  simp only [gain, Units.val_div_eq_div_val, unitSpoke, Units.val_mk0] at H
  exact congrArg (fun k : ℤ => k-_) H

private lemma deltaDiv_off (M : ℕ) {v : Place k F} (hv : v ∉ D.places hF) (e : E) (a b : Fin 3) :
    D.deltaDiv hF M e a b v = 0 := by
  simp only [deltaDiv,siteDiv, Finsupp.sub_apply,Finsupp.indicator_of_notMem hv,sub_zero]
  change (Divisor.principal hF (D.gain e a b)).coeff v = 0
  rw [Divisor.coeff_principal]
  simp only [gain,Units.val_div_eq_div_val,unitSpoke,Units.val_mk0]
  rw [div_eq_mul_inv,v.ord_mul (D.u_ne e _) (inv_ne_zero (D.u_ne e _)),v.ord_inv,
    D.zero_off hF hv e a,D.zero_off hF hv e b]; simp

/-- Exact mass on *all* places agrees with the finite signed-layer cost. -/
theorem dmass_eq (M : ℕ) (e : E) (a b : Fin 3) :
    dmass (D.deltaDiv hF M e a b) = ∑ v : D.places hF, (v.val.ord (D.u e a / D.u e b) -
      (D.signedPotential (D.orders hF) (D.cutoff hF) M v (D.site e a) -
       D.signedPotential (D.orders hF) (D.cutoff hF) M v (D.site e b))).natAbs := by
  let d := D.deltaDiv hF M e a b
  have hs : d.support ⊆ D.places hF := by
    intro v hv; by_contra hn
    exact Finsupp.mem_support_iff.mp hv (D.deltaDiv_off hF M hn e a b)
  rw [dmass, Finsupp.sum_of_support_subset d hs _ (by simp), ←sum_coe_sort]
  exact sum_congr rfl fun v _ => congrArg Int.natAbs (D.deltaDiv_eval hF M v.property e a b)

/-- One cost dominates all nine ordered-pair choices, not their independent worst-place
choices (which might not correspond to one common observed gain). -/
def worstCost (M : ℕ) (e : E) : ℕ := univ.sup (fun p : Fin 3 × Fin 3 => dmass (D.deltaDiv hF M e p.1 p.2))

lemma pair_le_worst (M : ℕ) (e : E) (a b : Fin 3) : dmass (D.deltaDiv hF M e a b) ≤ D.worstCost hF M e := by
  unfold worstCost
  let w (p : Fin 3 × Fin 3) : ℕ := dmass (D.deltaDiv hF M e p.1 p.2)
  change w (a,b) ≤ univ.sup w
  apply Finset.le_sup (s:=univ) (f:=w) (b:=(a,b))
  exact mem_univ _

/-- The sole contact term is the actual six bounded-owner, doubled-depth families. -/
def contacts (M s : ℕ) : ℕ :=
  ∑ a : Fin 3, ∑ l : D.layer (D.places hF) (D.cutoff hF),
    ((D.boundedEvents (D.orders hF) M s a l).card + (D.flip.boundedEvents (D.orders hF) M s a l).card)

/-- Finite signed gauge estimate at all normalized places of a single function field, using
only actual coordinate heights and the two geometric quota inputs (mixed place cap, deeper
bounded-owner contacts). The output is on actual principal divisors. -/
theorem total_cost [IsAlgClosed k] {K H : ℕ} {Q : ℕ → ℕ} (hq : Monotone Q)
    (hQ : D.HereditaryMixed (D.orders hF) Q)
    (A s M : ℕ) (hc : D.PairCap K) (hz : ∀ i, height hF (D.z i) ≤ H)
    (hw : ∀ i, height hF (D.w i) ≤ H)
    (hs : ∀ k, s < k → (A+1)^2*(A*Q k) ≤ k^2) :
    let n := Fintype.card I
    A*(∑ e, D.worstCost hF M e) ≤ A*(4*basicBudget n K (n*H) (2*H) (Q n) M) +
      2*A*D.contacts hF M s + 12*(2*(n*(n-1)*(2*H)) + 2*K*(n*H)*n) := by
  choose pair he hp using fun e => exists_mem_eq_sup (univ : Finset (Fin 3 × Fin 3)) univ_nonempty
    (fun p => dmass (D.deltaDiv hF M e p.1 p.2))
  have hh (e : E) : D.worstCost hF M e = dmass (D.deltaDiv hF M e (pair e).1 (pair e).2) := hp e
  obtain ⟨hza,hzz⟩ := site_budgets hF (D.places hF) hz
  obtain ⟨hwa,hww⟩ := site_budgets hF (D.places hF) hw
  simp only [hh,D.dmass_eq]
  exact D.signed_private_estimate (D.orders hF) hq hQ A s M (fun e => (pair e).1) (fun e => (pair e).2)
    hc (fun v e a => (D.depthCut_spec _ v e a).1) (fun v e a => (D.depthCut_spec _ v e a).2)
    hza hwa (fun i j _ => hzz i j) (fun i j _ => hww i j) hs

private theorem bounded_subset {V : Type*} [Fintype V] (o : V → Ord F) {R M s : ℕ}
    (a : Fin 3) (l : D.layer V R) : D.boundedEvents o M s a l ⊆ D.boundedEvents o s s a l := by
  by_cases hm : D.light o M l
  · by_cases hs : D.light o s l
    · have hs' : (D.pool (o l.1) l.2).card ≤ s := hs
      simp [boundedEvents, pOwners, pEvents, hm, hs, hs']
    · have hs' : ¬ (D.pool (o l.1) l.2).card ≤ s := hs
      simp [boundedEvents, pOwners, pEvents, hm, hs, hs']
  · simp [boundedEvents, pOwners, pEvents, hm]

/-- Only the fixed owner cutoff matters in the contact input. In particular the changing
macro threshold `M` need not be known by the local contact theorem. -/
theorem contacts_le (M s : ℕ) : D.contacts hF M s ≤ D.contacts hF s s := by
  unfold contacts
  apply sum_le_sum; intro a _; apply sum_le_sum; intro l _
  exact add_le_add (card_le_card (D.bounded_subset _ a l)) (card_le_card (D.flip.bounded_subset _ a l))

/-- The outer cutoff controls all three nonprivate terms at once. Its squared size in
`M=n/A²` is needed to balance the square-root error against the pole layer count. -/
private theorem core_scale (n K H T A : ℕ) (ha : 0 < A) (ht : (A+1)^2*(A*T) ≤ n^2) :
    A * (4*basicBudget n K (n*H) (2*H) T (n/A^2)) ≤ (8+96*K)*(n^2*H) := by
  let M := n/A^2
  have hM : A^2*M ≤ n := Nat.mul_div_le ..
  have hM' : n ≤ A^2*(M+1) := (Nat.lt_mul_div_succ n (pow_pos ha 2)).le
  have hAT : A^2*(A*T) ≤ n^2 := le_trans (by gcongr <;> omega) ht
  have hmacro : (2*(n*H)*T)/(M+1) ≤ 2*(A^2*H)*T := by
    apply Nat.div_le_of_le_mul
    calc 2*(n*H)*T ≤ 2*((A^2*(M+1))*H)*T := by gcongr
         _ = _ := by ring
  have hd : A*((2*(n*H)*T)/(M+1)) ≤ 2*(n^2*H) := by
    calc _ ≤ A*(2*(A^2*H)*T) := Nat.mul_le_mul_left _ hmacro
         _ = 2*((A^2*(A*T))*H) := by ring
         _ ≤ _ := by gcongr
  have hM₂ : A*M ≤ n := le_trans (Nat.mul_le_mul_right M (by nlinarith [Nat.one_le_iff_ne_zero.mpr (ne_of_gt ha)] : A ≤ A^2)) hM
  have hmul : A*(18*K*M*(n*H)) ≤ 18*K*(n^2*H) := by
    calc _ = 18*K*(A*M)*(n*H) := by ring
         _ ≤ 18*K*n*(n*H) := by gcongr
         _ = _ := by ring
  let N := K^2*M*(2*(n*H))*(n*(n-1)*(2*H))
  have hroot : A*N.sqrt ≤ 2*K*(n^2*H) := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc _ = A^2*(N.sqrt*N.sqrt) := by ring
         _ ≤ A^2*N := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
         _ = 4*(A^2*M)*K^2*n^2*(n-1)*H^2 := by dsimp [N]; ring
         _ ≤ 4*n*K^2*n^2*n*H^2 := by gcongr <;> omega
         _ = _ := by ring
  change A*(4*((2*(n*H)*T)/(M+1) + 18*K*M*(n*H) + 3*N.sqrt)) ≤ _
  nlinarith only [hd, hmul, hroot]

/-- All noncontact discrepancies become small after multiplying by any prescribed fixed
precision `m`. With the hereditary envelope fixed, its single cutoff `s` suffices. -/
theorem scaled_cost [IsAlgClosed k] {K H : ℕ} {Q : ℕ → ℕ} (hq : Monotone Q)
    (hQ : D.HereditaryMixed (D.orders hF) Q) (m A s : ℕ) (ha : 0 < A)
    (hma : 2*m*(56+120*K) ≤ A) (hn : s < Fintype.card I)
    (hc : D.PairCap K) (hz : ∀ i, height hF (D.z i) ≤ H) (hw : ∀ i, height hF (D.w i) ≤ H)
    (hs : ∀ k, s < k → (A+1)^2*(A*Q k) ≤ k^2)
    (ht : 4*m*D.contacts hF s s ≤ (Fintype.card I)^2*H) :
    m*(∑ e, D.worstCost hF ((Fintype.card I)/A^2) e) ≤ (Fintype.card I)^2*H := by
  let n := Fintype.card I
  let x := n^2*H
  let c := ∑ e, D.worstCost hF (n/A^2) e
  have hb := core_scale n K H (Q n) A ha (hs n hn)
  have hu := D.total_cost hF hq hQ A s (n/A^2) hc hz hw hs
  have hr : 12*(2*(n*(n-1)*(2*H)) + 2*K*(n*H)*n) ≤ (48+24*K)*x := by
    calc _ ≤ 12*(2*(n*n*(2*H)) + 2*K*(n*H)*n) := by gcongr <;> omega
         _ = _ := by dsimp [x]; ring
  have hcont := Nat.mul_le_mul_left (2*A) (D.contacts_le hF (n/A^2) s)
  have hsum : A*c ≤ (56+120*K)*x + 2*A*D.contacts hF s s := by
    apply hu.trans; dsimp [x,n] at hr hb ⊢; linarith only [hr,hb,hcont]
  apply Nat.le_of_mul_le_mul_left (c := 2*A) _ (by omega)
  calc
    _ = 2*m*(A*c) := by ring
    _ ≤ 2*m*((56+120*K)*x + 2*A*D.contacts hF s s) := Nat.mul_le_mul_left _ hsum
    _ = 2*m*(56+120*K)*x + A*(4*m*D.contacts hF s s) := by ring
    _ ≤ A*x + A*x := by gcongr
    _ = _ := by ring

/-- Uniformity in the diagram: the light scale divisor `A²` and the maximum owner count
needed by the contact hypothesis depend only on precision, pair-cap, and mixed envelope.
In particular heights and ambient field degrees do not enter the cutoffs. -/
theorem precision_cutoffs (m K : ℕ) {Q : ℕ → ℕ}
    (hsmall : ∀ d, ∃ s, ∀ i, s < i → d*Q i ≤ i^2) :
    ∃ A s : ℕ, 0 < A ∧ 2*m*(56+120*K) ≤ A ∧ ∀ i, s < i → (A+1)^2*(A*Q i) ≤ i^2 := by
  let A := 2*m*(56+120*K)+1
  obtain ⟨s,hs⟩ := hsmall ((A+1)^2*A)
  refine ⟨A,s,Nat.succ_pos _,Nat.le_succ _,?_⟩
  simpa only [mul_assoc] using hs

end Diagram
end Erdos104.GaugeLayer
