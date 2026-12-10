import Submission.StreamCore

/-! # Normalization of cyclic rows of raw slot masks

A cyclic row evaluated by fixing its left coordinate is the same as the
finset of compatible ordered pairs. A singly active slot contributes exactly
one unit of mean per output digit, while a doubly active slot inherits the
raw slot's normal and marked errors.
-/

namespace Erdos66.Stream.RowNorm
open Finset

/-- The target of the row need not be nonnegative (there may be a borrow). -/
def residue (b : ℕ) (t : ℤ) : ℕ := (t % (b:ℤ)).toNat

def mate (b : ℕ) (t : ℤ) (x : ℕ) : ℕ := ((t - (x:ℤ)) % (b:ℤ)).toNat

private theorem residue_lt {b : ℕ} (hb : 0<b) (t : ℤ) : residue b t < b := by
  have hb' : (b:ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  exact (Int.toNat_lt (Int.emod_nonneg _ hb')).2 (by simpa using Int.emod_lt t hb')

private theorem cast_residue {b : ℕ} (hb : 0<b) (t : ℤ) : (residue b t : ℤ) = t%(b:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hb.ne'))

private theorem mate_iff {b y : ℕ} (hb : 0<b) (hy : y<b) (t : ℤ) (x : ℕ) :
    x+y ≡ residue b t [MOD b] ↔ y = mate b t x := by
  have hc : ((x+y : ℕ):ℤ) = (x:ℤ) + (y:ℤ) := by push_cast; rfl
  rw [← Int.natCast_modEq_iff, hc, cast_residue hb]
  have h1 : (0:ℤ) ≤ y := by positivity
  have h2 : (y:ℤ)<(b:ℤ) := by exact_mod_cast hy
  have hm := cast_residue hb (t-x)
  change (mate b t x : ℤ) = (t-x)%(b:ℤ) at hm
  constructor
  · intro h
    have e := (h.trans (Int.mod_modEq t b)).sub_right (x:ℤ)
    simp only [add_sub_cancel_left] at e
    have ee : (y:ℤ) % b = (t-x) % b := e
    rw [Int.emod_eq_of_lt h1 h2, ← hm] at ee
    exact_mod_cast ee
  · rintro rfl
    have h0 : (mate b t x:ℤ) ≡ t-x [ZMOD b] := by rw [hm]; exact Int.mod_modEq ..
    exact (by simpa using h0.add_left (x:ℤ) : (x:ℤ) + (mate b t x:ℤ) ≡ t [ZMOD b]).trans
      (Int.mod_modEq ..).symm

private theorem mate_mate {b x : ℕ} (hb : 0<b) (hx : x<b) (t : ℤ) : mate b t (mate b t x)=x := by
  symm
  apply (mate_iff hb hx _ _).1
  rw [add_comm]
  exact (mate_iff hb (residue_lt hb (t-x)) t x).2 rfl

/-- Natural pair-row as in the physical chart (carry fixed to zero). -/
def pairs (b : ℕ) (S R : Finset ℕ) (n : ℕ) : Finset (ℕ×ℕ) :=
  (S×ˢR).filter fun z => z.1+z.2+0 ≡ n [MOD b]

/-- Real-weight row used in the mixed-radix induction. -/
noncomputable def row (b : ℕ) (f : ℕ → ℕ → ℝ) (t : ℤ) : ℝ := ∑ x ∈ range b, f x (mate b t x)

private theorem marked_card {b : ℕ} (hb : 0<b) {S R : Finset ℕ}
    (hS : S ⊆ range b) (hR : R ⊆ range b) (t : ℤ) (M : ℕ×ℕ → Prop) [DecidablePred M] :
    (((pairs b S R (residue b t)).filter M).card:ℕ) =
      ((range b).filter fun x => x ∈ S ∧ mate b t x ∈ R ∧ M (x,mate b t x)).card := by
  classical
  refine card_bij' (fun z _ => z.1) (fun x _ => (x,mate b t x)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x,y⟩ h
    simp only [pairs, mem_filter, mem_product, add_zero] at h
    have hy := (mate_iff hb (mem_range.mp (hR h.1.1.2)) t x).mp h.1.2
    subst y
    exact mem_filter.mpr ⟨hS h.1.1.1,h.1.1.1,h.1.1.2,h.2⟩
  · intro x hx
    rcases mem_filter.mp hx with ⟨_,hx,hy,hm⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩,hm⟩
    simpa only [add_zero] using (mate_iff (y:=mate b t x) hb (residue_lt hb (t-x)) t x).2 rfl
  · rintro ⟨x,y⟩ h
    simp only [pairs, mem_filter, mem_product, add_zero] at h
    exact Prod.ext rfl ((mate_iff hb (mem_range.mp (hR h.1.1.2)) t x).mp h.1.2).symm

noncomputable def dense (S : Finset ℕ) (p x : ℕ) : ℝ := if x∈S then (p:ℝ) else 0

/-- For a common slot, the weighted count is the raw count multiplied by the
square of the prime boost. Works for every local mark predicate. -/
theorem row_marked_dense {b p : ℕ} (hb : 0<b) {S : Finset ℕ}
    (hS : S⊆range b) (t : ℤ) (M : ℕ×ℕ → Prop) [DecidablePred M] :
    row b (fun x y => if M (x,y) then dense S p x * dense S p y else 0) t =
      (((pairs b S S (residue b t)).filter M).card : ℝ) * (p:ℝ)^2 := by
  classical
  rw [marked_card hb hS hS, row, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x∈S <;> by_cases hy : mate b t x∈S <;> by_cases hm : M (x,mate b t x) <;>
    simp [hx,hy,hm,dense,pow_two]

theorem row_both {b p : ℕ} (hb : 0<b) {S : Finset ℕ} (hS : S⊆range b) (t : ℤ) :
    row b (fun x y => dense S p x * dense S p y) t =
      ((pairs b S S (residue b t)).card : ℝ) * (p:ℝ)^2 := by
  simpa only [if_true,filter_true] using row_marked_dense (p:=p) hb hS t (fun _ => True)

theorem row_left {b p : ℕ} {S : Finset ℕ} (hS : S⊆range b) (t : ℤ) :
    row b (fun x _ => dense S p x) t = (S.card:ℝ)*p := by
  simp only [row,dense,sum_ite_mem,inter_eq_right.mpr hS,sum_const,nsmul_eq_mul]

theorem row_right {b p : ℕ} (hb : 0<b) {S : Finset ℕ} (hS : S⊆range b) (t : ℤ) :
    row b (fun _ y => dense S p y) t = (S.card:ℝ)*p := by
  rw [← row_left (p:=p) hS t]
  refine sum_bij' (fun x _ => mate b t x) (fun x _ => mate b t x)
    (fun x _ => mem_range.mpr (residue_lt hb (t-x))) (fun x _ => mem_range.mpr (residue_lt hb (t-x)))
    (fun x hx => mate_mate hb (mem_range.mp hx) t) (fun x hx => mate_mate hb (mem_range.mp hx) t)
    (fun _ _ => rfl)

/-- The elementary row certificate in normalized units. -/
structure Quality (b p : ℕ) (S : Finset ℕ) (M : ℕ×ℕ→Prop) [DecidablePred M]
    (δ γ : ℝ) : Prop where
  radix_pos : 0<b
  small : S⊆range b
  density : S.card * p = b
  close : ∀ n<b, |((pairs b S S n).card:ℝ)*(p:ℝ)^2 - b| ≤ δ*b
  mark : ∀ n<b, (((pairs b S S n).filter M).card:ℝ)*(p:ℝ)^2 ≤ γ*b

/-- Physical input: unboosted row counts are within a relative error of
`g = K*H`, and the marked part is bounded by `γ*g`. -/
theorem quality_of_counts {b p g : ℕ} {S : Finset ℕ} {M : ℕ×ℕ→Prop} [DecidablePred M]
    {δ γ : ℝ} (hb : 0<b) (hS : S⊆range b) (hd : S.card*p=b) (hbase : g * p^2=b)
    (hδ : ∀ n<b, |((pairs b S S n).card:ℝ)-g| ≤ δ*g)
    (hγ : ∀ n<b, (((pairs b S S n).filter M).card:ℝ) ≤ γ*g) : Quality b p S M δ γ := by
  have hb' : (g:ℝ)*(p:ℝ)^2 = b := by exact_mod_cast hbase
  refine ⟨hb,hS,hd,?_,?_⟩
  · intro n hn
    rw [← hb', ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (p:ℝ)), ← mul_assoc]
    gcongr; exact hδ n hn
  · intro n hn
    rw [← hb', ← mul_assoc]
    gcongr; exact hγ n hn

/-- Copy of one-slot weight, definitionally equal to the full-period adapter. -/
noncomputable def flag (C : Configuration) (p : ℕ→ℕ) (i r x : ℕ) : ℝ :=
  if r∈Ico (C.lo i) (C.hi i) then dense (C.S r) (p r) x else 1

noncomputable def slot (C : Configuration) (p : ℕ→ℕ) (i j r x y : ℕ) : ℝ :=
  flag C p i r x * flag C p j r y

def common (C : Configuration) (i j : ℕ) := Ico (C.lo i) (C.hi i) ∩ Ico (C.lo j) (C.hi j)

theorem row_bounds {C : Configuration} {p : ℕ → ℕ} {M : ℕ→ℕ×ℕ→Prop} [∀ r,DecidablePred (M r)]
    {δ γ : ℕ→ℝ} {i j r : ℕ} (t : ℤ) (hB : 0<C.B r)
    (hQ : (r∈Ico (C.lo i) (C.hi i) ∨ r∈Ico (C.lo j) (C.hi j)) →
      Quality (C.B r) (p r) (C.S r) (M r) (δ r) (γ r)) :
    row (C.B r) (slot C p i j r) t ∈ Set.Icc
      ((if r∈common C i j then 1-δ r else 1)*(C.B r:ℝ))
      ((if r∈common C i j then 1+δ r else 1)*(C.B r:ℝ)) := by
  classical
  by_cases hL : r∈Ico (C.lo i) (C.hi i) <;> by_cases hR : r∈Ico (C.lo j) (C.hi j)
  · have h := hQ (.inl hL)
    have he := h.close (residue (C.B r) t) (residue_lt hB _)
    simp only [abs_le] at he
    delta slot
    simp only [flag,hL,hR,if_true,common,mem_inter,and_self,row_both hB h.small,Set.mem_Icc]
    constructor <;> linarith
  · have h := hQ (.inl hL)
    have hd : ((C.S r).card:ℝ)*p r = C.B r := by exact_mod_cast h.density
    delta slot
    simp [flag,common,hL,hR,row_left h.small,hd]
  · have h := hQ (.inr hR)
    have hd : ((C.S r).card:ℝ)*p r = C.B r := by exact_mod_cast h.density
    delta slot
    simp [flag,common,hL,hR,row_right hB h.small,hd]
  · simp [slot,flag,common,hL,hR,row]

theorem row_marked_bounds {C : Configuration} {p : ℕ → ℕ} {M : ℕ→ℕ×ℕ→Prop} [∀ r,DecidablePred (M r)]
    {δ γ : ℕ→ℝ} {i j r : ℕ} (t : ℤ) (hr : r∈common C i j)
    (hQ : Quality (C.B r) (p r) (C.S r) (M r) (δ r) (γ r)) :
    row (C.B r) (fun x y => if M r (x,y) then slot C p i j r x y else 0) t ≤ γ r*(C.B r:ℝ) := by
  obtain ⟨hL,hR⟩ := mem_inter.mp hr
  simp only [slot,flag,hL,hR,if_true,row_marked_dense hQ.radix_pos hQ.small]
  exact hQ.mark _ (residue_lt hQ.radix_pos _)

/-- Convert a per-index budget multiplied by the number of indices to an
unweighted total budget; also valid for an empty index set. -/
theorem sum_budget {α : Type*} (J : Finset α) {ε : ℝ} (he : 0≤ε) (f : α→ℝ)
    (h : ∀ a∈J, (J.card:ℝ)*f a ≤ ε) : ∑ a∈J, f a ≤ ε := by
  classical
  obtain rfl | hJ := J.eq_empty_or_nonempty
  · simpa using he
  · have hh := sum_le_sum (s:=J) (g:=fun _ => ε) h
    rw [← mul_sum, sum_const, nsmul_eq_mul] at hh
    exact le_of_mul_le_mul_left hh (by exact_mod_cast card_pos.mpr hJ)

private lemma lower_product {α : Type*} (J : Finset α) (δ : α→ℝ)
    (h0 : ∀ a∈J, 0≤δ a) (h1 : ∀ a∈J, δ a≤1) :
    1 - ∑ a∈J, δ a ≤ ∏ a∈J, (1-δ a) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ha₀ := h0 a (mem_insert_self ..)
    have ha₁ := h1 a (mem_insert_self ..)
    have hJ₀ : ∀ x∈J, 0≤δ x := fun x hx => h0 x (mem_insert_of_mem hx)
    have hJ₁ : ∀ x∈J, δ x≤1 := fun x hx => h1 x (mem_insert_of_mem hx)
    have hh := mul_le_mul_of_nonneg_left (ih hJ₀ hJ₁) (sub_nonneg.mpr ha₁)
    exact (by nlinarith [mul_nonneg ha₀ (sum_nonneg hJ₀)] :
      1 - (δ a + ∑ i∈J,δ i) ≤ (1-δ a)*(1-∑ i∈J,δ i)).trans hh

/-- Product budgets usable directly with full mixed-radix row estimates.
`J` is the intersection of the active windows and `U` the rank prefix. Only
slots in `J` need error estimates. The marked estimate already pays for the
exponential tilt of the heavy edges. -/
theorem product_budget {α : Type*} [DecidableEq α] (U J : Finset α) (hJ : J⊆U)
    (δ γ : α→ℝ) {W ε : ℝ} (he : 0≤ε) (he' : ε≤1/2)
    (hδ : ∀ a∈J, 0≤δ a) (hγ : ∀ a∈J, 0≤γ a)
    (hε : ∀ a∈J, (J.card:ℝ)*δ a ≤ ε)
    (hM : ∀ a∈J, (J.card:ℝ)*Real.exp W*γ a ≤ ε) :
    1-ε ≤ (∏ a∈U, if a∈J then (1-δ a) else 1) ∧
    (∏ a∈U, if a∈J then (1+δ a) else 1) ≤ 1+2*ε ∧
    Real.exp W*(∏ a∈U, if a∈J then (1+δ a) else 1)*(∑ a∈J,γ a) ≤ 2*ε := by
  classical
  rw [prod_ite_mem, prod_ite_mem, inter_eq_right.mpr hJ]
  have hsδ := sum_budget J he δ hε
  have hsγ : Real.exp W * (∑ a∈J,γ a) ≤ ε := by
    rw [mul_sum]; exact sum_budget J he _ (fun a ha => by simpa only [← mul_assoc] using hM a ha)
  have hε1 : ε<1 := by linarith
  have hup : (∏ a∈J, (1+δ a)) ≤ 1+2*ε := calc
    (∏ a∈J, (1+δ a)) ≤ ∏ a∈J, Real.exp (δ a) :=
      prod_le_prod (fun i hi => by linarith [hδ i hi]) (fun i _ => by linarith [Real.add_one_le_exp (δ i)])
    _ = Real.exp (∑ a∈J,δ a) := (Real.exp_sum ..).symm
    _ ≤ Real.exp ε := Real.exp_le_exp.mpr hsδ
    _ ≤ 1/(1-ε) := Real.exp_bound_div_one_sub_of_interval he hε1
    _ ≤ 1+2*ε := by
      apply (div_le_iff₀ (sub_pos.mpr hε1)).2
      nlinarith [mul_nonneg he (show 0≤1-2*ε by linarith)]
  refine ⟨(sub_le_sub_left hsδ 1).trans (lower_product J δ hδ fun a ha =>
    (single_le_sum hδ ha).trans (hsδ.trans hε1.le)),hup,?_⟩
  have hh := mul_le_mul hup hsγ (mul_nonneg (Real.exp_pos _).le (sum_nonneg hγ)) (by linarith)
  rw [mul_comm (Real.exp W),mul_assoc]
  exact hh.trans (by nlinarith [mul_nonneg he (show 0≤1-2*ε by linarith)])

end Erdos66.Stream.RowNorm
