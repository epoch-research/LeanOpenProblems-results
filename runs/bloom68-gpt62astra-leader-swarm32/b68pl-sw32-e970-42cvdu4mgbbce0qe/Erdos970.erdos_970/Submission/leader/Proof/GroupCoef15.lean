import Submission.Proof.Poly15

/-! Grouping additive-cost sieve coefficients by the whole multiset of rounded shelf costs.
The predecessor equality is realized by including a zero-mass first label at each shelf. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.CostPoly15
open Finset

noncomputable def key (r : ℕ → ℕ) (S : Finset ℕ) : List ℕ := (S.val.map r).sort (·≥·)
private lemma key_nil (r : ℕ → ℕ) (S : Finset ℕ) : key r S = [] ↔ S=∅ := by
  constructor
  · intro h
    have hh := congrArg List.length h
    simp [key,Multiset.length_sort] at hh
    exact hh
  · rintro rfl; simp [key]
private theorem key_head (r : ℕ → ℕ) (hr : Monotone r) {n} {S : Finset ℕ}
    (hS : S⊆range (n+1)) (hn : n∈S) : key r S = r n :: key r (S.erase n) := by
  have hnv : n∉S.erase n := notMem_erase n S
  have hs : S.val = n ::ₘ (S.erase n).val := by
    conv_lhs => rw [← insert_erase hn]
    rw [Finset.insert_val_of_notMem hnv]
  rw [key,hs,Multiset.map_cons,Multiset.sort_cons]
  · rfl
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ha
  have hh := (mem_range.mp (hS (mem_of_mem_erase hi)))
  exact hr (by omega)

/-- Signed decision program along selected prices only (the first argument is
the highest price test still open). Thus it does not see identities inside a bin. -/
def grade (s : ℕ) (k : ℕ) (t : ℕ) (up : Bool) : List ℕ → ℤ
| [] => if k=0 ∨ t<s then (if up then 1 else 0) else 1
| a::l => if k=0 ∨ t<s then 0 else -(grade a (k-1) (t-a) (!up) l)

private theorem grade_stop (s k t : ℕ) (up : Bool) (l : List ℕ) (h : k=0 ∨ t<s) :
    grade s k t up l = if l=[] ∧ up=true then 1 else 0 := by cases l <;> simp [grade,h]

private theorem grade_open (s v k t : ℕ) (up : Bool) (l : List ℕ) (hk : 0<k) (h1 : s≤t) (h2 : v≤t) :
    grade s k t up l = grade v k t up l := by cases l <;> simp [grade,not_lt.mpr h1,not_lt.mpr h2,hk.ne']

/-- Monomials made only of true (non-sentinel) primes are constant on whole
bin-multiplicity classes, even at an exact boundary or a hard depth cutoff. -/
theorem coef_grouped (r : ℕ → ℕ) (hr : Monotone r) {n : ℕ} (hpos : 0<n) (k t : ℕ) (up : Bool) {S : Finset ℕ}
    (hS : S⊆range n) (hpred : ∀ i∈S, 0 < i ∧ r (i-1)=r i) :
    coef (fun i ↦ (r i:ℝ)) n k (t:ℝ) up S = grade (r (n-1)) k t up (key r S) := by
  induction n generalizing k t up S with
  | zero => omega
  | succ n ih =>
    simp only [Nat.add_sub_cancel]
    by_cases h : k=0 ∨ t<r n
    · have h' : k=0 ∨ (t:ℝ)<r n := by exact_mod_cast h
      rw [coef,if_pos h',grade_stop _ _ _ _ _ h]; simp only [key_nil]
    have h' : ¬(k=0 ∨ (t:ℝ)<r n) := by exact_mod_cast h
    rw [coef,if_neg h']
    by_cases hn : n∈S
    · have hd := hpred n hn
      rw [if_pos hn,key_head r hr hS hn,grade,if_neg h, ←hd.2]
      have ht : r (n-1) ≤ t := by rw [hd.2]; omega
      rw [←Nat.cast_sub ht]
      congr 1
      apply ih hd.1
      · intro i hi; have hlt := mem_range.mp (hS (mem_of_mem_erase hi)); have hne := (mem_erase.mp hi).1
        exact mem_range.mpr (by omega)
      · intro i hi; exact hpred i (mem_of_mem_erase hi)
    · rw [if_neg hn]
      by_cases nh : n=0
      · subst n
        have hs : S=∅ := by
          apply eq_empty_iff_forall_notMem.mpr; intro x hx
          have hlt := mem_range.mp (hS hx)
          have hval : x=0 := by omega
          exact hn (hval ▸ hx)
        simp [hs,coef,key,grade,h]
      have hs : S ⊆ range n := by
        intro i hi; have hlt := mem_range.mp (hS hi)
        apply mem_range.mpr
        by_contra hh
        have eq : i=n := by omega
        exact hn (eq ▸ hi)
      rw [ih (by omega) k t up hs hpred]
      exact grade_open _ _ _ _ _ _ (by omega) (le_trans (hr (Nat.sub_le _ _)) (by omega : r n ≤t)) (by omega)

@[simp] theorem key_length (r : ℕ → ℕ) (S : Finset ℕ) : (key r S).length = S.card := by simp [key,Multiset.length_sort]
@[simp] theorem key_sum (r : ℕ → ℕ) (S : Finset ℕ) : (key r S).sum = ∑ i∈S,r i := by
  rw [← Multiset.sum_coe,key,Multiset.sort_eq,sum_eq_multiset_sum]

/-- Each grouped coefficient has absolute value at most one, regardless of the actual labels. -/
theorem grade_abs (s k t : ℕ) (up : Bool) (l : List ℕ) : |grade s k t up l| ≤ 1 := by
  induction l generalizing s k t up with
  | nil => cases up <;> simp [grade]; split_ifs <;> norm_num
  | cons a l ih => rw [grade]; split_ifs <;> simp [ih]

/-- The tested profiles and the *actual* elementary symmetric histogram. The latter
sums all distinct subsets with the requested (decreasingly sorted) list of labels. -/
noncomputable def tests (r : ℕ → ℕ) (P : Finset ℕ) (k t : ℕ) :=
  (P.powerset.image (key r)).filter fun l ↦ l.length ≤ k ∧ l.sum ≤ t
noncomputable def hist (r : ℕ → ℕ) (P : Finset ℕ) (x : ℕ → ℝ) (l : List ℕ) :=
  ∑ S∈P.powerset with key r S=l, ∏ i∈S,x i

/-- Exact sparse expansion by profiles. Dummy labels with x=0 are permitted in the
polynomial/range but are never used by `hist`. -/
theorem group_expand (r : ℕ → ℕ) (hr : Monotone r) {n : ℕ} (hn : 0<n) (P : Finset ℕ) (hP : P⊆range n)
    (hpred : ∀ i∈P, 0 < i ∧ r (i-1) = r i) (x : ℕ→ℝ) (hd : ∀ i<n, i∉P → x i=0) (k t : ℕ) (up : Bool) :
    eval (fun i ↦ (r i:ℝ)) x n k (t:ℝ) up =
      ∑ l∈tests r P k t,(grade (r (n-1)) k t up l : ℝ)*hist r P x l := by
  classical
  let c := fun S ↦ coef (fun i ↦ (r i:ℝ)) n k (t:ℝ) up S
  let F := fun S ↦ (c S : ℝ)*(∏ i∈S,x i)
  have hc {S : Finset ℕ} (hS : S∈P.powerset) : c S = grade (r (n-1)) k t up (key r S) := by
    apply coef_grouped r hr hn k t up ((mem_powerset.mp hS).trans hP) (fun i hi ↦ hpred i ((mem_powerset.mp hS) hi))
  calc
    _ = ∑ S∈(range n).powerset,F S := expansion _ x n k _ up
    _ = ∑ S∈P.powerset,F S := by
      symm; apply sum_subset (powerset_mono.mpr hP)
      intro S hS hnP
      obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp (fun e => hnP (mem_powerset.mpr e))
      simp [F,prod_eq_zero hi (hd i (mem_range.mp (mem_powerset.mp hS hi)) hni)]
    _ = ∑ S∈P.powerset with key r S∈tests r P k t,F S := by
      symm; apply sum_subset (filter_subset _ _)
      intro S hS hnB
      by_cases he : c S=0
      · simp [F,he]
      exfalso; apply hnB
      obtain ⟨_,ha,hb,_⟩ := valid_coef (fun i ↦ (r i:ℝ)) n k (t:ℝ) (by positivity) up he
      exact mem_filter.mpr ⟨hS,mem_filter.mpr ⟨mem_image_of_mem _ hS,by simpa using ha, by simpa using (show ∑ i∈S,r i≤t by exact_mod_cast hb)⟩⟩
    _ = ∑ l∈tests r P k t, ∑ S∈P.powerset with key r S=l,F S := (sum_fiberwise_eq_sum_filter _ _ _ _).symm
    _ = _ := by
      apply sum_congr rfl; intro l hl; rw [hist,mul_sum]; apply sum_congr rfl; intro S hS
      dsimp only [F]; rw [hc (mem_filter.mp hS).1,(mem_filter.mp hS).2]

/-- Total empirical profile, for arbitrary finite rows (after small-core testing) and slot weights. -/
noncomputable def total {α : Type*} (I : Finset α) (v : α→ℝ) (x : α→ℕ→ℝ)
    (r : ℕ→ℕ) (P : Finset ℕ) (l : List ℕ) := ∑ j∈I,v j*hist r P (x j) l

@[simp] theorem hist_nil (r : ℕ→ℕ) (P : Finset ℕ) (x : ℕ→ℝ) : hist r P x []=1 := by
  have h : P.powerset.filter (fun S ↦ key r S=[]) = {∅} := by ext S; simp [key_nil]; rintro rfl; exact empty_subset _
  simp [hist,h]

/-- Tested grouped errors only. No separate approximation for individual prime tuples. -/
noncomputable def profileError {α : Type*} (I : Finset α) (v : α→ℝ) (x : α→ℕ→ℝ)
    (r : ℕ→ℕ) (P : Finset ℕ) (g : ℕ→ℝ) (k t : ℕ) :=
  ∑ l∈(tests r P k t).erase [], |total I v x r P l - (∑j∈I,v j)*hist r P g l|

private theorem eval_diff {α : Type*} (I : Finset α) (v : α→ℝ) (x : α→ℕ→ℝ)
    (r : ℕ → ℕ) (hr : Monotone r) {n : ℕ} (hn : 0<n) (P : Finset ℕ) (hP : P⊆range n)
    (hpred : ∀ i∈P, 0 < i ∧ r (i-1)=r i) (hx : ∀ j∈I, ∀ i<n, i∉P → x j i=0)
    (g : ℕ→ℝ) (hg : ∀ i<n, i∉P → g i=0) (k t : ℕ) (up : Bool) :
    |(∑ j∈I,v j*eval (fun i ↦ (r i:ℝ)) (x j) n k (t:ℝ) up) -
      (∑ j∈I,v j)*eval (fun i ↦ (r i:ℝ)) g n k (t:ℝ) up| ≤ profileError I v x r P g k t := by
  classical
  let c := fun l ↦ (grade (r (n-1)) k t up l : ℝ)
  let d := fun l ↦ total I v x r P l - (∑j∈I,v j)*hist r P g l
  have h1 : (∑ j∈I,v j*eval (fun i ↦ (r i:ℝ)) (x j) n k (t:ℝ) up) =
      ∑ l∈tests r P k t,c l*total I v x r P l := by
    simp only [total,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j hj
    rw [group_expand r hr hn P hP hpred _ (hx j hj),mul_sum]
    apply sum_congr rfl; intro l hl; simp only [c]; ring
  have h2 : (∑j∈I,v j)*eval (fun i ↦ (r i:ℝ)) g n k (t:ℝ) up =
      ∑ l∈tests r P k t,c l*((∑j∈I,v j)*hist r P g l) := by
    rw [group_expand r hr hn P hP hpred g hg,mul_sum]; apply sum_congr rfl; intro l hl; dsimp [c]; ring
  rw [h1,h2,←sum_sub_distrib]; simp only [← mul_sub]
  change |∑ l∈tests r P k t,c l*d l| ≤ _
  have hz : d [] = 0 := by simp [d,total]
  have her : (∑ l∈(tests r P k t).erase [],c l*d l) = ∑ l∈tests r P k t,c l*d l := by
    apply sum_subset (erase_subset _ _); intro l hl hnL; by_contra hv
    apply hnL; apply mem_erase.mpr; refine ⟨?_,hl⟩; rintro rfl; simp [hz] at hv
  rw [←her]; apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro l _hl; rw [abs_mul]
  have h : |c l|≤1 := by dsimp [c]; exact_mod_cast grade_abs (r (n-1)) k t up l
  exact mul_le_of_le_one_left (abs_nonneg _) h

/-- From all *grouped* cost-admissible moments to the true survivor count. Test cost
is additive and the number of possible profiles stays bounded as the prime family grows.
The model weights `g` are arbitrary, not necessarily all reciprocal primes. -/
theorem row_error {α : Type*} (I : Finset α) (v : α→ℝ) (hv : ∀ j∈I, 0≤v j)
    (x : α→ℕ→ℝ) (hprob : ∀ j∈I, ∀ i, 0≤x j i ∧ x j i≤1)
    (r : ℕ→ℕ) (hr : Monotone r) {n : ℕ} (hn : 0<n) (P : Finset ℕ) (hP : P⊆range n)
    (hpred : ∀ i∈P, 0 < i ∧ r (i-1)=r i) (hx : ∀ j∈I, ∀ i<n, i∉P → x j i=0)
    (g : ℕ→ℝ) (hgprob : ∀ i, 0≤g i ∧ g i≤1) (hg : ∀ i<n, i∉P → g i=0) (t : ℕ) :
    |(∑ j∈I,v j * ∏ i∈range n,(1-x j i)) - (∑ j∈I,v j) * ∏ i∈range n,(1-g i)| ≤
      (∑ j∈I,v j)*W r g n t + profileError I v x r P g n t := by
  let ω := fun i ↦ (r i:ℝ)
  have hm := sandwich ω g hgprob n n (t:ℝ)
  have hu (up : Bool) := abs_le.mp (eval_diff I v x r hr hn P hP hpred hx g hg n t up)
  have h0 : 0≤∑ j∈I,v j := sum_nonneg hv
  have hlo := mul_le_mul_of_nonneg_left hm.1 h0
  have hhi := mul_le_mul_of_nonneg_left hm.2 h0
  have ha : (∑j∈I,v j*eval ω (x j) n n t false) ≤ ∑ j∈I,v j * ∏ i∈range n, (1-x j i) := by
    apply sum_le_sum; intro j hj; exact mul_le_mul_of_nonneg_left (sandwich ω _ (hprob j hj) n n t).1 (hv j hj)
  have hb : (∑j∈I,v j * ∏ i∈range n, (1-x j i)) ≤ ∑j∈I,v j*eval ω (x j) n n t true := by
    apply sum_le_sum; intro j hj; exact mul_le_mul_of_nonneg_left (sandwich ω _ (hprob j hj) n n t).2 (hv j hj)
  rw [W,width,mul_sub]; apply abs_le.mpr
  constructor
  · dsimp only [ω] at *; linarith only [ha,hhi,(hu false).1]
  · dsimp only [ω] at *; linarith only [hb,hlo,(hu true).2]

/-- A finite bank fixed before the number of primes is known. We only use this coarse
size for the per-test tolerances, not for weighting the sieve main term. -/
def words (B : ℕ) : ℕ → Finset (List ℕ)
| 0 => {[]}
| m+1 => insert [] ((Icc 1 B).biUnion fun a ↦ (words B m).image (a :: ·))

theorem mem_words {B m : ℕ} {l : List ℕ} (hm : l.length ≤ m) (hb : ∀ a∈l, a∈Icc 1 B) : l∈words B m := by
  induction m generalizing l with
  | zero => have hn : l=[] := List.length_eq_zero_iff.mp (by omega); simp [hn,words]
  | succ m ih => cases l with
    | nil => simp [words]
    | cons a l =>
      have hm' : l.length ≤ m := by simpa using hm
      apply mem_insert_of_mem; apply mem_biUnion.mpr
      exact ⟨a,hb _ List.mem_cons_self,mem_image_of_mem (a :: ·) (ih hm' (fun x hx ↦ hb x (List.mem_cons_of_mem _ hx)))⟩

theorem tests_subset (r : ℕ→ℕ) (P : Finset ℕ) (hp : ∀ i∈P, 0<r i) {k t T : ℕ} (hT : t≤T) :
    tests r P k t ⊆ words T T := by
  intro l h
  obtain ⟨hw,_,hs⟩ := mem_filter.mp h
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hw
  have hl (a) (ha : a∈key r S) : 1≤a := by
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort (·≥·)).mp ha)
    exact hp i ((mem_powerset.mp hS) hi)
  apply mem_words ((List.length_le_sum_of_one_le _ hl).trans (hs.trans hT))
  intro a ha; exact mem_Icc.mpr ⟨hl a ha,(List.le_sum_of_mem ha).trans (hs.trans hT)⟩

/-- An actual row anomaly above its own certified width price exhibits one nonempty,
additive-cost-admissible *group* with macroscopic discrepancy (no dependence of the
witness threshold on the number of primes or the cardinality of the row). -/
theorem row_or_pattern {α : Type*} (I : Finset α) (v : α→ℝ) (hv : ∀ j∈I, 0≤v j)
    (x : α→ℕ→ℝ) (hprob : ∀ j∈I, ∀ i, 0≤x j i ∧ x j i≤1)
    (r : ℕ→ℕ) (hr : Monotone r) {n : ℕ} (hn : 0<n) (P : Finset ℕ) (hP : P⊆range n)
    (hpred : ∀ i∈P, 0 < i ∧ r (i-1)=r i) (hp : ∀ i∈P, 0<r i) (hx : ∀ j∈I, ∀ i<n, i∉P → x j i=0)
    (g : ℕ→ℝ) (hgprob : ∀ i, 0≤g i ∧ g i≤1) (hg : ∀ i<n, i∉P → g i=0)
    (t T : ℕ) (hT : t≤T) (ε : ℝ) (he : 0≤ε)
    (hbad : (∑ j∈I,v j)*W r g n t + (words T T).card * ε <
      |(∑ j∈I,v j * ∏ i∈range n,(1-x j i)) - (∑ j∈I,v j) * ∏ i∈range n,(1-g i)|) :
    ∃ l∈words T T, l≠[] ∧ l.sum≤t ∧
      ε < |total I v x r P l - (∑j∈I,v j)*hist r P g l| := by
  have hw := row_error I v hv x hprob r hr hn P hP hpred hx g hgprob hg t
  have hcard : ((tests r P n t).erase []).card ≤ (words T T).card :=
    card_le_card ((erase_subset _ _).trans (tests_subset r P hp hT))
  have hg := mul_le_mul_of_nonneg_right (show (((tests r P n t).erase []).card:ℝ) ≤ (words T T).card by exact_mod_cast hcard) he
  have hs : (∑ _l∈(tests r P n t).erase [], ε) < profileError I v x r P g n t := by
    rw [sum_const,nsmul_eq_mul]; linarith
  obtain ⟨l,hl,he⟩ := exists_lt_of_sum_lt hs
  obtain ⟨hn,hh⟩ := mem_erase.mp hl
  exact ⟨l,tests_subset r P hp hT hh,hn,(mem_filter.mp hh).2.2,he⟩

/-- Independent fallback for short rows: the half-width price needs no medium-shelf
moments at all if the survival density is close to one half. -/
theorem trivial_price {α : Type*} (I : Finset α) (v : α→ℝ) (hv : ∀ j∈I, 0≤v j)
    (x : α→ℕ→ℝ) (hprob : ∀ j∈I, ∀ i, 0≤x j i ∧ x j i≤1)
    (n : ℕ) (q : ℝ) :
    |(∑ j∈I,v j * ∏ i∈range n,(1-x j i)) - (∑ j∈I,v j) * q| ≤ (∑ j∈I,v j)*max q (1-q) := by
  have h0 : 0≤∑ j∈I,v j := sum_nonneg hv
  have h1 : 0≤∑ j∈I,v j * ∏ i∈range n,(1-x j i) := by
    apply sum_nonneg; intro j hj; exact mul_nonneg (hv j hj) (prod_nonneg fun i _ ↦ sub_nonneg.mpr (hprob j hj i).2)
  have h2 : (∑ j∈I,v j * ∏ i∈range n,(1-x j i)) ≤ ∑ j∈I,v j := by
    apply sum_le_sum; intro j hj; apply mul_le_of_le_one_right (hv j hj)
    exact prod_le_one (fun i _ ↦ sub_nonneg.mpr (hprob j hj i).2) (fun i _ ↦ sub_le_self _ (hprob j hj i).1)
  apply abs_le.mpr; constructor
  · linarith [mul_le_mul_of_nonneg_left (le_max_left q (1-q)) h0]
  · linarith [mul_le_mul_of_nonneg_left (le_max_right q (1-q)) h0]

#print axioms group_expand
#print axioms row_error
#print axioms row_or_pattern
#print axioms trivial_price
end Erdos970.CostPoly15
