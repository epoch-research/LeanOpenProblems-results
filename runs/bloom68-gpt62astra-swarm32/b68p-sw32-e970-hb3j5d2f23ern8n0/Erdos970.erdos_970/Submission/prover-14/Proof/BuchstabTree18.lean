import FormalConjecturesUtil

/-! # Exact truncation of ordered Buchstab expansion

No primality is required for the finite tree identity. A prefix consists of
the chosen largest indices; each child adjoins a new, strictly smaller index.
`support` may be truncated at any prefix, and `frontier` stores the exact
unexpanded sifted values, including their signs.
-/
namespace BuchstabTree18
open Finset

abbrev Node := Finset ℕ

def below (P T : Node) : Node := P.filter (fun q => ∀ p ∈ T, q < p)

def kids (P T : Node) : Finset Node := (below P T).image (fun q => insert q T)

def parent (T : Node) : Node := if h : T.Nonempty then T.erase (T.min' h) else ∅

lemma below_notMem {P T : Node} {p} (h : p ∈ below P T) : p ∉ T :=
  fun hp => lt_irrefl _ ((mem_filter.mp h).2 _ hp)

lemma parent_kid {P T U : Node} (hk : U ∈ kids P T) : parent U = T := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
  have hm : (insert p T).min' (insert_nonempty ..) = p := by
    apply le_antisymm ((insert p T).min'_le _ (mem_insert_self ..))
    rcases mem_insert.mp ((insert p T).min'_mem (insert_nonempty ..)) with h|h
    · exact h.ge
    · exact ((mem_filter.mp hp).2 _ h).le
  simp only [parent,dif_pos (insert_nonempty ..),hm,erase_insert (below_notMem hp)]

lemma empty_not_kid (P T : Node) : (∅ : Node) ∉ kids P T := by
  rintro h
  obtain ⟨p,_,hp⟩ := mem_image.mp h
  exact (insert_nonempty p T).ne_empty hp

/-- Support on a prefix-closed rooted tree. This local condition is exactly
what is needed for cancellation of the inner frontier terms. -/
structure Closed (P : Node) (A : Finset Node) : Prop where
  root : ∅ ∈ A
  branch : ∀ T ∈ A, T.Nonempty → ∃ U ∈ A, T ∈ kids P U

def frontier (P : Node) (A : Finset Node) := A.biUnion (kids P) \ A

lemma sign_kid {P T U : Node} (h : U ∈ kids P T) :
    (-1 : ℝ)^U.card = -(-1 : ℝ)^T.card := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  rw [card_insert_of_notMem (below_notMem hp),pow_succ,mul_neg_one]

/-- Pure telescoping identity. `C` is the unsifted count, `F` a count
where all the indices smaller than the prefix have also been sifted. -/
theorem signed_cancellation {P : Node} {A : Finset Node} (hA : Closed P A)
    (C F : Node → ℝ) (split : ∀ T ∈ A, C T = F T + ∑ U ∈ kids P T, F U) :
    F ∅ = (∑ T ∈ A, (-1 : ℝ)^T.card * C T) +
      ∑ U ∈ frontier P A, (-1 : ℝ)^U.card * F U := by
  let B := A.biUnion (kids P)
  let g := fun U : Node => (-1 : ℝ)^U.card * F U
  have hsum : (∑ T ∈ A, (-1 : ℝ)^T.card * C T) = (∑ T ∈ A, g T) - ∑ U ∈ B, g U := by
    calc
      _ = ∑ T ∈ A, (g T - ∑ U ∈ kids P T, g U) := by
        apply sum_congr rfl; intro T hT
        rw [split T hT, mul_add,mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
        apply congrArg (g T + ·); apply sum_congr rfl; intro U hU
        dsimp [g]; rw [sign_kid hU]; ring
      _ = _ := by
        rw [sum_sub_distrib,sum_biUnion]
        exact fun T _ U _ hne => disjoint_left.mpr fun V h1 h2 => hne ((parent_kid h1).symm.trans (parent_kid h2))
  have hre : A.erase ∅ ⊆ B := by
    intro T hT
    obtain ⟨U,hU,hTU⟩ := hA.branch T (mem_erase.mp hT).2 (nonempty_iff_ne_empty.mpr (mem_erase.mp hT).1)
    exact mem_biUnion.mpr ⟨U,hU,hTU⟩
  have hnot : (∅ : Node) ∉ B := by
    intro h
    obtain ⟨T,_,hT⟩ := mem_biUnion.mp h
    exact empty_not_kid P T hT
  have hfront : B \ A.erase ∅ = frontier P A := by
    ext T; by_cases h : T = ∅
    · subst T; simp [B,frontier] at hnot ⊢; tauto
    · simp [frontier,B,h]
  rw [hsum,← hfront]
  change F ∅ = (∑ T ∈ A, g T) - (∑ U ∈ B, g U) + ∑ U ∈ B \ A.erase ∅, g U
  have h0 : g ∅ = F ∅ := by simp [g]
  linarith only [sum_sdiff (f := g) hre,sum_erase_add A g hA.root,h0]

/-- Sifted hit indicator of one boundary cell in the tree. -/
noncomputable def remaining (P hits T : Node) : ℝ :=
  if T ⊆ hits ∧ Disjoint (below P T) hits then 1 else 0

lemma below_kid {P T : Node} {q p : ℕ} (hq : q ∈ below P T) :
    p ∈ below P (insert q T) ↔ p ∈ below P T ∧ p < q := by
  simp only [below,mem_filter,forall_mem_insert] at *
  tauto

lemma remaining_split (P hits T : Node) :
    (if T ⊆ hits then (1:ℝ) else 0) = remaining P hits T + ∑ U ∈ kids P T, remaining P hits U := by
  classical
  rw [kids, sum_image]
  swap
  · intro i hi j hj he
    change insert i T = insert j T at he
    have hmem : i ∈ insert j T := he ▸ mem_insert_self i T
    exact mem_insert.mp hmem |>.resolve_right (below_notMem hi)
  by_cases ht : T ⊆ hits
  · rw [if_pos ht]
    let S := (below P T) ∩ hits
    by_cases hS : S.Nonempty
    · let m := S.min' hS
      have hm := S.min'_mem hS
      have hb : m ∈ below P T := (mem_inter.mp hm).1
      have hh : m ∈ hits := (mem_inter.mp hm).2
      have hdis : ¬ Disjoint (below P T) hits := fun h => disjoint_left.mp h hb hh
      have hmin : ∀ p ∈ S, m ≤ p := fun p hp => S.min'_le p hp
      rw [sum_eq_single m]
      · have hw : Disjoint (below P (insert m T)) hits := disjoint_left.mpr (fun q hq hh =>
          (not_lt.mpr (hmin q (mem_inter.mpr ⟨((below_kid hb).mp hq).1,hh⟩))) ((below_kid hb).mp hq).2)
        simp [remaining,ht,Finset.insert_subset_iff,hh,hw,hdis]
      · intro b hbb hne; by_cases bh : b ∈ hits
        · have hmb : m < b := lt_of_le_of_ne (hmin b (mem_inter.mpr ⟨hbb,bh⟩)) hne.symm
          have hdis' : ¬ Disjoint (below P (insert b T)) hits := fun hd =>
            disjoint_left.mp hd ((below_kid hbb).mpr ⟨hb,hmb⟩) hh
          simp [remaining,hdis']
        · simp [remaining,Finset.insert_subset_iff,bh]
      · simp [hb]
    · have hdis : Disjoint (below P T) hits := disjoint_left.mpr (fun q hq hh => hS ⟨q,mem_inter.mpr ⟨hq,hh⟩⟩)
      have hz : ∀ q ∈ below P T, remaining P hits (insert q T) = 0 := fun q hq => by
        have : q ∉ hits := disjoint_left.mp hdis hq
        simp [remaining,Finset.insert_subset_iff,this]
      rw [sum_eq_zero hz]; simp [remaining,ht,hdis]
  · have hz : ∀ q ∈ below P T, remaining P hits (insert q T) = 0 := fun q _ => by
      simp [remaining,Finset.insert_subset_iff,ht]
    rw [sum_eq_zero hz]; simp [remaining,ht]

/-- Exact Rosser identity for any prime-indexed hit pattern and any cut support. -/
theorem exact_tree {P : Node} {A : Finset Node} (hA : Closed P A) (hits : Node) :
    (if Disjoint P hits then (1:ℝ) else 0) =
    (∑ T ∈ A, (-1 : ℝ)^T.card * (if T ⊆ hits then (1:ℝ) else 0)) +
      ∑ U ∈ frontier P A, (-1 : ℝ)^U.card * remaining P hits U := by
  simpa [remaining,below] using signed_cancellation hA _ (remaining P hits)
    (fun T _ => remaining_split P hits T)


/-- One retained test for every nonempty prefix. The minimum index of that
prefix is supplied as the second argument. -/
def Passes (test : Node → ℕ → Prop) (T : Node) : Prop :=
  ∀ q ∈ T, test (T.filter (q ≤ ·)) q

noncomputable def support (P : Node) (test : Node → ℕ → Prop) : Finset Node := by
  classical exact P.powerset.filter (Passes test)

@[simp] lemma mem_support {P : Node} {test : Node → ℕ → Prop} {T : Node} :
    T ∈ support P test ↔ T ⊆ P ∧ Passes test T := by
  classical
  simp [support]

/-- A child inherits every old prefix test and introduces exactly the test at itself. -/
lemma passes_insert {P T : Node} {test : Node → ℕ → Prop} {q : ℕ} (hq : q ∈ below P T) :
    Passes test (insert q T) ↔ Passes test T ∧ test (insert q T) q := by
  have filt (p) (hp : p ∈ T) : (insert q T).filter (p ≤ ·) = T.filter (p ≤ ·) := by
    rw [filter_insert,if_neg ((mem_filter.mp hq).2 _ hp).not_ge]
  have self : (insert q T).filter (q ≤ ·) = insert q T := by
    refine filter_true_of_mem fun b hb => ?_
    rcases mem_insert.mp hb with he | ht
    · simp [he]
    · exact ((mem_filter.mp hq).2 _ ht).le
  constructor
  · intro h
    exact ⟨fun p hp => filt p hp ▸ h p (mem_insert_of_mem hp),self ▸ h q (mem_insert_self ..)⟩
  · rintro ⟨hT,hq'⟩ b hb
    rcases mem_insert.mp hb with rfl | ht
    · rwa [self]
    · simpa only [filt _ ht] using hT b ht

lemma support_closed (P : Node) (test : Node → ℕ → Prop) : Closed P (support P test) := by
  constructor
  · exact mem_support.mpr ⟨empty_subset _,by simp [Passes]⟩
  · intro U hU hn
    let q := U.min' hn
    let T := U.erase q
    have hq : q ∈ U := U.min'_mem hn
    have hTP : T ⊆ P := (erase_subset ..).trans (mem_support.mp hU).1
    have hb : q ∈ below P T := mem_filter.mpr ⟨(mem_support.mp hU).1 hq,fun p hp =>
      lt_of_le_of_ne (U.min'_le _ (mem_erase.mp hp).2) (mem_erase.mp hp).1.symm⟩
    have he : insert q T = U := insert_erase hq
    refine ⟨T, mem_support.mpr ⟨hTP,?hpass⟩,mem_image.mpr ⟨q,hb,he⟩⟩
    exact ((passes_insert (test := test) hb).mp (he ▸ (mem_support.mp hU).2)).1

/-- Failed child iff the child test fails; hence even cut tests give only positive frontier weights. -/
theorem mem_frontier_support {P T : Node} {test : Node → ℕ → Prop} :
    T ∈ frontier P (support P test) ↔ ∃ U ∈ support P test, ∃ q ∈ below P U,
        insert q U = T ∧ ¬ test T q := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    obtain ⟨U,hU,hkid⟩ := mem_biUnion.mp ha
    obtain ⟨q,hq,ht⟩ := mem_image.mp hkid
    subst T
    refine ⟨U,hU,q,hq,rfl,fun hpass => hb (mem_support.mpr ⟨?_,(passes_insert hq).mpr ⟨(mem_support.mp hU).2,hpass⟩⟩)⟩
    exact insert_subset (mem_filter.mp hq).1 (mem_support.mp hU).1
  · rintro ⟨U,hU,q,hq,rfl,hfalse⟩
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨U,hU,mem_image.mpr ⟨q,hq,rfl⟩⟩,
      fun h => hfalse ((passes_insert hq).mp (mem_support.mp h).2).2⟩

def modulus (T : Node) : ℕ := ∏ q ∈ T, q

/-- Ordinary unsmoothed lower Rosser weights: retain odd nodes unconditionally,
and retain an even node of modulus d and least prime q iff d q² ≤ D. -/
def lowerTest (D : ℕ) (T : Node) (q : ℕ) : Prop := Odd T.card ∨ modulus T * q^2 ≤ D

lemma even_frontier {P T : Node} {D : ℕ} (h : T ∈ frontier P (support P (lowerTest D))) :
    Even T.card ∧ D < modulus T * (T.min' <| by
      obtain ⟨U,_,q,_,ht,_⟩ := mem_frontier_support.mp h
      exact ht ▸ insert_nonempty q U) ^2 := by
  obtain ⟨U,_,q,hq,rfl,hfail⟩ := mem_frontier_support.mp h
  have hu := not_or.mp hfail
  refine ⟨Nat.not_odd_iff_even.mp hu.1,?_⟩
  have heq : (insert q U).min' (insert_nonempty ..) = q := by
    apply le_antisymm ((insert q U).min'_le _ (mem_insert_self ..))
    rcases mem_insert.mp ((insert q U).min'_mem (insert_nonempty ..)) with h | h
    · exact h.ge
    · exact ((mem_filter.mp hq).2 _ h).le
  rw [heq]; exact not_le.mp hu.2

/-- Pointwise lower identity; no estimates or prime distribution input. -/
theorem rosser_defect (P hits : Node) (D : ℕ) :
    (if Disjoint P hits then (1:ℝ) else 0) =
    (∑ T ∈ support P (lowerTest D), (-1:ℝ)^T.card * (if T ⊆ hits then (1:ℝ) else 0)) +
      ∑ T ∈ frontier P (support P (lowerTest D)), remaining P hits T := by
  rw [exact_tree (support_closed P (lowerTest D)) hits]
  congr 1
  apply sum_congr rfl; intro T hT
  rw [(even_frontier hT).1.neg_one_pow,one_mul]


lemma nonempty_frontier {P T : Node} {A : Finset Node} (h : T ∈ frontier P A) : T.Nonempty := by
  obtain ⟨U,_,hU⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
  obtain ⟨q,_,rfl⟩ := mem_image.mp hU
  exact insert_nonempty ..

lemma subset_of_frontier {P T : Node} {test : Node → ℕ → Prop} (h : T ∈ frontier P (support P test)) :
    T ⊆ P := by
  obtain ⟨U,hU,q,hq,rfl,_⟩ := mem_frontier_support.mp h
  exact insert_subset (mem_filter.mp hq).1 (mem_support.mp hU).1

lemma remaining_self (P T : Node) : remaining P T T = 1 := by
  have dis : Disjoint (below P T) T := disjoint_left.mpr fun _ hb => below_notMem hb
  simp [remaining,dis]

lemma remaining_nonneg (P H T : Node) : 0 ≤ remaining P H T := by
  unfold remaining; split <;> norm_num

open scoped ArithmeticFunction.Omega

lemma cardFactors_modulus {T : Node} (hp : ∀ p ∈ T, p.Prime) : Ω (modulus T) = T.card := by
  induction T using Finset.induction with
  | empty => simp [modulus]
  | @insert p U hq ih =>
    have hU (b : ℕ) (hb : b ∈ U) := hp b (mem_insert_of_mem hb)
    have hpr := hp p (mem_insert_self ..)
    simp only [modulus,prod_insert hq,card_insert_of_notMem hq]
    rw [ArithmeticFunction.cardFactors_mul hpr.ne_zero
      (Finset.prod_ne_zero_iff.mpr fun b hb => (hU b hb).ne_zero), ArithmeticFunction.cardFactors_apply_prime hpr]
    exact (congrArg (1 + ·) (ih hU)).trans (Nat.add_comm ..)

/-- On the even-parity comparator, a first-failed lower Rosser leaf can only
contribute when its own modulus is the sampled integer. Including repeated
prime factors in Ω is essential for this exact statement. -/
theorem even_model_leaf {P T : Node} {D : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hdown : ∀ q ∈ P, ∀ p < q, p.Prime → p ∈ P) (hst : T ∈ frontier P (support P (lowerTest D)))
    {x : ℕ} (hx : 0 < x) (hxD : x ≤ D) (hp : Even (Ω x)) :
    remaining P x.primeFactors T = (if x = modulus T then 1 else 0) := by
  classical
  have hsub := subset_of_frontier hst
  have hT p (hp : p ∈ T) := hP p (hsub hp)
  by_cases he : x = modulus T
  · rw [if_pos he,he,modulus,Nat.primeFactors_prod hT]
    exact remaining_self ..
  rw [if_neg he]
  unfold remaining; rw [if_neg]; rintro ⟨h₁,h₂⟩
  have heven := (even_frontier hst).1
  let q := T.min' (nonempty_frontier hst)
  have hq : q ∈ T := T.min'_mem _
  have cut : x < modulus T * q^2 := hxD.trans_lt (even_frontier hst).2
  have hd : 0 < modulus T := prod_pos fun p hp => (hT p hp).pos
  have hdiv : modulus T ∣ x := Finset.prod_primes_dvd x (fun p hp => (hT p hp).prime)
    (fun p hp => Nat.dvd_of_mem_primeFactors (h₁ hp))
  obtain ⟨r,hr⟩ := hdiv
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr; omega
  have hr1 : r ≠ 1 := by intro h; simp [h] at hr; exact he hr
  have hrlt : r < q^2 := by rwa [hr,Nat.mul_lt_mul_left hd] at cut
  have hcomp : ¬r.Prime := by
    intro hh
    rw [hr,ArithmeticFunction.cardFactors_mul hd.ne' hr0,cardFactors_modulus hT,
      ArithmeticFunction.cardFactors_apply_prime hh] at hp
    rcases heven with ⟨t,ht⟩; rcases hp with ⟨b,hb⟩; omega
  let b := r.minFac
  have hb : b.Prime := Nat.minFac_prime hr1
  have hbq : b < q := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h 2).trans (Nat.minFac_sq_le_self (by omega) hcomp))) hrlt
  have hbP := hdown q (hsub hq) b hbq hb
  have hbX : b ∣ x := hr ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd r) _
  exact disjoint_left.mp h₂ (mem_filter.mpr ⟨hbP,fun a ha => hbq.trans_le (T.min'_le a ha)⟩)
    (hb.mem_primeFactors hbX hx.ne')



/-- Apply the finite identity with an arbitrary measure on a finite sample
space (no positivity is needed for this equality). -/
theorem summed_tree {ι : Type*} {P : Node} {A : Finset Node} (hA : Closed P A)
    (I : Finset ι) (wt : ι → ℝ) (hit : ι → Node) :
    (∑ x ∈ I, wt x * (if Disjoint P (hit x) then (1:ℝ) else 0)) =
      (∑ T ∈ A, (-1:ℝ)^T.card * ∑ x ∈ I, wt x * (if T ⊆ hit x then (1:ℝ) else 0)) +
      ∑ U ∈ frontier P A, (-1:ℝ)^U.card * ∑ x ∈ I, wt x * remaining P (hit x) U := by
  simp_rw [exact_tree hA, mul_add, mul_sum]
  rw [sum_add_distrib]; congr 1 <;> rw [sum_comm] <;>
    apply sum_congr rfl <;> intro U hU <;> apply sum_congr rfl <;> intro x hx <;> ring

noncomputable def siftCount {ι : Type*} (P : Node) (I : Finset ι) (wt : ι → ℝ) (hit : ι → Node) : ℝ :=
  ∑ x ∈ I, wt x * (if Disjoint P (hit x) then 1 else 0)

noncomputable def testCount {ι : Type*} (T : Node) (I : Finset ι) (wt : ι → ℝ) (hit : ι → Node) : ℝ :=
  ∑ x ∈ I, wt x * (if T ⊆ hit x then 1 else 0)

noncomputable def rowCount {ι : Type*} (P T : Node) (I : Finset ι) (wt : ι → ℝ) (hit : ι → Node) : ℝ :=
  ∑ x ∈ I, wt x * remaining P (hit x) T

private theorem summed_tree_even {P : Node} {A : Finset Node} (hA : Closed P A)
    (hpar : ∀ T ∈ frontier P A, Even T.card) {ξ : Type*} (S : Finset ξ) (wS : ξ → ℝ) (hS : ξ → Node) :
      siftCount P S wS hS = (∑ T ∈ A, (-1:ℝ)^T.card * testCount T S wS hS) +
      ∑ T ∈ frontier P A, rowCount P T S wS hS := by
    rw [siftCount,summed_tree hA]; congr 1
    apply sum_congr rfl; intro U hU
    rw [(hpar _ hU).neg_one_pow,one_mul]; rfl

/-- Transfer from any comparison sequence, on any even-frontier pruning of
the tree. The error budget is the L1 discrepancy on retained monomials. -/
theorem frontier_transfer {ι κ : Type*} {P : Node} {A : Finset Node} (hA : Closed P A)
    (hpar : ∀ T ∈ frontier P A, Even T.card)
    (I : Finset ι) (J : Finset κ) (w : ι → ℝ) (v : κ → ℝ) (f : ι → Node) (g : κ → Node) :
    (∑ T ∈ frontier P A, rowCount P T I w f) ≤ siftCount P I w f - siftCount P J v g +
      (∑ T ∈ frontier P A, rowCount P T J v g) + ∑ T ∈ A, |testCount T I w f-testCount T J v g| := by
  rw [summed_tree_even hA hpar I w f,summed_tree_even hA hpar J v g]
  have main : (∑ T ∈ A, (-1:ℝ)^T.card * testCount T J v g) -
      (∑ T ∈ A, (-1:ℝ)^T.card * testCount T I w f) ≤ ∑ T ∈ A, |testCount T I w f-testCount T J v g| := by
    rw [←sum_sub_distrib]; apply sum_le_sum; intro T hT
    rw [←mul_sub]
    exact (le_abs_self _).trans_eq (by simp [abs_mul,abs_sub_comm])
  linarith only [main]

/-- The positive even-comparator contribution on a first-failed leaf of
natural level D never exceeds its parity weight 2. -/
theorem comparator_row_le_two {P T : Node} {D : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hdown : ∀ q ∈ P, ∀ p < q, p.Prime → p ∈ P) (hst : T ∈ frontier P (support P (lowerTest D))) :
    rowCount P T (Icc 1 D) (fun x : ℕ => if Even (Ω x) then 2 else 0) Nat.primeFactors ≤ 2 := by
  classical
  unfold rowCount
  calc
    _ ≤ ∑ x ∈ Icc 1 D, (if x=modulus T then (2:ℝ) else 0) := by
      apply sum_le_sum; intro x hx
      by_cases hp : Even (Ω x)
      · simp only [if_pos hp,even_model_leaf hP hdown hst (mem_Icc.mp hx).1 (mem_Icc.mp hx).2 hp]
        split <;> norm_num
      · simp [hp]; split <;> norm_num
    _ ≤ _ := by simp only [sum_ite_eq',mem_Icc]; split <;> norm_num


end BuchstabTree18
