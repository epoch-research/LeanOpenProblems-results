import FormalConjecturesUtil
import Mathlib.Order.KonigLemma

/-!
# Compactness and the precise order-two conjecture

A finite ordered-cap threshold exists for every cap exactly when the
cofinite `ℕ∞`-limsup statement in `Spec.lean` holds.  This file does not
import that specification or assume its unproved theorem.

The proof applies Kőnig's lemma to finite binary prefixes, proves that
adding a finite set increases each ordered count by at most twice its
cardinality, and distinguishes a fixed global cap from the possibly
larger cap needed when filling finitely many missing sums.  It also
proves that a global-overflow threshold `N` yields a same-range one `2*N`.
-/

open Finset Set AdditiveCombinatorics
open scoped Pointwise
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false

namespace Erdos28Compactness

/-- The representation count of n sees only set membership at elements ≤ n. -/
lemma sumRep_prefix (A B : Set ℕ) (n : ℕ)
    (h : ∀ k ≤ n, k ∈ A ↔ k ∈ B) : sumRep A n = sumRep B n := by
  classical
  rw [sumRep_def, sumRep_def]
  congr 1
  ext ⟨a,b⟩
  simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst, Prod.snd]
  by_cases he : a+b=n
  · simp only [he, true_and]
    rw [h a (by omega), h b (by omega)]
  · simp [he]

lemma sumRep_pos_iff (A : Set ℕ) (n : ℕ) : 0 < sumRep A n ↔ n ∈ A+A := by
  classical
  rw [sumRep_def, Finset.card_pos, Set.mem_add]
  constructor
  · rintro ⟨⟨a,b⟩, hab⟩
    simp only [Finset.mem_filter,Finset.HasAntidiagonal.mem_antidiagonal,
      Prod.fst,Prod.snd] at hab
    exact ⟨a,hab.2.1,b,hab.2.2,hab.1⟩
  · rintro ⟨a,ha,b,hb,hab⟩
    refine ⟨(a,b), ?_⟩
    simp [Finset.HasAntidiagonal.mem_antidiagonal,ha,hb,hab]

/-- A binary prefix, interpreted as a set of nonnegative integers. -/
def prefixSet (i : ℕ) (f : Fin (i+1) → Bool) : Set ℕ :=
  {n | ∃ k : Fin (i+1), k.val=n ∧ f k=true}

lemma prefixSet_mem (i n : ℕ) (f : Fin (i+1) → Bool) (hn : n ≤ i) :
    n ∈ prefixSet i f ↔ f ⟨n,by omega⟩=true := by
  change (∃ k : Fin (i+1), k.val=n ∧ f k=true) ↔ _
  constructor
  · rintro ⟨k,hk,hf⟩
    have : k = ⟨n,by omega⟩ := Fin.ext hk
    simpa [this] using hf
  · intro hf
    exact ⟨⟨n,by omega⟩,rfl,hf⟩

/-- A finite binary prefix that covers its own range and respects the cap. -/
def Valid (K i : ℕ) (f : Fin (i+1) → Bool) : Prop :=
  ∀ n ≤ i, 0 < sumRep (prefixSet i f) n ∧ sumRep (prefixSet i f) n ≤ K

abbrev Node (K i : ℕ) := {f : Fin (i+1) → Bool // Valid K i f}

/-- Restriction of a valid prefix preserves all sums in the shorter prefix. -/
def restrictNode {K i j : ℕ} (hij : i ≤ j) (v : Node K j) : Node K i := by
  let g : Fin (i+1) → Bool := fun k => v.val ⟨k.val,by omega⟩
  refine ⟨g, ?_⟩
  intro n hn
  have heq : sumRep (prefixSet i g) n = sumRep (prefixSet j v.val) n := by
    apply sumRep_prefix
    intro k hkn
    rw [prefixSet_mem i k g (by omega), prefixSet_mem j k v.val (by omega)]
  rw [heq]
  exact v.property n (by omega)

lemma restrictNode_refl (K i : ℕ) (v : Node K i) :
    restrictNode (le_refl i) v = v := by
  apply Subtype.ext
  funext k
  rfl

lemma restrictNode_trans (K i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k)
    (v : Node K k) :
    restrictNode hij (restrictNode hjk v) = restrictNode (hij.trans hjk) v := by
  apply Subtype.ext
  funext t
  rfl

noncomputable def encode (A : Set ℕ) (i : ℕ) : Fin (i+1) → Bool := by
  classical
  exact fun k => decide (k.val ∈ A)

lemma prefixSet_encode (A : Set ℕ) (i n : ℕ) (hn : n ≤ i) :
    n ∈ prefixSet i (encode A i) ↔ n ∈ A := by
  rw [prefixSet_mem i n (encode A i) hn]
  simp [encode]

/-- Kőnig compactness: independently chosen valid finite horizons glue to
    a full basis with the same ordered cap. -/
theorem prefix_compactness (K : ℕ) :
    (∀ i, ∃ A : Set ℕ, ∀ n ≤ i, 0 < sumRep A n ∧ sumRep A n ≤ K) ↔
    ∃ A : Set ℕ, ∀ n, 0 < sumRep A n ∧ sumRep A n ≤ K := by
  classical
  constructor
  · intro hex
    have hnonempty : ∀ i, Nonempty (Node K i) := by
      intro i
      obtain ⟨A,hA⟩ := hex i
      refine ⟨⟨encode A i, ?_⟩⟩
      intro n hn
      have heq : sumRep (prefixSet i (encode A i)) n = sumRep A n := by
        apply sumRep_prefix
        intro k hk
        exact prefixSet_encode A i k (by omega)
      rw [heq]
      exact hA n hn
    letI (i : ℕ) : Nonempty (Node K i) := hnonempty i
    obtain ⟨seq,hseq⟩ := exists_seq_forall_proj_of_forall_finite
      (α := Node K) (fun {_ _} h v => restrictNode h v)
      (fun {i} v => restrictNode_refl K i v)
      (fun {i j k} hij hjk v => restrictNode_trans K i j k hij hjk v)
      (by intro i a; exact Set.toFinite _)
    let A : Set ℕ := {n | (seq n).val ⟨n,by omega⟩=true}
    refine ⟨A, ?_⟩
    intro n
    have hagree : ∀ k ≤ n, k ∈ A ↔ k ∈ prefixSet n (seq n).val := by
      intro k hkn
      rw [prefixSet_mem n k (seq n).val hkn]
      have hh := hseq hkn
      have hb := congrArg (fun v : Node K k => v.val ⟨k,by omega⟩) hh
      change (seq n).val ⟨k,by omega⟩ = (seq k).val ⟨k,by omega⟩ at hb
      change (seq k).val ⟨k,by omega⟩=true ↔ _
      rw [hb]
    have heq : sumRep A n = sumRep (prefixSet n (seq n).val) n :=
      sumRep_prefix A _ n hagree
    rw [heq]
    exact (seq n).property n (le_refl n)
  · rintro ⟨A,hA⟩ i
    exact ⟨A,fun n _ => hA n⟩

/-- The witnesses in the compactness theorem may be taken finite. -/
theorem finite_prefix_compactness (K : ℕ) :
    (∀ i, ∃ S : Finset ℕ, ∀ n ≤ i,
      0 < sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ K) ↔
    ∃ A : Set ℕ, ∀ n, 0 < sumRep A n ∧ sumRep A n ≤ K := by
  classical
  constructor
  · intro h
    apply (prefix_compactness K).mp
    intro i
    obtain ⟨S,hS⟩ := h i
    exact ⟨S, hS⟩
  · intro h i
    obtain ⟨A,hA⟩ := h
    let S := (Finset.range (i+1)).filter (fun n => n ∈ A)
    refine ⟨S, ?_⟩
    intro n hn
    have heq : sumRep (S : Set ℕ) n = sumRep A n := by
      apply sumRep_prefix
      intro k hk
      simp only [Finset.mem_coe,S,Finset.mem_filter,Finset.mem_range]
      simp [show k < i+1 by omega]
    rw [heq]
    exact hA n

/-- A same-range finite threshold for the ordered cap K. -/
def FiniteThreshold (K : ℕ) : Prop :=
  ∃ N, ∀ S : Finset ℕ, (∀ n ≤ N, 0 < sumRep (S : Set ℕ) n) →
    ∃ n ≤ N, K < sumRep (S : Set ℕ) n

/-- For each fixed cap, a finite threshold exists exactly when there is no
    full basis with that same global cap. -/
theorem finite_threshold_iff_no_full_basis (K : ℕ) :
    FiniteThreshold K ↔
      ¬ ∃ A : Set ℕ, ∀ n, 0 < sumRep A n ∧ sumRep A n ≤ K := by
  classical
  constructor
  · rintro ⟨N,hN⟩ hA
    obtain ⟨S,hS⟩ := (finite_prefix_compactness K).mpr hA N
    obtain ⟨n,hn,hk⟩ := hN S (fun n hn => (hS n hn).1)
    exact (not_lt_of_ge (hS n hn).2) hk
  · intro hn
    by_contra h
    change ¬ (∃ N, ∀ S : Finset ℕ, (∀ n ≤ N, 0 < sumRep (S : Set ℕ) n) →
      ∃ n ≤ N, K < sumRep (S : Set ℕ) n) at h
    push Not at h
    apply hn
    apply (finite_prefix_compactness K).mp
    intro N
    obtain ⟨S,hcover,hcap⟩ := h N
    exact ⟨S, fun n hn => ⟨hcover n hn,hcap n hn⟩⟩

lemma sumRep_le_succ (A : Set ℕ) (n : ℕ) : sumRep A n ≤ n+1 := by
  classical
  rw [sumRep_def, ←Finset.Nat.card_antidiagonal n]
  exact Finset.card_filter_le _ _

lemma antidiagonal_first_le (F : Finset ℕ) (n : ℕ) :
    ((Finset.HasAntidiagonal.antidiagonal n).filter
      (fun p : ℕ × ℕ => p.1 ∈ F)).card ≤ F.card := by
  classical
  let s := (Finset.HasAntidiagonal.antidiagonal n).filter
    (fun p : ℕ × ℕ => p.1 ∈ F)
  change s.card ≤ F.card
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro ⟨a,b⟩ hab
    simp only [Finset.mem_coe,s,Finset.mem_filter,
      Finset.HasAntidiagonal.mem_antidiagonal,Prod.fst,Prod.snd] at hab
    simpa using hab.2
  · intro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    simp only [Finset.mem_coe,s,Finset.mem_filter,
      Finset.HasAntidiagonal.mem_antidiagonal,Prod.fst,Prod.snd] at hab hcd
    change a=c at he
    exact Prod.ext he (by omega)

lemma antidiagonal_second_le (F : Finset ℕ) (n : ℕ) :
    ((Finset.HasAntidiagonal.antidiagonal n).filter
      (fun p : ℕ × ℕ => p.2 ∈ F)).card ≤ F.card := by
  classical
  let s := (Finset.HasAntidiagonal.antidiagonal n).filter
    (fun p : ℕ × ℕ => p.2 ∈ F)
  change s.card ≤ F.card
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro ⟨a,b⟩ hab
    simp only [Finset.mem_coe,s,Finset.mem_filter,
      Finset.HasAntidiagonal.mem_antidiagonal,Prod.fst,Prod.snd] at hab
    simpa using hab.2
  · intro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    simp only [Finset.mem_coe,s,Finset.mem_filter,
      Finset.HasAntidiagonal.mem_antidiagonal,Prod.fst,Prod.snd] at hab hcd
    change b=d at he
    exact Prod.ext (by omega) he

/-- Adding finitely many elements changes each ordered count by at most
    twice the size of the added set. -/
theorem sumRep_union_finite_le (A : Set ℕ) (F : Finset ℕ) (n : ℕ) :
    sumRep (A ∪ (F : Set ℕ)) n ≤ sumRep A n+2*F.card := by
  classical
  let anti := Finset.HasAntidiagonal.antidiagonal n
  let u := anti.filter (fun p : ℕ × ℕ => p.1 ∈ A ∪ (F : Set ℕ) ∧
    p.2 ∈ A ∪ (F : Set ℕ))
  let v := anti.filter (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A)
  let x := anti.filter (fun p : ℕ × ℕ => p.1 ∈ F)
  let y := anti.filter (fun p : ℕ × ℕ => p.2 ∈ F)
  have hsub : u ⊆ (v ∪ x) ∪ y := by
    intro ⟨a,b⟩ hab
    simp only [u,anti,Finset.mem_filter,Finset.HasAntidiagonal.mem_antidiagonal,
      Prod.fst,Prod.snd,Set.mem_union,Finset.mem_coe] at hab
    simp only [v,x,y,anti,Finset.mem_union,Finset.mem_filter,
      Finset.HasAntidiagonal.mem_antidiagonal,Prod.fst,Prod.snd]
    rcases hab with ⟨hs,ha,hb⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [hs,ha,hb]
  have hcard := Finset.card_le_card hsub
  have hux := Finset.card_union_le v x
  have huy := Finset.card_union_le (v ∪ x) y
  have hx : x.card ≤ F.card := antidiagonal_first_le F n
  have hy : y.card ≤ F.card := antidiagonal_second_le F n
  have hu : sumRep (A ∪ (F : Set ℕ)) n = u.card := by
    rw [sumRep_def]
    congr 1
    ext ⟨a,b⟩
    simp [u,anti]
  have hv : sumRep A n = v.card := by
    rw [sumRep_def]
  rw [hu,hv]
  omega

/-- Non-top limsup of a natural-valued representation function is a global
    bound, because each fixed sum has at most n+1 representations. -/
theorem limsup_ne_top_iff_global_cap (A : Set ℕ) :
    Filter.limsup (fun n => (sumRep A n : ℕ∞)) Filter.atTop ≠ (⊤ : ℕ∞) ↔
    ∃ K, ∀ n, sumRep A n ≤ K := by
  classical
  constructor
  · intro htop
    have hnot : ¬ ∀ k : ℕ, (k : ℕ∞) ≤
        Filter.limsup (fun n => (sumRep A n : ℕ∞)) Filter.atTop := by
      intro hh
      exact htop (ENat.eq_top_iff_forall_ge.mpr hh)
    obtain ⟨k,hk⟩ := not_forall.mp hnot
    have hlt : Filter.limsup (fun n => (sumRep A n : ℕ∞)) Filter.atTop < (k : ℕ∞) :=
      lt_of_not_ge hk
    have hevent := Filter.eventually_lt_of_limsup_lt hlt
    obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp hevent
    refine ⟨k+M+1, ?_⟩
    intro n
    by_cases hn : M ≤ n
    · have hkn : (sumRep A n : ℕ∞) < (k : ℕ∞) := hM n hn
      have hkn' : sumRep A n < k := ENat.natCast_lt_natCast.mp hkn
      omega
    · have hb := sumRep_le_succ A n
      omega
  · rintro ⟨K,hK⟩
    have hlim : Filter.limsup (fun n => (sumRep A n : ℕ∞)) Filter.atTop ≤ (K : ℕ∞) := by
      apply Filter.limsup_le_of_le (by isBoundedDefault)
      exact Filter.Eventually.of_forall (fun n => ENat.natCast_le_natCast.mpr (hK n))
    intro htop
    rw [htop] at hlim
    exact (not_le_of_gt (ENat.natCast_lt_top K)) hlim

/-- A cofinite basis with a global cap can be completed to a full basis,
    at the cost of increasing the cap by a finite amount. -/
theorem complete_cofinite_basis (A : Set ℕ) (K : ℕ)
    (hcof : (A+A)ᶜ.Finite) (hcap : ∀ n, sumRep A n ≤ K) :
    ∃ B : Set ℕ, ∃ K', ∀ n, 0 < sumRep B n ∧ sumRep B n ≤ K' := by
  classical
  obtain ⟨M,hM⟩ := hcof.bddAbove
  let F := Finset.range (M+1)
  let B : Set ℕ := A ∪ (F : Set ℕ)
  refine ⟨B, K+2*(M+1), ?_⟩
  intro n
  constructor
  · apply (sumRep_pos_iff B n).mpr
    by_cases hn : n ≤ M
    · apply Set.mem_add.mpr
      refine ⟨0, ?_, n, ?_, by omega⟩
      · change 0 ∈ A ∪ (F : Set ℕ)
        simp [F]
      · change n ∈ A ∪ (F : Set ℕ)
        simp [F, show n<M+1 by omega]
    · have hnA : n ∈ A+A := by
        by_contra hnot
        have hm := hM (show n ∈ (A+A)ᶜ from hnot)
        omega
      have hsub : A ⊆ B := by
        intro x hx
        exact Or.inl hx
      exact Set.add_subset_add hsub hsub hnA
  · have hu := sumRep_union_finite_le A F n
    have hc := hcap n
    have hF : F.card=M+1 := Finset.card_range (M+1)
    change sumRep (A ∪ (F : Set ℕ)) n ≤ K+2*(M+1)
    omega

/-- Exact equivalence with the cofinite ℕ∞-limsup statement from Spec.lean.
    This proof does not import or assume that statement. -/
theorem finite_thresholds_iff_erdos_turan :
    (∀ K, FiniteThreshold K) ↔
    ∀ A : Set ℕ, (A+A)ᶜ.Finite →
      Filter.limsup (fun n => (sumRep A n : ℕ∞)) Filter.atTop = (⊤ : ℕ∞) := by
  classical
  constructor
  · intro hthreshold A hcof
    by_contra htop
    obtain ⟨K,hcap⟩ := (limsup_ne_top_iff_global_cap A).mp htop
    obtain ⟨B,K',hB⟩ := complete_cofinite_basis A K hcof hcap
    exact ((finite_threshold_iff_no_full_basis K').mp (hthreshold K')) ⟨B,hB⟩
  · intro hET K
    apply (finite_threshold_iff_no_full_basis K).mpr
    rintro ⟨A,hA⟩
    have hsum : A+A=Set.univ := Set.eq_univ_of_forall (fun n =>
      (sumRep_pos_iff A n).mp (hA n).1)
    have hcof : (A+A)ᶜ.Finite := by rw [hsum]; simp
    have htop := hET A hcof
    have hntop := (limsup_ne_top_iff_global_cap A).mpr ⟨K,fun n => (hA n).2⟩
    exact hntop htop


lemma sumRep_mono (A B : Set ℕ) (hAB : A ⊆ B) (n : ℕ) : sumRep A n ≤ sumRep B n := by
  classical
  rw [sumRep_def, sumRep_def]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1,hAB hp.2.1,hAB hp.2.2⟩

/-- The threshold formulation allowing the large count at any sum. -/
def GlobalFiniteThreshold (K : ℕ) : Prop :=
  ∃ N, ∀ S : Finset ℕ, (∀ n ≤ N, 0 < sumRep (S : Set ℕ) n) →
    ∃ n, K < sumRep (S : Set ℕ) n

/-- Truncating at N turns a global overflow into one at most 2N. -/
theorem same_range_of_global_explicit (K N : ℕ)
    (hN : ∀ S : Finset ℕ, (∀ n ≤ N, 0 < sumRep (S : Set ℕ) n) →
      ∃ n, K < sumRep (S : Set ℕ) n) :
    ∀ S : Finset ℕ, (∀ n ≤ 2*N, 0 < sumRep (S : Set ℕ) n) →
      ∃ n ≤ 2*N, K < sumRep (S : Set ℕ) n := by
  classical
  intro S hcover
  let T := S.filter (fun n => n ≤ N)
  have hsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro n hn
    simp only [Finset.mem_coe,T,Finset.mem_filter] at hn
    exact hn.1
  have hTcover : ∀ n ≤ N, 0 < sumRep (T : Set ℕ) n := by
    intro n hn
    have heq : sumRep (T : Set ℕ) n = sumRep (S : Set ℕ) n := by
      apply sumRep_prefix
      intro k hk
      simp only [Finset.mem_coe,T,Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h,by omega⟩⟩
    rw [heq]
    exact hcover n (by omega)
  obtain ⟨n,hover⟩ := hN T hTcover
  have hnn : n ≤ 2*N := by
    by_contra hn
    have hp : 0 < sumRep (T : Set ℕ) n := by omega
    obtain ⟨a,ha,b,hb,hab⟩ := Set.mem_add.mp ((sumRep_pos_iff (T : Set ℕ) n).mp hp)
    simp only [Finset.mem_coe,T,Finset.mem_filter] at ha hb
    omega
  have hmono := sumRep_mono (T : Set ℕ) (S : Set ℕ) hsub n
  exact ⟨n,hnn,lt_of_lt_of_le hover hmono⟩

theorem finite_threshold_iff_global (K : ℕ) :
    FiniteThreshold K ↔ GlobalFiniteThreshold K := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N, ?_⟩
    intro S hS
    obtain ⟨n,_,hn⟩ := hN S hS
    exact ⟨n,hn⟩
  · rintro ⟨N,hN⟩
    exact ⟨2*N, same_range_of_global_explicit K N hN⟩

/-- The global-overflow finite formulation in the problem is also exactly
    equivalent to the cofinite `ℕ∞`-limsup conjecture. -/
theorem global_finite_thresholds_iff_erdos_turan :
    (∀ K, GlobalFiniteThreshold K) ↔
    ∀ A : Set ℕ, (A+A)ᶜ.Finite →
      Filter.limsup (fun n => (sumRep A n : ℕ∞)) Filter.atTop = (⊤ : ℕ∞) := by
  rw [←finite_thresholds_iff_erdos_turan]
  constructor
  · intro h K
    exact (finite_threshold_iff_global K).mpr (h K)
  · intro h K
    exact (finite_threshold_iff_global K).mp (h K)

#print axioms prefix_compactness
#print axioms finite_thresholds_iff_erdos_turan
#print axioms global_finite_thresholds_iff_erdos_turan

end Erdos28Compactness
