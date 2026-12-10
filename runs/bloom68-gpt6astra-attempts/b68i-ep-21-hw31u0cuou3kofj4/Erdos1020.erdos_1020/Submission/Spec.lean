import FormalConjecturesUtil
import Submission.FiniteFamilies

/-!
# Erdős Problem 1020

*References:*
- [erdosproblems.com/1020](https://www.erdosproblems.com/1020)
- [BDE76] Bollobás, B. and Daykin, D. E. and Erdős, P., *Sets of independent edges of a hypergraph*.
  Quart. J. Math. Oxford Ser. (2) (1976), 25--32.
- [Er65d] Erdős, P., *A problem on independent {$r$}-tuples*. Ann. Univ. Sci. Budapest. Eötvös Sect.
  Math. (1965), 93--95.
- [ErGa59] Erdős, P. and Gallai, T., *On maximal paths and circuits of graphs*. Acta Math. Acad.
  Sci. Hungar. (1959), 337-356 (unbound insert).
- [FLM12] Frankl, Peter and Łuczak, Tomasz and Mieczkowska, Katarzyna, *On matchings in
  hypergraphs*. Electron. J. Combin. (2012), Paper 42, 5.
- [FRR12] Frankl, Peter and Rödl, Vojtech and Ruciński, Andrzej, *On the maximum number of edges in
  a triple system not containing a disjoint family of a given size*. Combin. Probab. Comput. (2012),
  141--148.
- [Fr17] Frankl, Peter, *Proof of the {E}rdős matching conjecture in a new range*. Israel J. Math.
  (2017), 421--430.
- [Fr87] Frankl, Peter, *The shifting technique in extremal set theory*. (1987), 81--110.
- [HLS12] Huang, Hao and Loh, Po-Shen and Sudakov, Benny, *The size of a hypergraph and its matching
  number*. Combin. Probab. Comput. (2012), 442--450.
- [Kl68] Kleitman, Daniel J., *Maximal number of subsets of a finite set no {$k$} of which are
  pairwise disjoint*. J. Combinatorial Theory (1968), 157--163.
- [KoKu23] Kolupaev, Dmitriy and Kupavskii, Andrey, *Erdős matching conjecture for almost perfect
  matchings*. Discrete Math. (2023), Paper No. 113304, 9.
- [LuMi14] Łuczak, Tomasz and Mieczkowska, Katarzyna, *On {E}rdős' extremal problem on matchings in
  hypergraphs*. J. Combin. Theory Ser. A (2014), 178--194.
-/

namespace Erdos1020

/-- The maximum number of edges in an `r`-uniform hypergraph on `n` vertices containing no
matching of size `k` (i.e. no `k` pairwise vertex-disjoint edges). -/
noncomputable def f (n r k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ H : Hypergraph (Fin n),
    H.vertexSet = Set.univ ∧
    (∀ e ∈ H.edgeSet, e.ncard = r) ∧
    (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
    H.edgeSet.ncard = m}

namespace Bounds

open EMCFiniteFamilies

/-- A family upper bound transfers to the supremum defining `f`, including when
there are no feasible families (for instance, `k = 0`). -/
lemma f_le_of_family_bound {n r k B : ℕ}
    (hB : ∀ F : Set (Set (Fin n)), Uniform r F → MatchingFree k F → F.ncard ≤ B) :
    Erdos1020.f n r k ≤ B := by
  unfold Erdos1020.f
  apply csSup_le'
  rintro m ⟨H, _, hU, hM, rfl⟩
  exact hB H.edgeSet hU hM

/-- The total number of `r`-subsets is an unconditional upper bound for `f`. -/
theorem f_le_choose (n r k : ℕ) : Erdos1020.f n r k ≤ n.choose r := by
  apply f_le_of_family_bound
  intro F hU _
  simpa using uniform_ncard_le_choose hU

/-- Every admissible finite set-family supplies a value below `f`. -/
lemma family_ncard_le_f {n r k : ℕ} {F : Set (Set (Fin n))}
    (hU : Uniform r F) (hM : MatchingFree k F) : F.ncard ≤ Erdos1020.f n r k := by
  unfold Erdos1020.f
  apply le_csSup
  · refine ⟨n.choose r, ?_⟩
    rintro m ⟨H, _, hHU, _, rfl⟩
    simpa using uniform_ncard_le_choose hHU
  · exact ⟨{ vertexSet := Set.univ
             edgeSet := F
             subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _ },
      rfl, hU, hM, rfl⟩

/-- The clique on `r*k-1` vertices is admissible when it fits in the ground set. -/
theorem clique_le_f {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) : (r * k - 1).choose r ≤ Erdos1020.f n r k := by
  obtain ⟨A, _, hA⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (show r * k - 1 ≤ Set.ncard (Set.univ : Set (Fin n)) by
      simpa using hrk)
  have hfree : MatchingFree k (cliqueFamily A r) := by
    apply cliqueFamily_matchingFree
    rw [hA]
    have hpos := Nat.mul_pos hr hk
    omega
  calc
    (r * k - 1).choose r = (cliqueFamily A r).ncard := by
      rw [ncard_cliqueFamily, hA]
    _ ≤ Erdos1020.f n r k := family_ncard_le_f (cliqueFamily_uniform A r) hfree

/-- All `r`-sets meeting a fixed `(k-1)`-set form an admissible star family. -/
theorem star_le_f {n r k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ Erdos1020.f n r k := by
  obtain ⟨A, _, hA⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (show k - 1 ≤ Set.ncard (Set.univ : Set (Fin n)) by
      simpa using (show k - 1 ≤ n by omega))
  have hfree : MatchingFree k (starFamily A r) := by
    apply starFamily_matchingFree
    rw [hA]
    omega
  have hsub : n - (k - 1) = n - k + 1 := by omega
  calc
    n.choose r - (n - k + 1).choose r = (starFamily A r).ncard := by
      rw [ncard_starFamily, hA]
      simp [hsub]
    _ ≤ Erdos1020.f n r k := family_ncard_le_f (starFamily_uniform A r) hfree

/-- The star lower bound under precisely the numerical hypotheses of the task. -/
theorem star_le_f_of_task {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ Erdos1020.f n r k := by
  apply star_le_f hk
  have hmul := Nat.mul_le_mul_right k hr
  omega

/-- An exact characterization of upper bounds for the supremum by upper bounds
for finite admissible families; no numerical range hypotheses are needed. -/
lemma f_le_iff_family_bound {n r k B : ℕ} :
    Erdos1020.f n r k ≤ B ↔
      ∀ F : Set (Set (Fin n)), Uniform r F → MatchingFree k F → F.ncard ≤ B := by
  constructor
  · intro h F hU hM
    exact (family_ncard_le_f hU hM).trans h
  · exact f_le_of_family_bound

/-- The maximum of both explicit constructions is always a lower bound in the
task's range. This proves only the lower-bound half of the proposed equality. -/
theorem max_lower_bound {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤
      Erdos1020.f n r k := by
  exact max_le (clique_le_f (by omega) hk hrk) (star_le_f_of_task hr hk hrk)

/-- Conditional reduction, not a solution of EMC: the only missing input is the
stated upper bound for every finite uniform matching-free set-family. -/
theorem equality_of_finiteFamilyUpperBound {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) (hupper : FiniteFamilyUpperBound n r k) :
    Erdos1020.f n r k =
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  exact le_antisymm (f_le_of_family_bound hupper) (max_lower_bound hr hk hrk)

/-- The finite-family hypothesis is exactly the remaining upper-bound problem,
not an extra assumption hidden in the construction or supremum machinery. -/
theorem equality_iff_finiteFamilyUpperBound {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    Erdos1020.f n r k =
        max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ↔
      FiniteFamilyUpperBound n r k := by
  constructor
  · intro h
    exact f_le_iff_family_bound.mp h.le
  · exact equality_of_finiteFamilyUpperBound hr hk hrk

end Bounds

namespace SmallCases

open EMCFiniteFamilies

/-- A one-edge matching is simply a singleton family, even when its edge is empty. -/
lemma matchingFree_one_iff {α : Type*} {F : Set (Set α)} :
    MatchingFree 1 F ↔ F = ∅ := by
  constructor
  · intro hM
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact hM ⟨{e}, Set.singleton_subset_iff.mpr he,
      Set.ncard_singleton e, Set.pairwiseDisjoint_singleton e id⟩
  · rintro rfl ⟨M, hM, hcard, _⟩
    have hzero : M = ∅ := Set.subset_empty_iff.mp hM
    simp [hzero] at hcard

/-- No admissible family has an edge when matchings of size one are forbidden. -/
theorem f_one (n r : ℕ) : Erdos1020.f n r 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Bounds.f_le_of_family_bound
  intro F _ hM
  simp [matchingFree_one_iff.mp hM]

/-- Fewer than `r*k` vertices cannot support `k` disjoint `r`-sets. -/
lemma uniform_matchingFree_of_lt_mul {n r k : ℕ} {F : Set (Set (Fin n))}
    (hU : Uniform r F) (hn : n < r * k) : MatchingFree k F := by
  rintro ⟨M, hM, hcard, hD⟩
  have hle := matching_card_mul_le (fun e he => hU e (hM he))
    (A := Set.univ) (fun e _ => Set.subset_univ e) hD
  rw [hcard, Nat.mul_comm] at hle
  have hle' : r * k ≤ n := by simpa using hle
  exact (not_le_of_gt hn) hle'

/-- In the subcritical range the complete uniform family is admissible. -/
theorem f_eq_choose_of_lt_mul {n r k : ℕ} (hn : n < r * k) :
    Erdos1020.f n r k = n.choose r := by
  apply le_antisymm (Bounds.f_le_choose n r k)
  have hU := cliqueFamily_uniform (Set.univ : Set (Fin n)) r
  have hM := uniform_matchingFree_of_lt_mul hU hn
  simpa [ncard_cliqueFamily] using Bounds.family_ncard_le_f hU hM

/-- The proposed equality at the smallest allowed ground-set size. -/
theorem equality_at_boundary {r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k) :
    Erdos1020.f (r * k - 1) r k =
      max ((r * k - 1).choose r)
        ((r * k - 1).choose r - (r * k - 1 - k + 1).choose r) := by
  have hpos : 0 < r * k := Nat.mul_pos (by omega) hk
  rw [f_eq_choose_of_lt_mul (by omega : r * k - 1 < r * k)]
  exact (max_eq_left (Nat.sub_le _ _)).symm

/-- For positive edge size, forbidding two distinct disjoint edges makes the
family intersecting. Positivity also excludes a disjoint self-pair. -/
lemma intersecting_of_matchingFree_two {n r : ℕ} {F : Set (Set (Fin n))}
    (hr : 0 < r) (hU : Uniform r F) (hM : MatchingFree 2 F) :
    F.Intersecting := by
  intro a ha b hb hd
  have hne : a ≠ b := by
    intro hab
    subst b
    have hempty : a = ∅ := disjoint_self.mp hd
    have hc := hU a ha
    rw [hempty, Set.ncard_empty] at hc
    omega
  apply hM
  refine ⟨{a, b}, ?_, Set.ncard_pair hne, ?_⟩
  · exact Set.insert_subset_iff.mpr ⟨ha, Set.singleton_subset_iff.mpr hb⟩
  · change Set.Pairwise {a, b} Disjoint
    exact Set.pairwise_pair.mpr (fun _ => ⟨hd, hd.symm⟩)

/-- Convert a set of subsets of `Fin n` into a finset of finsets without loss. -/
noncomputable def finsetFamily {n : ℕ} (F : Set (Set (Fin n))) :
    Finset (Finset (Fin n)) := by
  classical
  exact F.toFinite.toFinset.image (fun e => e.toFinite.toFinset)

@[simp] lemma mem_finsetFamily {n : ℕ} {F : Set (Set (Fin n))}
    {e : Finset (Fin n)} : e ∈ finsetFamily F ↔ (e : Set (Fin n)) ∈ F := by
  classical
  simp only [finsetFamily, Finset.mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa only [Set.Finite.coe_toFinset] using hs
  · intro he
    exact ⟨(e : Set (Fin n)), he,
      Finset.coe_injective ((e : Set (Fin n)).toFinite.coe_toFinset)⟩

@[simp] lemma card_finsetFamily {n : ℕ} (F : Set (Set (Fin n))) :
    (finsetFamily F).card = F.ncard := by
  classical
  have hinj : Function.Injective (fun e : Set (Fin n) => e.toFinite.toFinset) := by
    intro a b h
    simpa only [Set.Finite.coe_toFinset] using
      congrArg (fun e : Finset (Fin n) => (e : Set (Fin n))) h
  rw [finsetFamily, Finset.card_image_of_injective _ hinj]
  exact (Set.ncard_eq_toFinset_card F F.toFinite).symm

/-- Erdős–Ko–Rado transferred to the exact set-family matching semantics of `f`. -/
theorem family_ncard_le_ekr {n r : ℕ} {F : Set (Set (Fin n))}
    (hr : 0 < r) (hn : 2 * r ≤ n) (hU : Uniform r F) (hM : MatchingFree 2 F) :
    F.ncard ≤ (n - 1).choose (r - 1) := by
  classical
  have hI : (finsetFamily F : Set (Finset (Fin n))).Intersecting := by
    intro a ha b hb hd
    exact intersecting_of_matchingFree_two hr hU hM
      (mem_finsetFamily.mp ha) (mem_finsetFamily.mp hb) (Finset.disjoint_coe.mpr hd)
  have hS : (finsetFamily F : Set (Finset (Fin n))).Sized r := by
    intro e he
    simpa using hU (e : Set (Fin n)) (mem_finsetFamily.mp he)
  have hek := Finset.erdos_ko_rado hI hS (by omega)
  simpa only [card_finsetFamily] using hek

/-- Pascal's identity expresses the EKR bound as the one-vertex star count. -/
lemma ekr_eq_star_count {n r : ℕ} (hn : 2 ≤ n) (hr : 0 < r) :
    (n - 1).choose (r - 1) = n.choose r - (n - 2 + 1).choose r := by
  have heq : n - 2 + 1 = n - 1 := by omega
  rw [heq, Nat.choose_eq_choose_pred_add (by omega : 0 < n) hr]
  simp

/-- For `n ≥ 2*r`, EKR supplies the missing finite-family upper bound at `k = 2`. -/
theorem finiteFamilyUpperBound_two {n r : ℕ} (hr : 3 ≤ r) (hn : 2 * r ≤ n) :
    FiniteFamilyUpperBound n r 2 := by
  intro F hU hM
  calc
    F.ncard ≤ (n - 1).choose (r - 1) := family_ncard_le_ekr (by omega) hn hU hM
    _ = n.choose r - (n - 2 + 1).choose r := ekr_eq_star_count (by omega) (by omega)
    _ ≤ max ((r * 2 - 1).choose r) (n.choose r - (n - 2 + 1).choose r) :=
      le_max_right _ _

/-- The proposed equality for `k = 2`, including the boundary `n = 2*r - 1`.
This is only a small case of the general matching problem. -/
theorem equality_two {n r : ℕ} (hr : 3 ≤ r) (hn : 2 * r - 1 ≤ n) :
    Erdos1020.f n r 2 =
      max ((r * 2 - 1).choose r) (n.choose r - (n - 2 + 1).choose r) := by
  by_cases hlarge : 2 * r ≤ n
  · exact Bounds.equality_of_finiteFamilyUpperBound hr (by decide)
      (by omega) (finiteFamilyUpperBound_two hr hlarge)
  · have heq : n = r * 2 - 1 := by omega
    subst n
    exact equality_at_boundary hr (by decide)

end SmallCases

open scoped BigOperators
open EMCFiniteFamilies

namespace PerfectBoundary


open Classical in
/-- Balanced incidences turn a bound on each sample into a density bound. -/
lemma balanced_averaging {P I E : Type*} [Fintype P] [Nonempty P]
    [Fintype I] [Fintype E] [DecidableEq E]
    (a : P → I → E) (F : Finset E) (b d : ℕ)
    (hdegree : ∀ e, (∑ p, ∑ i, if a p i = e then 1 else 0) = d)
    (hrow : ∀ p, (∑ i, if a p i ∈ F then 1 else 0) ≤ b) :
    F.card * Fintype.card I ≤ b * Fintype.card E := by
  classical
  have htotal : Fintype.card E * d = Fintype.card P * Fintype.card I := by
    calc
      _ = ∑ e : E, ∑ p, ∑ i, if a p i = e then 1 else 0 := by simp only [hdegree, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ∑ p, ∑ i, ∑ e : E, if a p i = e then 1 else 0 := by
        rw [Finset.sum_comm]; congr 1; funext p; rw [Finset.sum_comm]
      _ = _ := by simp
  have hhit : F.card * d ≤ Fintype.card P * b := by
    calc
      _ = ∑ e ∈ F, ∑ p, ∑ i, if a p i = e then 1 else 0 := by
        simp only [hdegree, Finset.sum_const, smul_eq_mul]
      _ = ∑ p, ∑ i, ∑ e ∈ F, if a p i = e then 1 else 0 := by
        rw [Finset.sum_comm]; congr 1; funext p; rw [Finset.sum_comm]
      _ = ∑ p, ∑ i, if a p i ∈ F then 1 else 0 := by simp
      _ ≤ ∑ _p : P, b := Finset.sum_le_sum (fun p _ => hrow p)
      _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card P) _ Fintype.card_pos
  calc
    Fintype.card P * (F.card * Fintype.card I) =
        F.card * (Fintype.card E * d) := by rw [htotal]; ring
    _ = Fintype.card E * (F.card * d) := by ring
    _ ≤ Fintype.card E * (Fintype.card P * b) := Nat.mul_le_mul_left _ hhit
    _ = Fintype.card P * (b * Fintype.card E) := by ring

open Classical in
/-- The blocks of an ordered perfect partition. -/
def block {n r k : ℕ} (p : (Fin k × Fin r) ≃ Fin n) (i : Fin k) : Set (Fin n) :=
  Set.range (fun j : Fin r => p (i, j))

open Classical in
lemma block_ncard {n r k : ℕ} (p : (Fin k × Fin r) ≃ Fin n) (i : Fin k) :
    (block p i).ncard = r := by
  rw [block, Set.ncard_range_of_injective]
  · simp
  · intro x y h
    exact (Prod.mk.inj (p.injective h)).2

open Classical in
lemma block_disjoint {n r k : ℕ} (p : (Fin k × Fin r) ≃ Fin n)
    {i j : Fin k} (hij : i ≠ j) : Disjoint (block p i) (block p j) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨u, rfl⟩ ⟨v, hv⟩
  exact hij (Prod.mk.inj (p.injective hv)).1.symm

open Classical in
lemma block_injective {n r k : ℕ} (hr : 0 < r)
    (p : (Fin k × Fin r) ≃ Fin n) : Function.Injective (block p) := by
  intro i j h
  have hx : p (i, ⟨0, hr⟩) ∈ block p j := h ▸ Set.mem_range_self _
  obtain ⟨v, hv⟩ := hx
  exact (Prod.mk.inj (p.injective hv)).1.symm

open Classical in
/-- Each perfect partition has at most `k-1` blocks in a matching-free family. -/
lemma partition_hits_le {n r k : ℕ} (hr : 0 < r)
    {F : Set (Set (Fin n))} (hM : MatchingFree k F)
    (p : (Fin k × Fin r) ≃ Fin n) :
    (∑ i, if block p i ∈ F then 1 else 0) ≤ k - 1 := by
  classical
  have hnot : ¬ ∀ i, block p i ∈ F := by
    intro hall
    apply hM
    refine ⟨Set.range (block p), ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact hall i
    · simpa using Set.ncard_range_of_injective (block_injective hr p)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact block_disjoint p (fun h => hij (congrArg (block p) h))
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  rw [Finset.sum_boole]
  have hlt : (Finset.univ.filter (fun i => block p i ∈ F)).card < k := by
    calc
      _ < (Finset.univ : Finset (Fin k)).card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, by
          intro heq
          have hmem : i ∈ Finset.univ.filter (fun i => block p i ∈ F) :=
            heq.symm ▸ Finset.mem_univ i
          exact hi (Finset.mem_filter.mp hmem).2⟩)
      _ = k := Fintype.card_fin k
  exact Nat.le_sub_one_of_lt hlt

open Classical in
/-- Equal-size subsets of a finite set are related by a permutation. -/
lemma exists_perm_image {α : Type*} [Fintype α] (s t : Set α)
    (h : s.ncard = t.ncard) : ∃ σ : Equiv.Perm α, σ '' s = t := by
  let e : s ≃ t := Fintype.equivOfCardEq (by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using h)
  refine ⟨e.extendSubtype, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact e.extendSubtype_mem x hx
  · intro hy
    refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

open Classical in
/-- The finite type of all `r`-sets. -/
abbrev Edge (n r : ℕ) := {s : Set (Fin n) // s.ncard = r}

open Classical in
lemma card_edge (n r : ℕ) : Fintype.card (Edge n r) = n.choose r := by
  rw [← Nat.card_eq_fintype_card]
  calc
    _ = Nat.card (cliqueFamily (Set.univ : Set (Fin n)) r) :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun s => by simp [cliqueFamily]))
    _ = _ := by rw [Nat.card_coe_set_eq, ncard_cliqueFamily]; simp

open Classical in
def blockEdge {n r k : ℕ} (p : (Fin k × Fin r) ≃ Fin n) (i : Fin k) : Edge n r :=
  ⟨block p i, block_ncard p i⟩

open Classical in
/-- Relabel a perfect partition by a permutation of its ground set. -/
def postcompose {A B : Type*} (σ : Equiv.Perm B) : (A ≃ B) ≃ (A ≃ B) where
  toFun p := p.trans σ
  invFun p := p.trans σ.symm
  left_inv p := by ext x; simp
  right_inv p := by ext x; simp

open Classical in
lemma block_trans {n r k : ℕ} (p : (Fin k × Fin r) ≃ Fin n)
    (σ : Equiv.Perm (Fin n)) (i : Fin k) :
    block (p.trans σ) i = σ '' block p i := by
  simp only [block, Equiv.trans_apply, ← Set.range_comp]; rfl

open Classical in
/-- Uniform incidence count, obtained by reindexing equivalences (no division). -/
lemma incidence_eq {n r k : ℕ} (e f : Edge n r) :
    (∑ p : (Fin k × Fin r) ≃ Fin n, ∑ i,
      if blockEdge p i = e then 1 else 0 : ℕ) =
    (∑ p : (Fin k × Fin r) ≃ Fin n, ∑ i,
      if blockEdge p i = f then 1 else 0 : ℕ) := by
  obtain ⟨σ, hσ⟩ := exists_perm_image e.val f.val (e.property.trans f.property.symm)
  apply Fintype.sum_equiv (postcompose σ)
  intro p
  apply Finset.sum_congr rfl
  intro i _
  have heq : blockEdge p i = e ↔ blockEdge (p.trans σ) i = f := by
    simp only [Subtype.ext_iff, blockEdge, block_trans, ← hσ]
    exact (Set.image_injective.mpr σ.injective).eq_iff.symm
  exact if_congr heq rfl rfl

open Classical in
/-- The first double-counting consequence at the perfect boundary. -/
lemma family_density {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {F : Set (Set (Fin (r * k)))} (hU : Uniform r F) (hM : MatchingFree k F) :
    F.ncard * k ≤ (k - 1) * (r * k).choose r := by
  let p₀ : (Fin k × Fin r) ≃ Fin (r * k) :=
    (Equiv.prodComm _ _).trans finProdFinEquiv
  let : Nonempty ((Fin k × Fin r) ≃ Fin (r * k)) := ⟨p₀⟩
  let S : Finset (Edge (r * k) r) := Finset.univ.filter (fun e => e.val ∈ F)
  let e₀ := blockEdge p₀ ⟨0, hk⟩
  have hS : S.card = F.ncard := by
    let e : {e : Edge (r * k) r // e.val ∈ F} ≃ F :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun x => ⟨⟨x.val, hU x.val x.property⟩, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      S.card = Fintype.card {e : Edge (r * k) r // e.val ∈ F} :=
        (Fintype.card_subtype _).symm
      _ = Fintype.card F := Fintype.card_congr e
      _ = F.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have h := balanced_averaging (fun p i => blockEdge p i) S (k - 1)
    (∑ p : (Fin k × Fin r) ≃ Fin (r * k), ∑ i,
      if blockEdge p i = e₀ then 1 else 0)
    (fun e => incidence_eq e e₀) (fun p => ?_)
  · simpa only [hS, Fintype.card_fin, card_edge] using h
  · simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, blockEdge] using
      partition_hits_le hr hM p

open Classical in
/-- Binomial arithmetic at `n = r*k`, with no division in the naturals. -/
lemma choose_balance {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    (r * k - 1).choose r * k = (k - 1) * (r * k).choose r := by
  have hn : 1 ≤ r * k := Nat.mul_pos hr hk
  have hsub : r * k - r = r * (k - 1) := by rw [Nat.mul_sub]; simp
  have h := Nat.choose_mul_succ_eq (r * k - 1) r
  rw [Nat.sub_add_cancel hn, hsub] at h
  apply Nat.eq_of_mul_eq_mul_left hr
  nlinarith only [h]

open Classical in
/-- The sharp upper bound at the perfect-matching boundary. -/
theorem family_ncard_le_choose_pred {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {F : Set (Set (Fin (r * k)))} (hU : Uniform r F) (hM : MatchingFree k F) :
    F.ncard ≤ (r * k - 1).choose r := by
  apply Nat.le_of_mul_le_mul_right (c := k) _ hk
  calc
    F.ncard * k ≤ (k - 1) * (r * k).choose r := family_density hr hk hU hM
    _ = (r * k - 1).choose r * k := (choose_balance hr hk).symm

open Classical in
/-- Supremum upper bound, transferred through the integrated family API. -/
theorem f_le_choose_pred {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    Erdos1020.f (r * k) r k ≤ (r * k - 1).choose r := by
  apply Bounds.f_le_of_family_bound
  intro F hU hM
  exact family_ncard_le_choose_pred hr hk hU hM

open Classical in
/-- The extremal value for every positive `r` and `k` at `n = r*k`. -/
theorem f_eq_choose_pred {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    Erdos1020.f (r * k) r k = (r * k - 1).choose r := by
  exact le_antisymm (f_le_choose_pred hr hk)
    (Bounds.clique_le_f hr hk (Nat.sub_le _ _))

open Classical in
/-- An unconditional finite-family upper bound at this one boundary. -/
theorem finiteFamilyUpperBound_perfect {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    FiniteFamilyUpperBound (r * k) r k := by
  intro F hU hM
  exact (family_ncard_le_choose_pred hr hk hU hM).trans (le_max_left _ _)

open Classical in
/-- The proposed maximum formula at `n = r*k`, not the general conjecture. -/
theorem equality_at_perfect_boundary {r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k) :
    Erdos1020.f (r * k) r k =
      max ((r * k - 1).choose r)
        ((r * k).choose r - (r * k - k + 1).choose r) := by
  apply le_antisymm
  · exact (f_le_choose_pred (by omega) hk).trans (le_max_left _ _)
  · exact Bounds.max_lower_bound hr hk (Nat.sub_le _ _)

end PerfectBoundary

namespace PackingBound

open EMCFiniteFamilies PerfectBoundary

/-- A block of an embedded packing after a vertex permutation. -/
def packingBlock {n r t : ℕ} (q : (Fin t × Fin r) ↪ Fin n)
    (p : Equiv.Perm (Fin n)) (i : Fin t) : Set (Fin n) :=
  Set.range (fun j : Fin r => p (q (i, j)))

lemma packingBlock_ncard {n r t : ℕ} (q : (Fin t × Fin r) ↪ Fin n)
    (p : Equiv.Perm (Fin n)) (i : Fin t) : (packingBlock q p i).ncard = r := by
  rw [packingBlock, Set.ncard_range_of_injective]
  · simp
  · intro x y h
    exact (Prod.mk.inj (q.injective (p.injective h))).2

lemma packingBlock_disjoint {n r t : ℕ} (q : (Fin t × Fin r) ↪ Fin n)
    (p : Equiv.Perm (Fin n)) {i j : Fin t} (hij : i ≠ j) :
    Disjoint (packingBlock q p i) (packingBlock q p j) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨u, rfl⟩ ⟨v, hv⟩
  exact hij (Prod.mk.inj (q.injective (p.injective hv))).1.symm

lemma packingBlock_injective {n r t : ℕ} (hr : 0 < r)
    (q : (Fin t × Fin r) ↪ Fin n) (p : Equiv.Perm (Fin n)) :
    Function.Injective (packingBlock q p) := by
  intro i j h
  have hx : p (q (i, ⟨0, hr⟩)) ∈ packingBlock q p j := h ▸ Set.mem_range_self _
  obtain ⟨v, hv⟩ := hx
  exact (Prod.mk.inj (q.injective (p.injective hv))).1.symm

open Classical in
/-- More than `k-1` hits would contain an exactly `k`-element matching. -/
lemma packing_hits_le {n r k t : ℕ} (hr : 0 < r)
    {F : Set (Set (Fin n))} (hM : MatchingFree k F)
    (q : (Fin t × Fin r) ↪ Fin n) (p : Equiv.Perm (Fin n)) :
    (∑ i, if packingBlock q p i ∈ F then 1 else 0) ≤ k - 1 := by
  let J : Finset (Fin t) := Finset.univ.filter (fun i => packingBlock q p i ∈ F)
  let M : Set (Set (Fin n)) := packingBlock q p '' (J : Set (Fin t))
  have hcard : M.ncard = J.card := by
    dsimp [M]
    rw [Set.ncard_image_of_injective _ (packingBlock_injective hr q p),
      Set.ncard_coe_finset]
  have hsub : M ⊆ F := by
    rintro _ ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  have hD : M.PairwiseDisjoint id := by
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hij
    exact packingBlock_disjoint q p (fun h => hij (congrArg (packingBlock q p) h))
  have hlt : J.card < k := by
    by_contra hn
    obtain ⟨N, hNM, hNc⟩ := Set.exists_subset_card_eq (s := M) (by omega : k ≤ M.ncard)
    exact hM ⟨N, hNM.trans hsub, hNc,
      fun _ he _ hf hne => hD (hNM he) (hNM hf) hne⟩
  simpa [Finset.sum_boole, J] using Nat.le_sub_one_of_lt hlt

/-- Regard a sampled block as an element of the type of all `r`-sets. -/
def packingEdge {n r t : ℕ} (q : (Fin t × Fin r) ↪ Fin n)
    (p : Equiv.Perm (Fin n)) (i : Fin t) : Edge n r :=
  ⟨packingBlock q p i, packingBlock_ncard q p i⟩

lemma packingBlock_trans {n r t : ℕ} (q : (Fin t × Fin r) ↪ Fin n)
    (p σ : Equiv.Perm (Fin n)) (i : Fin t) :
    packingBlock q (p.trans σ) i = σ '' packingBlock q p i := by
  simp only [packingBlock, Equiv.trans_apply, ← Set.range_comp]
  rfl

open Classical in
/-- Relabeling permutations shows that every `r`-set has the same incidence count. -/
lemma packing_incidence_eq {n r t : ℕ} (q : (Fin t × Fin r) ↪ Fin n)
    (e f : Edge n r) :
    (∑ p : Equiv.Perm (Fin n), ∑ i,
      if packingEdge q p i = e then 1 else 0 : ℕ) =
    (∑ p : Equiv.Perm (Fin n), ∑ i,
      if packingEdge q p i = f then 1 else 0 : ℕ) := by
  obtain ⟨σ, hσ⟩ := exists_perm_image e.val f.val (e.property.trans f.property.symm)
  apply Fintype.sum_equiv (postcompose σ)
  intro p
  apply Finset.sum_congr rfl
  intro i _
  have heq : packingEdge q p i = e ↔ packingEdge q (p.trans σ) i = f := by
    simp only [Subtype.ext_iff, packingEdge, packingBlock_trans, ← hσ]
    exact (Set.image_injective.mpr σ.injective).eq_iff.symm
  exact if_congr heq rfl rfl

open Classical in
/-- The general finite-family packing bound. The case `k = 0` is vacuous,
so no positivity assumption on `k` is needed for this stronger formulation. -/
theorem family_packing_bound {n r k t : ℕ} (hr : 0 < r) (htr : t * r ≤ n)
    {F : Set (Set (Fin n))} (hU : Uniform r F) (hM : MatchingFree k F) :
    F.ncard * t ≤ (k - 1) * n.choose r := by
  by_cases ht : t = 0
  · simp [ht]
  have htpos : 0 < t := Nat.pos_of_ne_zero ht
  let q : (Fin t × Fin r) ↪ Fin n :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb htr)
  let S : Finset (Edge n r) := Finset.univ.filter (fun e => e.val ∈ F)
  let e₀ := packingEdge q (Equiv.refl _) ⟨0, htpos⟩
  have hS : S.card = F.ncard := by
    let e : {e : Edge n r // e.val ∈ F} ≃ F :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun x => ⟨⟨x.val, hU x.val x.property⟩, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      S.card = Fintype.card {e : Edge n r // e.val ∈ F} :=
        (Fintype.card_subtype _).symm
      _ = Fintype.card F := Fintype.card_congr e
      _ = F.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have h := balanced_averaging (fun p i => packingEdge q p i) S (k - 1)
    (∑ p : Equiv.Perm (Fin n), ∑ i, if packingEdge q p i = e₀ then 1 else 0)
    (fun e => packing_incidence_eq q e e₀) (fun p => ?_)
  · simpa only [hS, Fintype.card_fin, card_edge] using h
  · simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, packingEdge] using
      packing_hits_le hr hM q p

/-- The natural-number quotient form of the finite-family bound (`t > 0`). -/
theorem family_le_packing_quotient {n r k t : ℕ} (hr : 0 < r) (ht : 0 < t)
    (htr : t * r ≤ n) {F : Set (Set (Fin n))}
    (hU : Uniform r F) (hM : MatchingFree k F) :
    F.ncard ≤ ((k - 1) * n.choose r) / t := by
  exact (Nat.le_div_iff_mul_le ht).mpr (family_packing_bound hr htr hU hM)

/-- Transfer to the supremum via the existing family-bound API. No attainment
assumption is needed: the quotient bounds every admissible cardinality. -/
theorem f_le_packing_quotient {n r k t : ℕ} (hr : 0 < r) (ht : 0 < t)
    (htr : t * r ≤ n) :
    Erdos1020.f n r k ≤ ((k - 1) * n.choose r) / t := by
  apply Bounds.f_le_of_family_bound
  intro F hU hM
  exact family_le_packing_quotient hr ht htr hU hM

/-- General multiplicative packing upper bound for `f`, including `t = 0`. -/
theorem f_packing_bound {n r k t : ℕ} (hr : 0 < r) (htr : t * r ≤ n) :
    Erdos1020.f n r k * t ≤ (k - 1) * n.choose r := by
  by_cases ht : t = 0
  · simp [ht]
  have htpos : 0 < t := Nat.pos_of_ne_zero ht
  exact (Nat.le_div_iff_mul_le htpos).mp (f_le_packing_quotient hr htpos htr)

/-- Use the largest possible number of disjoint `r`-blocks. This multiplicative
form remains valid when `n < r` and hence `n / r = 0`. -/
theorem family_div_packing_bound {n r k : ℕ} (hr : 0 < r)
    {F : Set (Set (Fin n))} (hU : Uniform r F) (hM : MatchingFree k F) :
    F.ncard * (n / r) ≤ (k - 1) * n.choose r := by
  exact family_packing_bound hr (Nat.div_mul_le_self n r) hU hM

/-- General upper bound for the extremal function with `t = n / r`. -/
theorem f_div_packing_bound {n r k : ℕ} (hr : 0 < r) :
    Erdos1020.f n r k * (n / r) ≤ (k - 1) * n.choose r := by
  exact f_packing_bound hr (Nat.div_mul_le_self n r)

/-- Explicit integer upper bound when at least one `r`-block fits. Division is
natural-number division, so the right side is the floor of the density bound. -/
theorem f_le_div_packing {n r k : ℕ} (hr : 0 < r) (hrn : r ≤ n) :
    Erdos1020.f n r k ≤ ((k - 1) * n.choose r) / (n / r) := by
  exact f_le_packing_quotient hr (Nat.div_pos hrn hr) (Nat.div_mul_le_self n r)

end PackingBound

namespace ResidualReduction
open EMCFiniteFamilies

/-- Only the strict supercritical range with `k ≥ 3` needs a new upper bound. -/
theorem equality_of_nontrivial_upperBound {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n)
    (hupper : 3 ≤ k → r * k < n → FiniteFamilyUpperBound n r k) :
    Erdos1020.f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  by_cases h1 : k = 1
  · subst k
    simp only [Nat.mul_one] at hrk ⊢
    have hn : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    have hp : r - 1 < r := Nat.sub_lt (by omega) (by decide)
    simp [SmallCases.f_one, hn, Nat.choose_eq_zero_of_lt hp]
  by_cases h2 : k = 2
  · subst k
    exact SmallCases.equality_two hr (by omega)
  by_cases hn : n < r * k
  · have heq : n = r * k - 1 := by omega
    subst n
    exact SmallCases.equality_at_boundary hr hk
  by_cases heq : n = r * k
  · subst n
    exact PerfectBoundary.equality_at_perfect_boundary hr hk
  exact Bounds.equality_of_finiteFamilyUpperBound hr hk hrk
    (hupper (by omega) (by omega))

/-- An explicit strict excess is the only way the claimed value can fail. -/
theorem failure_iff_strict_family {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    (Erdos1020.f n r k ≠ max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) ↔
    ∃ F : Set (Set (Fin n)), Uniform r F ∧ MatchingFree k F ∧
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) < F.ncard := by
  rw [ne_eq, Bounds.equality_iff_finiteFamilyUpperBound hr hk hrk]
  simp only [FiniteFamilyUpperBound, not_forall, not_le, exists_prop]

/-- Any failure is necessarily in the currently unresolved parameter range. -/
theorem failure_nontrivial {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n)
    (hfail : Erdos1020.f n r k ≠ max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) :
    3 ≤ k ∧ r * k < n := by
  by_contra h
  apply hfail
  apply equality_of_nontrivial_upperBound hr hk hrk
  intro hk3 hn
  exact (h ⟨hk3, hn⟩).elim

end ResidualReduction
/--
Let $f(n;r,k)$ be the maximal number of edges in an $r$-uniform hypergraph which contains no set of $k$ many independent edges.

For all $r\geq 3$, $$f(n;r,k)=\max\left(\binom{rk-1}{r}, \binom{n}{r}-\binom{n-k+1}{r}\right).$$

Note: the source states the formula with no range on `n` or `k`, but some restriction
is needed: e.g. for `r = 3`, `k = 2`, `n = 4` no two disjoint triples fit in `4`
vertices, so the left-hand side is `4.choose 3 = 4` while the right-hand side is
`5.choose 3 = 10`. We require `k ≥ 1` and `n ≥ r*k - 1`: this is the smallest `n`
accommodating the construction counted by the first term (all `r`-subsets of a fixed
`(r*k - 1)`-set), and at `n = r*k - 1` the equality holds trivially, since the complete
`r`-uniform hypergraph has no `k`-matching. The source's commentary likewise calls the
case `n < k*r` trivial.
-/
theorem erdos_1020 (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  sorry

end Erdos1020

theorem Erdos1020.erdos_1020.disproof : ¬ (type_of% @Erdos1020.erdos_1020) := sorry
