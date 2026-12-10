import FormalConjecturesUtil
import Submission.LargeN
import Submission.LinearLargeN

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

/- Finite counting and the two lower-bound constructions. -/

/-- Every `r`-uniform hypergraph on `Fin n` has at most `n.choose r` edges. -/
theorem edgeSet_ncard_le_choose {n r : ℕ} (H : Hypergraph (Fin n))
    (huniform : ∀ e ∈ H.edgeSet, e.ncard = r) : H.edgeSet.ncard ≤ n.choose r := by
  calc
    H.edgeSet.ncard ≤ {e ⊆ (Set.univ : Set (Fin n)) | e.ncard = r}.ncard :=
      Set.ncard_le_ncard (fun e he ↦ ⟨Set.subset_univ e, huniform e he⟩)
    _ = n.choose r := by
      rw [Set.ncard_powerset_ncard (Set.toFinite _) r]
      simp

/-- The set of cardinalities in the definition of `f` is bounded above. -/
theorem admissibleCardinalities_bddAbove (n r k : ℕ) :
    BddAbove {m : ℕ | ∃ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = m} := by
  refine ⟨n.choose r, ?_⟩
  rintro m ⟨H, _, huniform, _, rfl⟩
  exact edgeSet_ncard_le_choose H huniform

/-- Any eligible hypergraph gives a lower bound for `f`. -/
theorem edgeSet_ncard_le_f {n r k : ℕ} (H : Hypergraph (Fin n))
    (hvertices : H.vertexSet = Set.univ)
    (huniform : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hmatching : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ f n r k := by
  exact le_csSup (admissibleCardinalities_bddAbove n r k)
    ⟨H, hvertices, huniform, hmatching, rfl⟩

/-- Disjoint `r`-element sets contained in `S` use `r` vertices each. -/
theorem pairwiseDisjoint_ncard_mul_le {α : Type*} [Finite α]
    {M : Set (Set α)} {S : Set α} {r : ℕ}
    (hdisjoint : M.PairwiseDisjoint id)
    (hsub : ∀ e ∈ M, e ⊆ S) (hcard : ∀ e ∈ M, e.ncard = r) :
    M.ncard * r ≤ S.ncard := by
  classical
  have hcount : (⋃ e ∈ M, e).ncard = M.ncard * r := by
    calc
      (⋃ e ∈ M, e).ncard = ∑ᶠ e ∈ M, e.ncard :=
        (Set.toFinite M).ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdisjoint
      _ = ∑ᶠ e ∈ M, r := finsum_mem_congr rfl hcard
      _ = M.ncard * r := by
        simp [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite M),
          Set.ncard_eq_toFinset_card M]
  rw [← hcount]
  exact Set.ncard_le_ncard (Set.iUnion_subset fun e ↦ Set.iUnion_subset (hsub e))

/-- Choosing a vertex in each intersection injects a disjoint family into a hitting set. -/
theorem pairwiseDisjoint_ncard_le_of_meets {α : Type*} [Finite α]
    {M : Set (Set α)} {S : Set α} (hdisjoint : M.PairwiseDisjoint id)
    (hmeets : ∀ e ∈ M, (e ∩ S).Nonempty) : M.ncard ≤ S.ncard := by
  classical
  choose g hg using hmeets
  let φ : M → S := fun e ↦ ⟨g e e.property, (hg e e.property).2⟩
  have hinjective : Function.Injective φ := by
    intro e e' heq
    apply Subtype.ext
    apply hdisjoint.elim e.property e'.property
    refine Set.not_disjoint_iff.mpr ⟨g e e.property, (hg e e.property).1, ?_⟩
    have hval : g e e.property = g e' e'.property := congrArg Subtype.val heq
    rw [hval]
    exact (hg e' e'.property).1
  exact Nat.card_le_card_of_injective φ hinjective

/-- All `r`-element subsets of `S`, with the full ambient vertex set. -/
def rSubsetsOn {n : ℕ} (S : Set (Fin n)) (r : ℕ) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {e ⊆ S | e.ncard = r}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The number of edges of the first construction. -/
theorem rSubsetsOn_ncard {n : ℕ} (S : Set (Fin n)) (r : ℕ) :
    (rSubsetsOn S r).edgeSet.ncard = S.ncard.choose r :=
  Set.ncard_powerset_ncard (Set.toFinite S) r

/-- Fewer than `r*k` available vertices preclude a matching of size `k`. -/
theorem rSubsetsOn_no_matching {n r k : ℕ} (S : Set (Fin n))
    (hS : S.ncard < r * k) :
    ¬ ∃ M ⊆ (rSubsetsOn S r).edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hcard, hdisjoint⟩
  have hle := pairwiseDisjoint_ncard_mul_le hdisjoint
    (fun e he ↦ (hM he).1) (fun e he ↦ (hM he).2)
  rw [hcard, Nat.mul_comm] at hle
  exact (not_le_of_gt hS) hle

/-- All `r`-element sets meeting `S`, with the full ambient vertex set. -/
def rSubsetsMeeting {n : ℕ} (S : Set (Fin n)) (r : ℕ) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {e | e.ncard = r ∧ (e ∩ S).Nonempty}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Count all `r`-element sets and subtract those contained in the complement of `S`. -/
theorem rSubsetsMeeting_ncard {n : ℕ} (S : Set (Fin n)) (r : ℕ) :
    (rSubsetsMeeting S r).edgeSet.ncard =
      n.choose r - (n - S.ncard).choose r := by
  have heq : (rSubsetsMeeting S r).edgeSet =
      {e ⊆ (Set.univ : Set (Fin n)) | e.ncard = r} \ {e ⊆ Sᶜ | e.ncard = r} := by
    ext e
    change (e.ncard = r ∧ (e ∩ S).Nonempty) ↔
      (e ⊆ Set.univ ∧ e.ncard = r) ∧ ¬ (e ⊆ Sᶜ ∧ e.ncard = r)
    simp only [Set.subset_univ, true_and]
    constructor
    · rintro ⟨he, x, hxe, hxS⟩
      exact ⟨he, fun h ↦ h.1 hxe hxS⟩
    · rintro ⟨he, hnot⟩
      refine ⟨he, ?_⟩
      by_contra h
      exact hnot ⟨fun x hx hxS ↦ h ⟨x, hx, hxS⟩, he⟩
  have hsub : {e ⊆ Sᶜ | e.ncard = r} ⊆
      {e ⊆ (Set.univ : Set (Fin n)) | e.ncard = r} :=
    fun e he ↦ ⟨Set.subset_univ e, he.2⟩
  rw [heq, Set.ncard_sdiff hsub,
    Set.ncard_powerset_ncard (Set.toFinite _) r,
    Set.ncard_powerset_ncard (Set.toFinite _) r]
  simp [Set.ncard_compl S]

/-- A matching meeting `S` has at most `S.ncard` edges. -/
theorem rSubsetsMeeting_no_matching {n r k : ℕ} (S : Set (Fin n))
    (hS : S.ncard < k) :
    ¬ ∃ M ⊆ (rSubsetsMeeting S r).edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hcard, hdisjoint⟩
  have hle := pairwiseDisjoint_ncard_le_of_meets hdisjoint (fun e he ↦ (hM he).2)
  rw [hcard] at hle
  exact (not_le_of_gt hS) hle

/-- The complete `r`-uniform hypergraph on `r*k-1` vertices gives the first lower bound. -/
theorem first_term_le_f (r : ℕ) (hr : 0 < r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) : (r * k - 1).choose r ≤ f n r k := by
  obtain ⟨S, _, hS⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (n := r * k - 1) (by simpa using hrk)
  have hpos : 0 < r * k := Nat.mul_pos hr hk
  have hbound := edgeSet_ncard_le_f (k := k) (rSubsetsOn S r) rfl
    (fun e he ↦ he.2) (rSubsetsOn_no_matching S (by omega))
  simpa only [rSubsetsOn_ncard, hS] using hbound

/-- The `r`-element sets meeting a fixed `(k-1)`-set give the second lower bound. -/
theorem second_term_le_f (n r k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ f n r k := by
  obtain ⟨S, _, hS⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (n := k - 1)
    (by simpa using (Nat.sub_le k 1).trans hkn)
  have hbound := edgeSet_ncard_le_f (k := k) (rSubsetsMeeting S r) rfl
    (fun e he ↦ he.1) (rSubsetsMeeting_no_matching S (by omega))
  have hsub : n - (k - 1) = n - k + 1 := by omega
  simpa only [rSubsetsMeeting_ncard, hS, hsub] using hbound

/-- The full conjectured lower bound under exactly the hypotheses of `erdos_1020`. -/
theorem lower_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k := by
  apply max_le
  · exact first_term_le_f r (by omega) n k hk hrk
  · apply second_term_le_f n r k hk
    have hmul : 3 * k ≤ r * k := Nat.mul_le_mul_right k hr
    omega

/-- For `k > 0`, the supremum defining `f` is attained by an eligible hypergraph. -/
theorem exists_extremizer (n r k : ℕ) (hk : 0 < k) :
    ∃ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = f n r k := by
  apply Nat.sSup_mem ?_ (admissibleCardinalities_bddAbove n r k)
  refine ⟨_, rSubsetsMeeting (∅ : Set (Fin n)) r, rfl, (fun e he ↦ he.1), ?_, rfl⟩
  exact rSubsetsMeeting_no_matching ∅ (by simpa using hk)

/-- A pointwise edge-count bound for all eligible hypergraphs is an upper bound for `f`. -/
theorem f_le_of_edgeSet_ncard_le {n r k b : ℕ}
    (hupper : ∀ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ →
      (∀ e ∈ H.edgeSet, e.ncard = r) →
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
      H.edgeSet.ncard ≤ b) : f n r k ≤ b := by
  apply csSup_le'
  rintro m ⟨H, hvertices, huniform, hmatching, rfl⟩
  exact hupper H hvertices huniform hmatching

/-- In particular, `f` is bounded by the total number of `r`-element sets. -/
theorem f_le_choose (n r k : ℕ) : f n r k ≤ n.choose r := by
  exact f_le_of_edgeSet_ncard_le (fun H _ huniform _ ↦ edgeSet_ncard_le_choose H huniform)

/-- Only the pointwise upper bound remains to prove the asserted equality. -/
theorem f_eq_of_edgeSet_ncard_le (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n)
    (hupper : ∀ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ →
      (∀ e ∈ H.edgeSet, e.ncard = r) →
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
      H.edgeSet.ncard ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  exact le_antisymm (f_le_of_edgeSet_ncard_le hupper) (lower_bound r hr n k hk hrk)

/- Exact cases: one forbidden edge and the vertex-count boundary -/

/-- Forbidding a matching of size one forbids every edge, independently of uniformity. -/
theorem edgeSet_eq_empty_of_no_one_matching {α : Type*} (H : Hypergraph α)
    (hmatching : ¬ ∃ M ⊆ H.edgeSet, M.ncard = 1 ∧ M.PairwiseDisjoint id) :
    H.edgeSet = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  exact hmatching ⟨{e}, Set.singleton_subset_iff.mpr he,
    Set.ncard_singleton e, Set.pairwiseDisjoint_singleton e id⟩

/-- The extremal number is zero when a single edge is forbidden. -/
theorem f_one (n r : ℕ) : f n r 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply f_le_of_edgeSet_ncard_le
  intro H _ _ hmatching
  simp [edgeSet_eq_empty_of_no_one_matching H hmatching]

/-- The asserted formula for `k = 1`; no restriction on `n` is needed. -/
theorem f_one_eq_max (r : ℕ) (hr : 0 < r) (n : ℕ) :
    f n r 1 = max ((r * 1 - 1).choose r)
      (n.choose r - (n - 1 + 1).choose r) := by
  have hfirst : (r - 1).choose r = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  have hsecond : n.choose r ≤ (n - 1 + 1).choose r :=
    Nat.choose_le_choose r (by omega)
  simp [f_one, hfirst, Nat.sub_eq_zero_of_le hsecond]

/-- If fewer than `r*k` vertices are available, every `r`-set may be an edge. -/
theorem f_eq_choose_of_lt_mul (n r k : ℕ) (hn : n < r * k) :
    f n r k = n.choose r := by
  apply le_antisymm (f_le_choose n r k)
  have hbound := edgeSet_ncard_le_f (k := k)
    (rSubsetsOn (Set.univ : Set (Fin n)) r) rfl
    (fun e he ↦ he.2) (rSubsetsOn_no_matching Set.univ (by simpa using hn))
  simpa [rSubsetsOn_ncard] using hbound

/-- The first proposed extremal construction is optimal at `n = r*k - 1`. -/
theorem f_at_mul_sub_one (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    f (r * k - 1) r k = (r * k - 1).choose r := by
  apply f_eq_choose_of_lt_mul
  exact Nat.sub_lt (Nat.mul_pos hr hk) (by decide)

/-- The full asserted formula at the lower endpoint of the permitted vertex range. -/
theorem f_at_mul_sub_one_eq_max (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    f (r * k - 1) r k = max ((r * k - 1).choose r)
      ((r * k - 1).choose r - (r * k - 1 - k + 1).choose r) := by
  rw [max_eq_left (Nat.sub_le _ _)]
  exact f_at_mul_sub_one r k hr hk

/- Exact case: two forbidden disjoint edges (Erdős–Ko–Rado). -/

/-- A family of nonempty sets with no two-element matching is intersecting.
Nonemptiness is essential here, since `Intersecting` also compares an edge with itself. -/
theorem intersecting_of_no_two_matching {α : Type*} {𝒜 : Set (Set α)}
    (hnonempty : ∀ e ∈ 𝒜, e.Nonempty)
    (hmatching : ¬ ∃ M ⊆ 𝒜, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    𝒜.Intersecting := by
  intro e he e' he' hdisjoint
  have hne : e ≠ e' := by
    rintro rfl
    exact (hnonempty e he).ne_empty (disjoint_self.mp hdisjoint)
  apply hmatching
  refine ⟨{e, e'}, ?_, Set.ncard_pair hne, ?_⟩
  · exact Set.insert_subset_iff.mpr ⟨he, Set.singleton_subset_iff.mpr he'⟩
  · exact Set.pairwise_pair_of_symm.mpr (fun _ ↦ hdisjoint)

/-- Set/ncard form of Mathlib's `Finset.erdos_ko_rado`. -/
theorem intersecting_ncard_le_choose {n r : ℕ} {𝒜 : Set (Set (Fin n))}
    (hintersecting : 𝒜.Intersecting) (huniform : ∀ e ∈ 𝒜, e.ncard = r)
    (hn : 2 * r ≤ n) : 𝒜.ncard ≤ (n - 1).choose (r - 1) := by
  classical
  let ℱ : Finset (Finset (Fin n)) := 𝒜.toFinset.image (fun e ↦ e.toFinset)
  have hℱ : (ℱ : Set (Finset (Fin n))).Intersecting := by
    rintro _ he _ he' hdisjoint
    simp only [ℱ, Finset.mem_coe, Finset.mem_image, Set.mem_toFinset] at he he'
    obtain ⟨e, he, rfl⟩ := he
    obtain ⟨e', he', rfl⟩ := he'
    exact hintersecting he he'
      (Set.disjoint_toFinset.mp hdisjoint)
  have hsize : (ℱ : Set (Finset (Fin n))).Sized r := by
    rintro _ he
    simp only [ℱ, Finset.mem_coe, Finset.mem_image, Set.mem_toFinset] at he
    obtain ⟨e, he, rfl⟩ := he
    simpa only [← Set.ncard_eq_toFinset_card'] using huniform e he
  have hinj : Function.Injective (fun e : Set (Fin n) ↦ e.toFinset) :=
    fun _ _ ↦ Set.toFinset_inj.mp
  have hbound := Finset.erdos_ko_rado hℱ hsize
    ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by simpa [Nat.mul_comm] using hn))
  simpa only [ℱ, Finset.card_image_of_injective _ hinj,
    ← Set.ncard_eq_toFinset_card'] using hbound

/-- The sharp pointwise EKR upper bound for positive-uniformity hypergraphs. -/
theorem edgeSet_ncard_le_of_no_two_matching {n r : ℕ} (H : Hypergraph (Fin n))
    (hr : 0 < r) (hn : 2 * r ≤ n)
    (huniform : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hmatching : ¬ ∃ M ⊆ H.edgeSet, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ (n - 1).choose (r - 1) := by
  apply intersecting_ncard_le_choose (intersecting_of_no_two_matching ?_ hmatching) huniform hn
  intro e he
  exact (Set.ncard_pos (Set.toFinite e)).mp (by rw [huniform e he]; exact hr)

/-- Pascal's identity expresses the size of a star as the second term for `k = 2`. -/
theorem second_term_two_eq (n r : ℕ) (hn : 2 ≤ n) (hr : 0 < r) :
    n.choose r - (n - 2 + 1).choose r = (n - 1).choose (r - 1) := by
  have hsub : n - 2 + 1 = n - 1 := by omega
  rw [hsub, Nat.choose_eq_choose_pred_add (by omega) hr, Nat.add_sub_cancel_right]

/-- For `n ≥ 2*r` and `r > 0`, stars attain the EKR upper bound. -/
theorem f_two (n r : ℕ) (hr : 0 < r) (hn : 2 * r ≤ n) :
    f n r 2 = (n - 1).choose (r - 1) := by
  apply le_antisymm
  · exact f_le_of_edgeSet_ncard_le (fun H _ huniform hmatching ↦
      edgeSet_ncard_le_of_no_two_matching H hr hn huniform hmatching)
  · have hn' : 2 ≤ n := by omega
    simpa only [second_term_two_eq n r hn' hr] using
      second_term_le_f n r 2 (by decide) hn'

/-- The asserted formula for `k = 2`, including the endpoint `n = 2*r - 1`. -/
theorem f_two_eq_max (r : ℕ) (hr : 0 < r) (n : ℕ) (hn : r * 2 - 1 ≤ n) :
    f n r 2 = max ((r * 2 - 1).choose r)
      (n.choose r - (n - 2 + 1).choose r) := by
  by_cases hboundary : n = r * 2 - 1
  · subst n
    exact f_at_mul_sub_one_eq_max r 2 hr (by decide)
  have hn' : 2 * r ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  apply le_antisymm
  · rw [f_two n r hr hn', ← second_term_two_eq n r hn2 hr]
    exact le_max_right _ _
  · exact max_le (first_term_le_f r hr n 2 (by decide) hn)
      (second_term_le_f n r 2 (by decide) hn2)

/- Exact case: `n = r*k`, by double counting labelled partitions. -/

/-- The `i`th block of a labelled partition into `k` blocks of size `r`. -/
def partitionBlock {n r k : ℕ} (P : (Fin r × Fin k) ≃ Fin n) (i : Fin k) :
    Set (Fin n) := Set.range (fun j : Fin r ↦ P (j, i))

/-- Every block of a labelled partition has size `r`. -/
theorem partitionBlock_ncard {n r k : ℕ} (P : (Fin r × Fin k) ≃ Fin n) (i : Fin k) :
    (partitionBlock P i).ncard = r := by
  have hinj : Function.Injective (fun j : Fin r ↦ P (j, i)) := by
    intro a b hab
    exact congrArg Prod.fst (P.injective hab)
  simpa [partitionBlock] using Set.ncard_range_of_injective hinj

/-- The blocks of a labelled partition are pairwise disjoint. -/
theorem partitionBlocks_pairwiseDisjoint {n r k : ℕ} (P : (Fin r × Fin k) ≃ Fin n) :
    (Set.range (partitionBlock P)).PairwiseDisjoint id := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  apply Set.disjoint_left.mpr
  rintro x ⟨a, ha⟩ ⟨b, hb⟩
  have hij : i = j := congrArg Prod.snd (P.injective (ha.trans hb.symm))
  exact hne (congrArg (partitionBlock P) hij)

/-- Positive-sized blocks have distinct labels. -/
theorem partitionBlock_injective {n r k : ℕ} (P : (Fin r × Fin k) ≃ Fin n)
    (hr : 0 < r) : Function.Injective (partitionBlock P) := by
  intro i j hij
  have hmem : P (⟨0, hr⟩, i) ∈ partitionBlock P j := by
    rw [← hij]
    exact ⟨⟨0, hr⟩, rfl⟩
  obtain ⟨a, ha⟩ := hmem
  exact (congrArg Prod.snd (P.injective ha)).symm

/-- There are exactly `k` blocks when their common size is positive. -/
theorem partitionBlocks_ncard {n r k : ℕ} (P : (Fin r × Fin k) ≃ Fin n)
    (hr : 0 < r) : (Set.range (partitionBlock P)).ncard = k := by
  simpa using Set.ncard_range_of_injective (partitionBlock_injective P hr)

/-- Relabelling vertices relabels each block by the same permutation. -/
theorem partitionBlock_trans {n r k : ℕ} (P : (Fin r × Fin k) ≃ Fin n)
    (σ : Equiv.Perm (Fin n)) (i : Fin k) :
    partitionBlock (P.trans σ) i = σ '' partitionBlock P i := by
  ext x
  simp [partitionBlock, Equiv.eq_symm_apply]

/-- Any two equally sized subsets of a finite type differ by a permutation. -/
theorem exists_perm_image_eq_of_ncard_eq {α : Type*} [Fintype α] {s t : Set α}
    (hcard : s.ncard = t.ncard) : ∃ σ : Equiv.Perm α, σ '' s = t := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq s.toFinset t.toFinset
    (by simpa only [← Set.ncard_eq_toFinset_card'] using hcard)
  refine ⟨σ, ?_⟩
  simpa only [Finset.coe_map, Equiv.coe_toEmbedding, Set.coe_toFinset] using
    congrArg (fun a : Finset α ↦ (a : Set α)) hσ

/-- All `r`-sets occur in the same number of labelled partitions.
This is the symmetry step of the double count; no explicit factorial count is needed. -/
theorem card_partitions_containing_eq {n r k : ℕ} {s t : Set (Fin n)}
    (hcard : s.ncard = t.ncard) :
    (Finset.univ.filter (fun P : (Fin r × Fin k) ≃ Fin n ↦
      s ∈ Set.range (partitionBlock P))).card =
    (Finset.univ.filter (fun P : (Fin r × Fin k) ≃ Fin n ↦
      t ∈ Set.range (partitionBlock P))).card := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_image_eq_of_ncard_eq hcard
  apply Finset.card_equiv ((Equiv.refl (Fin r × Fin k)).equivCongr σ)
  intro P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.equivCongr_refl_left,
    Set.mem_range, partitionBlock_trans, ← hσ, σ.injective.image_injective.eq_iff]

/-- A family without a `k`-matching omits at least one block of every labelled partition. -/
theorem ncard_partitionBlocks_inter_lt {n r k : ℕ} (P : (Fin r × Fin k) ≃ Fin n)
    (hr : 0 < r) {𝒜 : Set (Set (Fin n))}
    (hmatching : ¬ ∃ M ⊆ 𝒜, M.ncard = k ∧ M.PairwiseDisjoint id) :
    (Set.range (partitionBlock P) ∩ 𝒜).ncard < k := by
  by_contra h
  have heq : Set.range (partitionBlock P) ∩ 𝒜 = Set.range (partitionBlock P) :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (by rw [partitionBlocks_ncard P hr]; omega)
  apply hmatching
  exact ⟨Set.range (partitionBlock P), (Set.inter_eq_left.mp heq),
    partitionBlocks_ncard P hr, partitionBlocks_pairwiseDisjoint P⟩

/-- Counting incidences of edges with labelled partitions gives the matching-density bound
at `n = r*k`: at most a `(k-1)/k` fraction of all `r`-sets can be edges. -/
theorem uniform_ncard_mul_le_of_no_matching {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {𝒜 : Set (Set (Fin (r * k)))} (huniform : ∀ e ∈ 𝒜, e.ncard = r)
    (hmatching : ¬ ∃ M ⊆ 𝒜, M.ncard = k ∧ M.PairwiseDisjoint id) :
    𝒜.ncard * k ≤ (r * k).choose r * (k - 1) := by
  classical
  let Part := (Fin r × Fin k) ≃ Fin (r * k)
  let U : Set (Set (Fin (r * k))) := {e | e.ncard = r}
  let R : Set (Fin (r * k)) → Part → Prop :=
    fun e P ↦ e ∈ Set.range (partitionBlock P)
  let e₀ := partitionBlock (finProdFinEquiv : Part) ⟨0, hk⟩
  let m := (Finset.univ.filter (R e₀)).card
  have hU : U.ncard = (r * k).choose r := by
    simpa [U] using Set.ncard_powerset_ncard
      (Set.toFinite (Set.univ : Set (Fin (r * k)))) r
  have hdegree (e : Set (Fin (r * k))) (he : e ∈ U) :
      (Finset.bipartiteAbove R Finset.univ e).card = m := by
    exact card_partitions_containing_eq
      (he.trans (partitionBlock_ncard (finProdFinEquiv : Part) ⟨0, hk⟩).symm)
  have hfull (P : Part) : (Finset.bipartiteBelow R U.toFinset P).card = k := by
    have heq : Finset.bipartiteBelow R U.toFinset P =
        (Set.range (partitionBlock P)).toFinset := by
      ext e
      simp only [Finset.mem_bipartiteBelow, Set.mem_toFinset]
      constructor
      · exact And.right
      · intro he
        refine ⟨?_, he⟩
        obtain ⟨i, rfl⟩ := he
        exact partitionBlock_ncard P i
    rw [heq, ← Set.ncard_eq_toFinset_card']
    exact partitionBlocks_ncard P hr
  have hrestricted (P : Part) :
      (Finset.bipartiteBelow R 𝒜.toFinset P).card ≤ k - 1 := by
    have heq : Finset.bipartiteBelow R 𝒜.toFinset P =
        (Set.range (partitionBlock P) ∩ 𝒜).toFinset := by
      ext e
      simp [Finset.bipartiteBelow, R, and_comm]
    rw [heq, ← Set.ncard_eq_toFinset_card']
    have := ncard_partitionBlocks_inter_lt P hr hmatching
    omega
  have htotal := Finset.card_mul_eq_card_mul R (s := U.toFinset) (t := Finset.univ)
    (fun e he ↦ hdegree e (Set.mem_toFinset.mp he)) (fun P _ ↦ hfull P)
  have hcount := Finset.card_mul_le_card_mul R (s := 𝒜.toFinset) (t := Finset.univ)
    (fun e he ↦ (hdegree e (huniform e (Set.mem_toFinset.mp he))).ge)
    (fun P _ ↦ hrestricted P)
  simp only [← Set.ncard_eq_toFinset_card', Finset.card_univ, hU] at htotal hcount
  have hPpos : 0 < Fintype.card Part := Fintype.card_pos_iff.mpr ⟨finProdFinEquiv⟩
  have hm : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    have hpos := Nat.mul_pos hPpos hk
    rw [hm0, Nat.mul_zero] at htotal
    omega
  apply Nat.le_of_mul_le_mul_right (c := m) ?_ hm
  calc
    (𝒜.ncard * k) * m = (𝒜.ncard * m) * k := by ac_rfl
    _ ≤ (Fintype.card Part * (k - 1)) * k := Nat.mul_le_mul_right k hcount
    _ = (Fintype.card Part * k) * (k - 1) := by ac_rfl
    _ = ((r * k).choose r * m) * (k - 1) := by rw [htotal]
    _ = ((r * k).choose r * (k - 1)) * m := by ac_rfl

/-- The density bound at `n = r*k` is precisely the first proposed extremal value. -/
theorem choose_mul_sub_one_identity (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    (r * k).choose r * (k - 1) = (r * k - 1).choose r * k := by
  have hpascal := Nat.choose_eq_choose_pred_add (Nat.mul_pos hr hk) hr
  have hmultiple : (r * k).choose r = (r * k - 1).choose (r - 1) * k := by
    simpa [Nat.mul_comm] using Nat.choose_mul_right (m := k) hr.ne'
  have hpascal_mul : (r * k).choose r * k =
      (r * k - 1).choose (r - 1) * k + (r * k - 1).choose r * k := by
    rw [hpascal, Nat.add_mul]
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, hpascal_mul, hmultiple,
    Nat.add_sub_cancel_left]

/-- The sharp pointwise bound for hypergraphs on exactly `r*k` vertices. -/
theorem edgeSet_ncard_le_at_mul {r k : ℕ} (H : Hypergraph (Fin (r * k)))
    (hr : 0 < r) (hk : 0 < k)
    (huniform : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hmatching : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ (r * k - 1).choose r := by
  have hbound := uniform_ncard_mul_le_of_no_matching hr hk huniform hmatching
  rw [choose_mul_sub_one_identity r k hr hk] at hbound
  exact Nat.le_of_mul_le_mul_right hbound hk

/-- The first construction is optimal also on exactly `r*k` vertices. -/
theorem f_at_mul (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    f (r * k) r k = (r * k - 1).choose r := by
  apply le_antisymm
  · exact f_le_of_edgeSet_ncard_le (fun H _ huniform hmatching ↦
      edgeSet_ncard_le_at_mul H hr hk huniform hmatching)
  · exact first_term_le_f r hr (r * k) k hk (Nat.sub_le _ _)

/-- The full asserted formula at `n = r*k`, with only `r > 0` and `k > 0`. -/
theorem f_at_mul_eq_max (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    f (r * k) r k = max ((r * k - 1).choose r)
      ((r * k).choose r - (r * k - k + 1).choose r) := by
  apply le_antisymm
  · rw [f_at_mul r k hr hk]
    exact le_max_left _ _
  · apply max_le
    · exact first_term_le_f r hr (r * k) k hk (Nat.sub_le _ _)
    · apply second_term_le_f (r * k) r k hk
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right k hr

/- Reduction to the remaining pointwise upper bound. -/

/-- The exact cases and the lower bound reduce the full formula to a pointwise upper bound
only for `r ≥ 3`, `k ≥ 3`, and `n > r*k`. This does not establish that remaining bound. -/
theorem f_eq_of_remaining_upper_bound
    (hupper : ∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 3 ≤ k → r * k < n →
      ∀ H : Hypergraph (Fin n),
        H.vertexSet = Set.univ →
        (∀ e ∈ H.edgeSet, e.ncard = r) →
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
        H.edgeSet.ncard ≤ max ((r * k - 1).choose r)
          (n.choose r - (n - k + 1).choose r))
    (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  have hrpos : 0 < r := by omega
  by_cases hk1 : k = 1
  · subst k
    exact f_one_eq_max r hrpos n
  by_cases hk2 : k = 2
  · subst k
    exact f_two_eq_max r hrpos n hrk
  by_cases hn : n ≤ r * k
  · have hboundary : n = r * k - 1 ∨ n = r * k := by omega
    rcases hboundary with rfl | rfl
    · exact f_at_mul_sub_one_eq_max r k hrpos hk
    · exact f_at_mul_eq_max r k hrpos hk
  exact f_eq_of_edgeSet_ncard_le r hr n k hk hrk
    (hupper r hr n k (by omega) (by omega))

/-- The full formula is equivalent to the pointwise upper bound in precisely the remaining
range. Both statements are written out, without relying on any admitted declaration. -/
theorem f_eq_iff_remaining_upper_bound :
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 3 ≤ k → r * k < n →
      ∀ H : Hypergraph (Fin n),
        H.vertexSet = Set.univ →
        (∀ e ∈ H.edgeSet, e.ncard = r) →
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
        H.edgeSet.ncard ≤ max ((r * k - 1).choose r)
          (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro hfull r hr n k hk hn H hvertices huniform hmatching
    exact (edgeSet_ncard_le_f H hvertices huniform hmatching).trans_eq
      (hfull r hr n k (by omega) (by omega))
  · exact f_eq_of_remaining_upper_bound

/- Sharp large-n values and reduction to a finite window in `n`. -/

/-- The sharp pointwise upper bound at the threshold `r²(r-1)(k-1)² + 1`. -/
theorem edgeSet_ncard_le_of_large_n (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hlarge : r ^ 2 * (r - 1) * (k - 1) ^ 2 + 1 ≤ n) (H : Hypergraph (Fin n))
    (huniform : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hmatching : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ n.choose r - (n - k + 1).choose r :=
  EMCLargeN.hypergraph_large_n_upper_bound r hr n k hk hlarge H huniform hmatching

/-- The existing hitting-set construction is optimal throughout the large-n range. -/
theorem f_eq_second_term_of_large_n (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hlarge : r ^ 2 * (r - 1) * (k - 1) ^ 2 + 1 ≤ n) :
    f n r k = n.choose r - (n - k + 1).choose r := by
  apply le_antisymm
  · exact f_le_of_edgeSet_ncard_le (fun H _ huniform hmatching ↦
      edgeSet_ncard_le_of_large_n r hr n k hk hlarge H huniform hmatching)
  · apply second_term_le_f n r k hk
    by_cases hk1 : k = 1
    · subst k
      simpa using hlarge
    · have hkn := (EMCLargeN.large_sizes hr (by omega) hlarge).2
      omega

/-- The original max formula in the large-n range, including `k = 1` and `n < r`. -/
theorem f_eq_max_of_large_n (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hlarge : r ^ 2 * (r - 1) * (k - 1) ^ 2 + 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  by_cases hk1 : k = 1
  · subst k
    exact f_one_eq_max r (by omega) n
  have hnk := EMCLargeN.large_product_size hr (by omega) hlarge
  have hfirst := first_term_le_f r (by omega) n k hk (by omega)
  have hf := f_eq_second_term_of_large_n r hr n k hk hlarge
  rw [hf] at hfirst
  rw [hf, max_eq_right hfirst]

/-- It suffices to prove the remaining pointwise upper bound for `r ≥ 3`, `k ≥ 3`,
and `r*k < n ≤ r²(r-1)(k-1)²`. This finite window in `n` is not proved here. -/
theorem f_eq_of_finite_window_upper_bound
    (hupper : ∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 3 ≤ k → r * k < n →
      n ≤ r ^ 2 * (r - 1) * (k - 1) ^ 2 →
      ∀ H : Hypergraph (Fin n),
        H.vertexSet = Set.univ →
        (∀ e ∈ H.edgeSet, e.ncard = r) →
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
        H.edgeSet.ncard ≤ max ((r * k - 1).choose r)
          (n.choose r - (n - k + 1).choose r))
    (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  refine f_eq_of_remaining_upper_bound ?_ r hr n k hk hrk
  intro r hr n k hk hn H hvertices huniform hmatching
  by_cases hlarge : r ^ 2 * (r - 1) * (k - 1) ^ 2 + 1 ≤ n
  · exact (edgeSet_ncard_le_of_large_n r hr n k (by omega) hlarge H huniform hmatching).trans
      (le_max_right _ _)
  · exact hupper r hr n k hk hn (by omega) H hvertices huniform hmatching

/-- The full original formula is equivalent to the upper bound only in the stated finite
window for each `(r,k)`. Neither direction uses either admitted declaration. -/
theorem f_eq_iff_finite_window_upper_bound :
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 3 ≤ k → r * k < n →
      n ≤ r ^ 2 * (r - 1) * (k - 1) ^ 2 →
      ∀ H : Hypergraph (Fin n),
        H.vertexSet = Set.univ →
        (∀ e ∈ H.edgeSet, e.ncard = r) →
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
        H.edgeSet.ncard ≤ max ((r * k - 1).choose r)
          (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro hfull r hr n k hk hn _ H hvertices huniform hmatching
    exact (edgeSet_ncard_le_f H hvertices huniform hmatching).trans_eq
      (hfull r hr n k (by omega) (by omega))
  · exact f_eq_of_finite_window_upper_bound

/- Linear large-n values and the smaller exact remaining window. -/

/-- The sharp pointwise upper bound at the threshold `(r²+1)(r-1)(k-1) + 1`. -/
theorem edgeSet_ncard_le_of_linear_large_n (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hlarge : (r ^ 2 + 1) * (r - 1) * (k - 1) + 1 ≤ n) (H : Hypergraph (Fin n))
    (huniform : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hmatching : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ n.choose r - (n - k + 1).choose r :=
  EMCLargeN.hypergraph_linear_large_n_upper_bound r hr n k hk hlarge H huniform hmatching

/-- The existing hitting-set construction is optimal throughout the linear large-n range. -/
theorem f_eq_second_term_of_linear_large_n (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hlarge : (r ^ 2 + 1) * (r - 1) * (k - 1) + 1 ≤ n) :
    f n r k = n.choose r - (n - k + 1).choose r := by
  apply le_antisymm
  · exact f_le_of_edgeSet_ncard_le (fun H _ huniform hmatching ↦
      edgeSet_ncard_le_of_linear_large_n r hr n k hk hlarge H huniform hmatching)
  · apply second_term_le_f n r k hk
    by_cases hk1 : k = 1
    · subst k
      simpa using hlarge
    · have hkn := (EMCLargeN.linear_sizes hr (by omega) hlarge).2
      omega

/-- The original max formula in the linear large-n range, including `k = 1` and `n < r`. -/
theorem f_eq_max_of_linear_large_n (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hlarge : (r ^ 2 + 1) * (r - 1) * (k - 1) + 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  by_cases hk1 : k = 1
  · subst k
    exact f_one_eq_max r (by omega) n
  have hnk := EMCLargeN.linear_product_size hr (by omega) hlarge
  have hfirst := first_term_le_f r (by omega) n k hk (by omega)
  have hf := f_eq_second_term_of_linear_large_n r hr n k hk hlarge
  rw [hf] at hfirst
  rw [hf, max_eq_right hfirst]

/-- It suffices to prove the remaining pointwise upper bound for `r ≥ 3`, `k ≥ 3`,
and `r*k < n ≤ (r²+1)(r-1)(k-1)`. This finite window in `n` is not proved here. -/
theorem f_eq_of_linear_window_upper_bound
    (hupper : ∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 3 ≤ k → r * k < n →
      n ≤ (r ^ 2 + 1) * (r - 1) * (k - 1) →
      ∀ H : Hypergraph (Fin n),
        H.vertexSet = Set.univ →
        (∀ e ∈ H.edgeSet, e.ncard = r) →
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
        H.edgeSet.ncard ≤ max ((r * k - 1).choose r)
          (n.choose r - (n - k + 1).choose r))
    (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  refine f_eq_of_remaining_upper_bound ?_ r hr n k hk hrk
  intro r hr n k hk hn H hvertices huniform hmatching
  by_cases hlarge : (r ^ 2 + 1) * (r - 1) * (k - 1) + 1 ≤ n
  · exact (edgeSet_ncard_le_of_linear_large_n r hr n k (by omega) hlarge H huniform hmatching).trans
      (le_max_right _ _)
  · exact hupper r hr n k hk hn (by omega) H hvertices huniform hmatching

/-- The full original formula is equivalent to the upper bound only in the stated finite
window for each `(r,k)`. Neither direction uses either admitted declaration. -/
theorem f_eq_iff_linear_window_upper_bound :
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 3 ≤ k → r * k < n →
      n ≤ (r ^ 2 + 1) * (r - 1) * (k - 1) →
      ∀ H : Hypergraph (Fin n),
        H.vertexSet = Set.univ →
        (∀ e ∈ H.edgeSet, e.ncard = r) →
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
        H.edgeSet.ncard ≤ max ((r * k - 1).choose r)
          (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro hfull r hr n k hk hn _ H hvertices huniform hmatching
    exact (edgeSet_ncard_le_f H hvertices huniform hmatching).trans_eq
      (hfull r hr n k (by omega) (by omega))
  · exact f_eq_of_linear_window_upper_bound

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
