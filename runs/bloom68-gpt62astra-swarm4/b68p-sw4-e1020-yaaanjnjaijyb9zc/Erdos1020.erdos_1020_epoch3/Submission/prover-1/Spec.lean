import FormalConjecturesUtil
import Submission.Shift
import Submission.Partition
import Submission.Greedy
import Submission.TripleBridge
import Submission.TripleLocalCertified
import Submission.TripleSmall
import Submission.KG3Critical
import Submission.RankFour
import Submission.Window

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

section Bounds

open Set

private abbrev rSubsets {α : Type*} (S : Set α) (r : ℕ) : Set (Set α) :=
  {e ⊆ S | e.ncard = r}

private lemma ncard_rSubsets {α : Type*} [Finite α] (S : Set α) (r : ℕ) :
    (rSubsets S r).ncard = S.ncard.choose r :=
  ncard_powerset_ncard S.toFinite r

/-- There are at most `n.choose r` edges in any `r`-uniform family. -/
lemma ncard_le_choose_of_uniform {n r : ℕ} {E : Set (Set (Fin n))}
    (hu : ∀ e ∈ E, e.ncard = r) : E.ncard ≤ n.choose r := by
  have h : E ⊆ rSubsets univ r := fun e he ↦ ⟨e.subset_univ, hu e he⟩
  simpa [ncard_rSubsets] using ncard_le_ncard h

/-- Any uniform family with no `k`-matching witnesses a lower bound for `f`. -/
lemma le_f_of_family {n r k : ℕ} (E : Set (Set (Fin n))) (hu : ∀ e ∈ E, e.ncard = r)
    (hM : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) : E.ncard ≤ f n r k := by
  unfold f
  apply le_csSup
  · refine ⟨n.choose r, ?_⟩
    rintro _ ⟨H, -, hH, -, rfl⟩
    exact ncard_le_choose_of_uniform hH
  · exact ⟨⟨univ, E, fun {_} _ ↦ subset_univ _⟩, rfl, hu, hM, rfl⟩

/-- To bound `f` from above it suffices to bound each admissible edge family. -/
lemma f_le_of_forall_family {n r k b : ℕ}
    (h : ∀ E : Set (Set (Fin n)), (∀ e ∈ E, e.ncard = r) →
      (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) → E.ncard ≤ b) :
    f n r k ≤ b := by
  unfold f
  apply csSup_le'
  rintro _ ⟨H, -, hu, hM, rfl⟩
  exact h H.edgeSet hu hM

lemma f_le_choose (n r k : ℕ) : f n r k ≤ n.choose r :=
  f_le_of_forall_family fun _ hu _ ↦ ncard_le_choose_of_uniform hu

/-- If each edge of a matching uses at least `q` vertices of `S`, then `S` contains
at least `q` vertices per edge. -/
lemma matching_mul_le_ncard {α : Type*} [Finite α] {M : Set (Set α)} {S : Set α} {q : ℕ}
    (hd : M.PairwiseDisjoint id) (hq : ∀ e ∈ M, q ≤ (e ∩ S).ncard) :
    q * M.ncard ≤ S.ncard := by
  classical
  have hfin := M.toFinite
  have hd' : M.PairwiseDisjoint (fun e ↦ e ∩ S) := hd.mono fun _ ↦ inter_subset_left
  have hsum := hfin.ncard_biUnion (fun e _ ↦ (e ∩ S).toFinite) hd'
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
  calc
    q * M.ncard = ∑ _e ∈ hfin.toFinset, q := by
      simp [ncard_eq_toFinset_card M hfin, Nat.mul_comm]
    _ ≤ ∑ e ∈ hfin.toFinset, (e ∩ S).ncard :=
      Finset.sum_le_sum fun e he ↦ hq e (hfin.mem_toFinset.mp he)
    _ = (⋃ e ∈ M, e ∩ S).ncard := hsum.symm
    _ ≤ S.ncard := ncard_le_ncard (iUnion₂_subset fun _ _ ↦ inter_subset_right)

/-- All `r`-subsets of a fixed `m`-set are allowed when `m < r * k`. -/
lemma choose_le_f_of_lt_mul {m n r k : ℕ} (hmn : m ≤ n) (hm : m < r * k) :
    m.choose r ≤ f n r k := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Set (Fin n))) (n := m)
    (by simpa using hmn)
  rw [← hS, ← ncard_rSubsets]
  apply le_f_of_family _ fun _ he ↦ he.2
  rintro ⟨M, hM, hc, hd⟩
  have hq (e : Set (Fin n)) (he : e ∈ M) : r ≤ (e ∩ S).ncard := by
    obtain ⟨heS, her⟩ := hM he
    rw [inter_eq_left.mpr heS, her]
  have h := matching_mul_le_ncard hd hq
  rw [hc, hS] at h
  exact hm.not_ge h

lemma f_clique_lower_bound {n r k : ℕ} (hr : 0 < r) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    (r * k - 1).choose r ≤ f n r k :=
  choose_le_f_of_lt_mul hrk (Nat.sub_lt (Nat.mul_pos hr hk) Nat.zero_lt_one)

/-- All `r`-subsets meeting a fixed cover of size at most `k - 1` are allowed. -/
lemma f_cover_lower_bound (n r k : ℕ) (hk : 0 < k) :
    n.choose r - (n - k + 1).choose r ≤ f n r k := by
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Set (Fin n)))
    (n := min n (k - 1)) (by simp)
  let E := rSubsets (univ : Set (Fin n)) r \ rSubsets Cᶜ r
  have hE : E.ncard ≤ f n r k := by
    apply le_f_of_family _ fun _ he ↦ he.1.2
    rintro ⟨M, hM, hc, hd⟩
    have hq (e : Set (Fin n)) (he : e ∈ M) : 1 ≤ (e ∩ C).ncard := by
      apply (ncard_pos (e ∩ C).toFinite).mpr
      apply not_disjoint_iff_nonempty_inter.mp
      intro hdC
      exact (hM he).2 ⟨hdC.le_compl_right, (hM he).1.2⟩
    have h := matching_mul_le_ncard hd hq
    rw [one_mul, hc, hC] at h
    omega
  have hsub : rSubsets Cᶜ r ⊆ rSubsets (univ : Set (Fin n)) r :=
    fun e he ↦ ⟨e.subset_univ, he.2⟩
  dsimp only [E] at hE
  rw [ncard_sdiff hsub, ncard_rSubsets, ncard_rSubsets, ncard_compl, hC] at hE
  simp only [ncard_univ, Nat.card_fin] at hE
  exact (Nat.sub_le_sub_left (Nat.choose_le_choose r (by omega : n - min n (k - 1) ≤ n - k + 1))
    _).trans hE

/-- The two extremal constructions give the lower-bound direction of the conjecture. -/
theorem f_max_lower_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k :=
  max_le (f_clique_lower_bound (by omega) hk hrk) (f_cover_lower_bound n r k hk)

/-- If there is not enough room for a `k`-matching, the complete uniform family is optimal. -/
lemma f_eq_choose_of_lt_mul {n r k : ℕ} (hn : n < r * k) : f n r k = n.choose r :=
  le_antisymm (f_le_choose n r k) (choose_le_f_of_lt_mul le_rfl hn)

/-- The conjectured equality at the lower endpoint `n = r * k - 1`. -/
theorem f_eq_max_at_boundary {n r k : ℕ} (hr : 0 < r) (hk : 0 < k) (hn : n = r * k - 1) :
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  subst n
  rw [max_eq_left (Nat.sub_le _ _)]
  exact f_eq_choose_of_lt_mul (Nat.sub_lt (Nat.mul_pos hr hk) Nat.zero_lt_one)

/-- Any single edge would itself constitute a matching of size one. -/
lemma f_one (n r : ℕ) : f n r 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply f_le_of_forall_family
  intro E _ hM
  have hE : E = ∅ := eq_empty_of_forall_notMem fun e he ↦
    hM ⟨{e}, singleton_subset_iff.mpr he, ncard_singleton e, pairwiseDisjoint_singleton e id⟩
  simp [hE]

/-- The conjectured equality for `k = 1`, in fact without a lower bound on `n`. -/
theorem f_eq_max_k_one (n r : ℕ) (hr : 0 < r) :
    f n r 1 = max ((r * 1 - 1).choose r) (n.choose r - (n - 1 + 1).choose r) := by
  have h₁ := Nat.choose_eq_zero_of_lt (Nat.sub_lt hr Nat.zero_lt_one)
  have h₂ := Nat.choose_le_choose r (by omega : n ≤ n - 1 + 1)
  simp [f_one, h₁, Nat.sub_eq_zero_of_le h₂]

end Bounds

section Reduction

open Set

/-- Deleting and taking the link of the last vertex in a shifted family. -/
theorem f_succ_le_add {n r k : ℕ} (hr : 0 < r) (hroom : r * k ≤ n + 1) :
    f (n + 1) r k ≤ f n r k + f n (r - 1) k := by
  apply f_le_of_forall_family
  intro E hu hm
  obtain ⟨A, B, hA, hmA, hB, hmB, hc⟩ := Shift.exists_decomposition E hr hroom hu hm
  rw [← hc]
  exact Nat.add_le_add (le_f_of_family A hA hmA) (le_f_of_family B hB hmB)

lemma f_rank_one_le {n k : ℕ} : f n 1 k ≤ k - 1 := by
  apply f_le_of_forall_family
  intro E hu hm
  by_contra! hlt
  obtain ⟨M, hME, hc⟩ := exists_subset_card_eq (s := E) (n := k) (by omega)
  apply hm ⟨M, hME, hc, ?_⟩
  intro e he e' he' hne
  obtain ⟨x, rfl⟩ := ncard_eq_one.mp (hu e (hME he))
  obtain ⟨y, rfl⟩ := ncard_eq_one.mp (hu e' (hME he'))
  change Disjoint ({x} : Set _) {y}
  simpa using hne

private lemma choose_increase (r a b : ℕ) :
    a.choose (r+1) + b * a.choose r ≤ (a+b).choose (r+1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.succ_mul]
    have := Nat.choose_le_choose r (Nat.le_add_right a b)
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- Counting the edges meeting the cover exactly once suffices when `n` is
at least `rk - 1 + (k - 1)`. -/
lemma clique_le_cover_of_large {r k n : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hn : r*k - 1 + (k-1) ≤ n) :
    (r*k - 1).choose r ≤ n.choose r - (n - k + 1).choose r := by
  rcases k with _|k
  · omega
  rcases r with _|r
  · omega
  simp only [Nat.add_sub_cancel] at hn ⊢
  have hN : 0 < (r+1)*(k+1) := Nat.mul_pos (by omega) (by omega)
  by_cases hkn : k+1 ≤ n
  · have he : (r+1)*(k+1)-1 - r = k*(r+1) := by
      rw [Nat.mul_comm (r+1) (k+1), Nat.succ_mul]; omega
    have hcl : ((r+1)*(k+1)-1).choose (r+1) = k * ((r+1)*(k+1)-1).choose r := by
      apply Nat.eq_of_mul_eq_mul_right (m := r+1) (by omega)
      rw [Nat.choose_succ_right_eq, he]; ring
    have hbase : (r+1)*(k+1)-1 ≤ n - (k+1) + 1 := by omega
    have hlin := Nat.mul_le_mul_left k (Nat.choose_le_choose r hbase)
    have hex := choose_increase r (n-(k+1)+1) k
    rw [show n - (k+1) + 1 + k = n by omega] at hex
    omega
  · have hk₀ : k = 0 := by
      rw [Nat.succ_mul] at hn
      omega
    subst k
    simp

private lemma cover_pascal {k n r : ℕ} (hkn : k ≤ n) (hk : 1 ≤ k) :
    n.choose r - (n - k + 1).choose r + (n.choose (r+1) - (n-k+1).choose (r+1)) =
    (n+1).choose (r+1) - (n+1-k+1).choose (r+1) := by
  rw [show n+1-k+1 = (n-k+1)+1 by omega, Nat.choose_succ_succ n r, Nat.choose_succ_succ (n-k+1) r]
  simp only [Nat.succ_eq_add_one]
  have h := Nat.choose_le_choose r (show n-k+1 ≤ n by omega)
  have h' := Nat.choose_le_choose (r+1) (show n-k+1 ≤ n by omega)
  omega

/-- A global sharp upper bound for fixed `k` follows from the near-perfect
cases for smaller ground sets. For each rank only `k - 1` consecutive values
of `n` starting at `rk` can require a nontrivial estimate. -/
theorem upper_bound_of_near_perfect (k : ℕ) (hk : 0 < k)
    (hbase : ∀ r n : ℕ, 2 ≤ r → r*k ≤ n → n ≤ r*k - 1 + (k-1) →
      f n r k ≤ max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r))
    (n r : ℕ) (hr : 0 < r) (hroom : r*k - 1 ≤ n) :
    f n r k ≤ max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r) := by
  by_cases hk₁ : k = 1
  · subst k
    exact (f_eq_max_k_one n r hr).le
  have hk₂ : 2 ≤ k := by omega
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    by_cases heq : n = r*k - 1
    · exact (f_eq_max_at_boundary hr hk heq).le
    have hn : r*k ≤ n := by omega
    have hkn : k ≤ n := by
      have := Nat.mul_le_mul_right k hr
      omega
    by_cases hr₁ : r = 1
    · subst r
      apply le_trans f_rank_one_le (le_max_of_le_right ?_)
      simp only [Nat.choose_one_right]; omega
    by_cases hnear : n ≤ r*k - 1 + (k-1)
    · exact hbase r n (by omega) hn hnear
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      simp only [Nat.succ_eq_add_one] at *
      have hd : 0 < d := by omega
      have hsk : (d+1)*k = d*k+k := Nat.succ_mul ..
      have hrec := f_succ_le_add (r := d+1) (k := k) (n := n) (by omega) hn
      rw [Nat.add_sub_cancel] at hrec
      have hu := ih n (by omega) (d+1) (by omega) (by omega)
      have hd' := ih n (by omega) d hd (by omega)
      rw [max_eq_right (clique_le_cover_of_large (by omega : 0<d+1) hk (by omega))] at hu
      rw [max_eq_right (clique_le_cover_of_large hd hk (by omega))] at hd'
      have hp := cover_pascal (n := n) (r := d) (k := k) (by omega) hk
      exact le_max_of_le_right (by omega)

end Reduction

/-- The conjectured equality when `n = r * k`, so a `k`-matching would be perfect. -/
theorem f_eq_max_at_perfect {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k) (hn : n = r * k) :
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  subst n
  refine le_antisymm (le_max_of_le_left ?_) (f_max_lower_bound r hr _ k hk (Nat.sub_le _ _))
  exact f_le_of_forall_family (Partition.set_family_perfect (by omega) hk)

/-- For `k = 2` the near-perfect reduction only needs the perfect case at each rank. -/
theorem f_eq_max_k_two (n r : ℕ) (hr : 3 ≤ r) (hrk : r * 2 - 1 ≤ n) :
    f n r 2 = max ((r * 2 - 1).choose r) (n.choose r - (n - 2 + 1).choose r) := by
  refine le_antisymm (upper_bound_of_near_perfect 2 (by decide) ?_ n r (by omega) hrk)
    (f_max_lower_bound r hr n 2 (by decide) hrk)
  intro d m hd hlo hhi
  obtain rfl : m = d * 2 := by omega
  apply le_max_of_le_left
  exact f_le_of_forall_family (Partition.set_family_perfect (by omega) (by decide))

/-- On a sufficiently large ground set the family meeting a fixed `(k - 1)`-set is optimal. -/
theorem f_large_n {n r k : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    (hn : ((r - 1) * (r * r + 1) + 1) * (k - 1) + 1 ≤ n) :
    f n r k = n.choose r - (n - k + 1).choose r := by
  have hkn : k ≤ n := by
    rw [Nat.succ_mul] at hn
    omega
  exact le_antisymm (f_le_of_forall_family fun _ ↦ Greedy.set_family_large hr hk hkn hn)
    (f_cover_lower_bound n r k hk)

section GraphCase
open Set Shift

/-- A `k`-matching on the remaining `n` vertices uses at most `2*k` of them.
If `v` is universal and `2*k < n`, it can be matched to a free vertex. -/
private lemma extend_graph_matching {n k : ℕ} {α : Type*} [Finite α]
    {F : Set (Set α)} {D : Set (Set (Fin n))} {a : Fin n → α} {v : α}
    (ha : Function.Injective a) (hv : v ∉ range a) (hstar : ∀ x, {a x, v} ∈ F)
    (hu : Uniform D 2) (hmap : ∀ s ∈ D, a '' s ∈ F) (hroom : 2 * k < n) :
    HasMatching D k → HasMatching F (k + 1) := by
  classical
  rintro ⟨M, hM, hc, hd⟩
  let U := ⋃ s : M, s.val
  have hU : U.ncard ≤ 2 * k := calc
    _ ≤ ∑ s : M, s.val.ncard := ncard_iUnion_le_of_fintype _
    _ = _ := by
      have h (s : M) : s.val.ncard = 2 := hu _ (hM s.property)
      simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, fintypeCard_eq_ncard,
        hc, Nat.cast_id, Nat.mul_comm]
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := U) (t := univ)
    (by simpa using hU.trans_lt hroom)
  have hv' (s : Set (Fin n)) : v ∉ a '' s := fun h ↦ hv (image_subset_range _ _ h)
  have hnew : {a x, v} ∉ image a '' M := by
    rintro ⟨s, -, heq⟩
    exact hv' s (by rw [heq]; simp)
  refine ⟨insert {a x, v} (image a '' M), insert_subset (hstar x)
    (image_subset_iff.mpr fun s hs ↦ hmap _ (hM hs)), ?_, ?_⟩
  · rw [ncard_insert_of_notMem hnew, ncard_image_of_injective _ ha.image_injective, hc]
  · have hd' : (image a '' M).PairwiseDisjoint id :=
      ha.image_injective.injOn.pairwiseDisjoint_image.mpr fun _ hs _ ht hne ↦
        disjoint_image_of_injective ha (hd hs ht hne)
    apply hd'.insert_of_notMem hnew
    rintro _ ⟨s, hs, rfl⟩
    change Disjoint (insert (a x) {v}) (a '' s)
    rw [disjoint_insert_left, disjoint_singleton_left]
    refine ⟨?_, hv' s⟩
    rintro ⟨z, hz, heq⟩
    exact hx (mem_iUnion_of_mem (⟨s, hs⟩ : M) (ha heq ▸ hz))

/-- Delete a universal vertex, losing at most `n` edges and reducing the forbidden
matching size by one. Swap it to the last position to use the deletion/link count. -/
private lemma graph_bound_of_universal {n k : ℕ} {F : Set (Set (Fin (n + 1)))}
    (hu : Uniform F 2) (hm : ¬ HasMatching F (k + 1)) (hroom : 2 * k < n)
    (v : Fin (n + 1)) (hstar : ∀ x ≠ v, {x, v} ∈ F) : F.ncard ≤ f n 2 k + n := by
  classical
  let p := Equiv.swap (Fin.last n) v
  have hp : p (Fin.last n) = v := Equiv.swap_apply_left ..
  let G := image p ⁻¹' F
  have hc : G.ncard = F.ncard := ncard_preimage_of_injective_subset_range
    p.injective.image_injective (by rw [p.surjective.image_surjective.range_eq]; exact subset_univ _)
  have hG : Uniform G 2 := fun s hs ↦ (ncard_image_of_injective s p.injective).symm.trans (hu _ hs)
  let a (x : Fin n) := p x.castSucc
  have ha : Function.Injective a := p.injective.comp (Fin.castSucc_injective n)
  have hv : v ∉ range a := fun ⟨x, hx⟩ ↦ x.castSucc_ne_last (p.injective (hx.trans hp.symm))
  have hmap (s : Set (Fin n)) (hs : s ∈ deletion G) : a '' s ∈ F := by
    change p '' (Fin.castSucc '' s) ∈ F at hs
    rwa [image_image] at hs
  have hmD : ¬ HasMatching (deletion G) k := fun h ↦ hm (extend_graph_matching ha hv
    (fun x ↦ hstar _ (fun hx ↦ hv ⟨x, hx⟩)) (uniform_deletion hG) hmap hroom h)
  have hdeg : (link G).ncard ≤ n := by
    simpa using ncard_le_choose_of_uniform (uniform_link hG)
  rw [← hc, ← ncard_deletion_add_ncard_link]
  exact Nat.add_le_add (le_f_of_family _ (uniform_deletion hG) hmD) hdeg

/-- After shifting, either the last vertex is isolated, or its neighbor is universal. -/
lemma f_rank_two_succ_le {n k : ℕ} (hroom : 2 * (k + 1) ≤ n + 1) :
    f (n + 1) 2 (k + 1) ≤ max (f n 2 (k + 1)) (f n 2 k + n) := by
  apply f_le_of_forall_family
  intro E hu hm
  obtain ⟨F, hc, hF, hmF, hs⟩ := exists_shifted (Fin.last n) hu hm
  rw [← hc]
  by_cases h : (link F).Nonempty
  · obtain ⟨s, hsF⟩ := h
    obtain ⟨v, rfl⟩ := ncard_eq_one.mp (uniform_link hF s hsF)
    change insert (Fin.last n) (Fin.castSucc '' {v}) ∈ F at hsF
    have he : {Fin.last n, v.castSucc} ∈ F := by simpa using hsF
    apply le_max_of_le_right (graph_bound_of_universal hF hmF (by omega) v.castSucc ?_)
    intro x hx
    exact insert_mem_of_shift_eq (hs x) (by simpa using v.castSucc_ne_last.symm)
      (by simpa using hx) he
  · have hem : link F = ∅ := not_nonempty_iff_eq_empty.mp h
    apply le_max_of_le_left
    rw [← ncard_deletion_add_ncard_link F, hem, ncard_empty, Nat.add_zero]
    exact le_f_of_family _ (uniform_deletion hF) fun hM ↦ hmF (hasMatching_of_deletion hM)

/-- Adding a universal vertex to either extremal candidate for `n,k` does not
exceed the larger candidate for `n+1,k+1`. -/
private lemma graph_step_max {n k : ℕ} (hk : 0 < k) (hroom : 2 * (k + 1) ≤ n + 1) :
    max ((2*k-1).choose 2) (n.choose 2 - (n-k+1).choose 2) + n ≤
      max ((2*(k+1)-1).choose 2) ((n+1).choose 2 - (n+1-(k+1)+1).choose 2) := by
  have hcov : n.choose 2 - (n-k+1).choose 2 + n =
      (n+1).choose 2 - (n+1-(k+1)+1).choose 2 := by
    rw [show n+1-(k+1)+1 = n-k+1 by omega, Nat.choose_succ_succ n 1, Nat.choose_one_right]
    have := Nat.choose_le_choose 2 (show n-k+1 ≤ n by omega)
    simp only [Nat.reduceSucc]
    omega
  rw [← max_add_add_right, hcov]
  refine max_le ?_ (le_max_right ..)
  by_cases hlarge : 2*k-1 + (k-1) ≤ n
  · apply le_max_of_le_right
    rw [← hcov]
    exact Nat.add_le_add_right (clique_le_cover_of_large (by decide : 0 < 2) hk hlarge) n
  · apply le_max_of_le_left
    rw [show 2*(k+1)-1 = (2*k-1+1)+1 by omega, Nat.choose_succ_succ _ 1,
      Nat.choose_succ_succ (2*k-1) 1, Nat.choose_one_right, Nat.choose_one_right]
    simp only [Nat.reduceSucc]
    omega

/-- Erdős–Gallai's graph matching bound, including the endpoint `n = 2*k - 1`. -/
theorem f_rank_two_le {n k : ℕ} (hk : 0 < k) (hn : 2 * k - 1 ≤ n) :
    f n 2 k ≤ max ((2 * k - 1).choose 2) (n.choose 2 - (n - k + 1).choose 2) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hk₁ : k = 1
    · subst k
      exact (f_eq_max_k_one n 2 (by decide)).le
    by_cases hb : n = 2 * k - 1
    · exact (f_eq_max_at_boundary (by decide : 0 < 2) hk hb).le
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hk' : 0 < k := by omega
    cases n with
    | zero => omega
    | succ n =>
      have hroom : 2 * (k + 1) ≤ n + 1 := by omega
      apply (f_rank_two_succ_le hroom).trans (max_le ?_ ?_)
      · apply (ih n (by omega) (k := k + 1) (by omega) (by omega)).trans (max_le_max_left _ ?_)
        exact (Nat.le_add_left ..).trans_eq (cover_pascal (n := n) (r := 1) (k := k + 1)
          (by omega) (by omega))
      · exact (Nat.add_le_add_right (ih n (by omega) (k := k) hk' (by omega)) n).trans
          (graph_step_max hk' hroom)

/-- Both extremal constructions are available, so the rank-two bound is sharp. -/
theorem f_eq_max_rank_two {n k : ℕ} (hk : 0 < k) (hn : 2 * k - 1 ≤ n) :
    f n 2 k = max ((2 * k - 1).choose 2) (n.choose 2 - (n - k + 1).choose 2) :=
  le_antisymm (f_rank_two_le hk hn)
    (max_le (f_clique_lower_bound (by decide : 0 < 2) hk hn) (f_cover_lower_bound n 2 k hk))

/-- The remaining near-perfect upper bounds only need to be supplied in ranks three and up. -/
theorem upper_bound_of_near_perfect_rank_three (k : ℕ) (hk : 0 < k)
    (hbase : ∀ r n : ℕ, 3 ≤ r → r*k ≤ n → n ≤ r*k - 1 + (k-1) →
      f n r k ≤ max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r))
    (n r : ℕ) (hr : 0 < r) (hroom : r*k - 1 ≤ n) :
    f n r k ≤ max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r) := by
  apply upper_bound_of_near_perfect k hk ?_ n r hr hroom
  intro d m hd hlo hhi
  by_cases h₂ : d = 2
  · subst d
    exact f_rank_two_le hk (by omega)
  · exact hbase d m (by omega) hlo hhi

end GraphCase

/-- A uniform matching-free cardinality bound in the finset representation
is equivalent to an upper bound on the extremal number in the hypergraph representation. -/
private theorem finsetBound_iff_f_le {n r k b : ℕ} :
    TripleBridge.FinsetBound n r k b ↔ f n r k ≤ b :=
  TripleBridge.finsetBound_iff.trans
    ⟨f_le_of_forall_family, fun hb E hu hm ↦ (le_f_of_family E hu hm).trans hb⟩

/-- At rank three, only the critical pair–triple inequality remains: ranks one
and two enter solely through their already-proved ordinary extremal bounds. -/
theorem f_rank_three_le_of_twoLayer {n k : ℕ} (hk : 3 ≤ k)
    (hP : LayerReduction.TwoLayer 3 k) (hn : 3*k-1 ≤ n) :
    f n 3 k ≤ max ((3*k-1).choose 3) (n.choose 3 - (n-k+1).choose 3) := by
  have star (m d : ℕ) (hm : k ≤ m) :
      Interpolate.B m (k-1) d = m.choose d - (m-k+1).choose d := by
    rw [Interpolate.B, show m - (k-1) = m-k+1 by omega]
  rw [← star n 3 (by omega), ← finsetBound_iff_f_le]
  apply TripleBridge.rank_three_bound (by omega) hP _ _ hn
  · exact finsetBound_iff_f_le.mpr f_rank_one_le
  · rw [finsetBound_iff_f_le, star (3*k-1) 2 (by omega)]
    exact f_rank_two_le (by omega) (by omega)

/-- The matching conjecture for triple systems, by trace interpolation and a checked
three-block certificate. -/
theorem f_eq_max_rank_three {n k : ℕ} (hk : 0 < k) (hn : 3 * k - 1 ≤ n) :
    f n 3 k = max ((3*k-1).choose 3) (n.choose 3 - (n-k+1).choose 3) := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ k by omega) with h|h
  · subst k; exact f_eq_max_k_one n 3 (by decide)
  rcases Nat.eq_or_lt_of_le (show 2 ≤ k by omega) with h|h
  · subst k; exact f_eq_max_k_two n 3 (by decide) hn
  apply le_antisymm _ (f_max_lower_bound 3 (by decide) n k hk hn)
  apply f_rank_three_le_of_twoLayer (by omega) _ hn
  by_cases he : k = 3
  · simpa [he] using TripleSmall.twoLayer_three_three
  · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
      TripleLocal.twoLayer (k-1) (by omega)

/-- With the constructions, shifting recurrence, graph case, and perfect endpoint,
only the strict near-perfect upper bounds (at surplus `1` through `k - 2`)
remain. This equivalence is independent of the conjecture declaration. -/
theorem conjecture_iff_near_upper :
    (∀ r : ℕ, 3 ≤ r → ∀ n k : ℕ, 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)) ↔
    (∀ r k n : ℕ, 3 ≤ r → 3 ≤ k → r*k < n → n ≤ r*k + k - 2 →
      f n r k ≤ max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)) := by
  constructor
  · intro hall r k n hr hk hn _
    exact (hall r hr n k (by omega) (by omega)).le
  · intro hshort r hr n k hk hroom
    rcases Nat.eq_or_lt_of_le (show 1 ≤ k by omega) with h₁|h₂
    · simpa [← h₁] using f_eq_max_k_one n r (by omega)
    rcases Nat.eq_or_lt_of_le (show 2 ≤ k by omega) with h₂|h₃
    · subst k
      exact f_eq_max_k_two n r hr hroom
    apply le_antisymm _ (f_max_lower_bound r hr n k hk hroom)
    apply upper_bound_of_near_perfect_rank_three k hk ?_ n r (by omega) hroom
    intro d m hd hlo hhi
    rcases eq_or_lt_of_le hlo with hp|hp
    · exact (f_eq_max_at_perfect hd hk hp.symm).le
    · have hdk : 0 < d * k := Nat.mul_pos (by omega) hk
      exact hshort d k m hd h₃ hp (hhi.trans (by omega))

/-- At the only strict near-perfect size for `k = 3`, shift the family and
apply the two-centre bound. Positive rank ensures that disjoint edges are distinct. -/
private theorem f_matching_three_critical_le {r : ℕ} (hr : 2 ≤ r) :
    f (3*r+1) r 3 ≤ (3*r+1).choose r - (3*r-1).choose r := by
  apply finsetBound_iff_f_le.mp
  intro F hu hm
  obtain ⟨G, hcard, hG, hno, hs⟩ := Shifts.exists_leftShifted F hu hm
  rw [← hcard]
  refine K3Flags.shifted_card hr ?_ ?_ (fun _ he ↦ hG he)
  · intro e he j hj i hij hi
    have h : (e ⊔ {i}) \ {j} ∈ G :=
      UV.sup_sdiff_mem_of_mem_compression (by rwa [(hs i j hij).eq])
        (by simpa using hj) (by simpa using hi)
    simpa only [Finset.sup_eq_union, Finset.union_singleton, Finset.sdiff_singleton_eq_erase,
      Finset.erase_insert_of_ne hij.ne] using h
  · intro a ha b hb c hc hab hac hbc
    have ne_empty {e} (he : e ∈ G) : e ≠ ∅ :=
      (Finset.card_pos.mp (by rw [hG he]; omega)).ne_empty
    apply hno
    refine ⟨{a,b,c}, ?_, Finset.card_triple_eq_three_iff.mpr
      ⟨Disjoint.ne (ne_empty ha) hab, Disjoint.ne (ne_empty ha) hac,
        Disjoint.ne (ne_empty hb) hbc⟩, ?_⟩
    · exact Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))
    · simp [Set.pairwiseDisjoint_insert, hab, hac, hbc]

/-- In every rank in the conjecture, the matching-three formula holds throughout
its admissible range. The near-perfect recursion needs just `3*d` and `3*d+1` in rank `d`. -/
theorem f_eq_max_matching_three {n r : ℕ} (hr : 3 ≤ r) (hn : r * 3 - 1 ≤ n) :
    f n r 3 = max ((r*3-1).choose r) (n.choose r - (n-3+1).choose r) := by
  refine le_antisymm (upper_bound_of_near_perfect_rank_three 3 (by decide) ?_ n r (by omega) hn)
    (f_max_lower_bound r hr n 3 (by decide) hn)
  intro d m hd hlo hhi
  by_cases hp : m = d*3
  · exact (f_eq_max_at_perfect hd (by decide : 0 < 3) hp).le
  · obtain rfl : m = 3*d+1 := by omega
    apply le_max_of_le_right
    simpa only [show 3*d+1-3+1 = 3*d-1 by omega] using
      f_matching_three_critical_le (r := d) (by omega)

/-- After the rank-three and matching-three theorems, the full conjecture is
equivalent to upper bounds for `r,k ≥ 4` at surplus `1` through `k-2`. -/
theorem conjecture_iff_rank_matched_near_upper :
    (∀ r : ℕ, 3 ≤ r → ∀ n k : ℕ, 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)) ↔
    (∀ r k n : ℕ, 4 ≤ r → 4 ≤ k → r*k < n → n ≤ r*k + k - 2 →
      f n r k ≤ max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)) := by
  refine conjecture_iff_near_upper.trans ⟨?_, ?_⟩
  · intro h r k n hr hk hlo hhi
    exact h r k n (by omega) (by omega) hlo hhi
  · intro h r k n hr hk hlo hhi
    rcases eq_or_lt_of_le hr with rfl | hr'
    · exact (f_eq_max_rank_three (by omega) (by omega)).le
    rcases eq_or_lt_of_le hk with rfl | hk'
    · exact (f_eq_max_matching_three hr (by omega)).le
    exact h r k n hr' hk' hlo hhi

/-- The Erdős matching bound for all quadruple systems. -/
theorem f_eq_max_rank_four {n k : ℕ} (hk : 0 < k) (hn : 4 * k - 1 ≤ n) :
    f n 4 k = max ((4*k-1).choose 4) (n.choose 4 - (n-k+1).choose 4) := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ k by omega) with h|h
  · subst k; exact f_eq_max_k_one n 4 (by decide)
  rcases Nat.eq_or_lt_of_le (show 2 ≤ k by omega) with h|h
  · subst k; exact f_eq_max_k_two n 4 (by decide) hn
  apply le_antisymm _ (f_max_lower_bound 4 (by decide) n k hk hn)
  apply finsetBound_iff_f_le.mp
  intro F hu hm
  simpa only [Interpolate.B, show n - (k-1) = n-k+1 by omega] using
    RankReduction.upper_four (by omega) hn hu hm

/-- Only the near-perfect range in ranks at least five and matching sizes
at least four remains. -/
theorem conjecture_iff_rank_five_near_upper :
    (∀ r : ℕ, 3 ≤ r → ∀ n k : ℕ, 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)) ↔
    (∀ r k n : ℕ, 5 ≤ r → 4 ≤ k → r*k < n → n ≤ r*k + k - 2 →
      f n r k ≤ max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)) := by
  refine conjecture_iff_rank_matched_near_upper.trans ⟨?_, ?_⟩
  · intro h r k n hr hk hn hb; exact h r k n (by omega) hk hn hb
  · intro h r k n hr hk hn hb
    rcases eq_or_lt_of_le hr with rfl|hr'
    · exact (f_eq_max_rank_four (by omega) (by omega)).le
    · exact h r k n hr' hk hn hb

section Crossover
open Interpolate Window

/-- Adding isolated vertices cannot decrease the largest matching-free family. -/
theorem f_mono_vertices {n m : ℕ} (hn : n ≤ m) (r k : ℕ) : f n r k ≤ f m r k := by
  apply finsetBound_iff_f_le.mp
  intro F hu hm
  let t := Fin.castLEEmb hn
  let G := F.map (Finset.mapEmbedding t).toEmbedding
  have hs : (G : Set (Finset (Fin m))).Sized r := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    simpa [Finset.mapEmbedding] using hu ha
  have hno : ¬ Shifts.HasMatching G k := fun h ↦ hm ((TripleLabels.hasMatching_map_iff t F k).mp h)
  simpa only [G,Finset.card_map] using (finsetBound_iff_f_le.mpr (le_refl (f m r k))) G hs hno

private theorem B_eq_sub {n k : ℕ} (hn : k ≤ n) (hk : 0 < k) (r : ℕ) :
    B n (k-1) r = n.choose r - (n-k+1).choose r := by
  rw [B, show n-(k-1)=n-k+1 by omega]

private theorem cross_strict {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) : r*k-1 < cross r k := by
  obtain ⟨hmin,hvalue⟩ := cross_spec (by omega : 1 ≤ r) hk
  apply lt_of_le_of_ne hmin
  intro heq
  rw [← heq, B, prefix_sub_centers] at hvalue
  have hpos : 0 < ((r-1)*k).choose r := Nat.choose_pos
    ((show r ≤ (r-1)*2 by omega).trans (Nat.mul_le_mul_left _ hk))
  have hmon := Nat.choose_le_choose r (show (r-1)*k ≤ r*k-1 by rw [Nat.sub_mul,Nat.one_mul]; omega)
  omega

/-- Two adjacent ground sizes per remaining `(r,k)` suffice. They straddle the
actual numerical crossover of the clique and cover sizes, which can vary with the rank. -/
theorem conjecture_iff_two_sizes :
    (∀ r : ℕ, 3 ≤ r → ∀ n k : ℕ, 0 < k → r*k-1 ≤ n →
      f n r k = max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)) ↔
    (∀ r k : ℕ, 5 ≤ r → 4 ≤ k →
      f (cross r k - 1) r k ≤ (r*k-1).choose r ∧
      f (cross r k) r k ≤ B (cross r k) (k-1) r) := by
  constructor
  · intro h r k hr hk
    have hhigh := cross_spec (by omega : 1 ≤ r) (by omega : 2 ≤ k)
    have hc := cross_strict (by omega : 2 ≤ r) (by omega : 2 ≤ k)
    have hmul := Nat.mul_le_mul_right k hr
    have hc' : B (cross r k - 1) (k-1) r ≤ (r*k-1).choose r := by
      by_contra! hh
      have := cross_le (by omega : 1 ≤ r) (by omega : 2 ≤ k) (by omega) hh.le
      omega
    have hu := h r (by omega) (cross r k - 1) k (by omega) (by omega)
    have hv := h r (by omega) (cross r k) k (by omega) hhigh.1
    rw [←B_eq_sub (by omega : k ≤ cross r k - 1) (by omega), max_eq_left hc'] at hu
    rw [←B_eq_sub (by omega : k ≤ cross r k) (by omega), max_eq_right hhigh.2] at hv
    exact ⟨hu.le,hv.le⟩
  · intro h
    apply conjecture_iff_rank_five_near_upper.mpr
    intro r k n hr hk hn _
    have alln (m d : ℕ) (hd : 4 ≤ d) (hm : d*k-1 ≤ m) :
        f m d k ≤ max ((d*k-1).choose d) (B m (k-1) d) := by
      induction m using Nat.strong_induction_on generalizing d with
      | h m ih =>
        have hmul := Nat.mul_le_mul_right k hd
        rcases eq_or_lt_of_le hd with heq | hd'
        · subst d
          rw [B_eq_sub (by omega) (by omega)]
          exact (f_eq_max_rank_four (by omega) hm).le
        obtain ⟨h₁,h₂⟩ := h d k hd' hk
        rcases lt_trichotomy m (cross d k) with hl | rfl | hg
        · exact le_max_of_le_left ((f_mono_vertices (by omega) d k).trans h₁)
        · exact le_max_of_le_right h₂
        have hroom := cross_spec (by omega : 1 ≤ d) (by omega : 2 ≤ k)
        cases m with
        | zero => omega
        | succ m =>
          obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
          simp only [Nat.succ_eq_add_one] at *
          have heq : (e+1)*k = e*k+k := Nat.succ_mul ..
          have hrec := f_succ_le_add (r := e+1) (k := k) (n := m) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at hrec
          have hprev := ih m (by omega) (e+1) hd (by omega)
          rw [max_eq_right (hroom.2.trans (B_mono (by omega)))] at hprev
          have hlink := ih m (by omega) e (by omega) (by omega)
          rw [max_eq_right ((choose_le_B (by omega : 1 ≤ e) (by omega : e<e+1) (by omega : 2≤k)).trans
            (B_mono (by omega)))] at hlink
          have hpas := cover_pascal (r:=e) (n:=m) (k:=k) (by omega) (by omega)
          rw [←B_eq_sub (by omega) (by omega), ←B_eq_sub (by omega) (by omega),
            ←B_eq_sub (by omega) (by omega)] at hpas
          exact le_max_of_le_right (by omega)
    rw [←B_eq_sub (by have := Nat.mul_le_mul_right k hr; omega) (by omega)]
    exact alln _ _ (by omega) (by omega)

end Crossover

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
