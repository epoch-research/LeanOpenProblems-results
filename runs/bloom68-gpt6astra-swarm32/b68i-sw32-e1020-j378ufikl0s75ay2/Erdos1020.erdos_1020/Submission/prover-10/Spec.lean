import FormalConjecturesUtil
import Submission.FiniteMatching
import Submission.FamilyBridge
import Submission.PartitionAverage
import Submission.WindowLink
import Submission.RankTwo
import Submission.StarLower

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


lemma f_bddAbove (n r k : ℕ) : BddAbove {m : ℕ | ∃ H : Hypergraph (Fin n),
    H.vertexSet = Set.univ ∧
    (∀ e ∈ H.edgeSet, e.ncard = r) ∧
    (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
    H.edgeSet.ncard = m} := by
  refine ⟨n.choose r, ?_⟩
  rintro m ⟨H, _, hU, _, rfl⟩
  exact Erdos1020Aux.uniform_edges_card_le H hU

lemma f_le_choose (n r k : ℕ) : f n r k ≤ n.choose r := by
  unfold f
  apply csSup_le'
  rintro m ⟨H, _, hU, _, rfl⟩
  exact Erdos1020Aux.uniform_edges_card_le H hU

lemma le_f_of_hypergraph {n r k : ℕ} (H : Hypergraph (Fin n))
    (hV : H.vertexSet = Set.univ) (hU : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hM : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ f n r k := by
  apply le_csSup (f_bddAbove n r k)
  exact ⟨H, hV, hU, hM, rfl⟩

lemma f_eq_choose_of_lt_mul {n r k : ℕ} (h : n < r * k) :
    f n r k = n.choose r := by
  apply le_antisymm (f_le_choose n r k)
  rw [← Erdos1020Aux.completeUniform_ncard n r]
  apply le_f_of_hypergraph (Erdos1020Aux.completeUniform n r) rfl
  · exact fun _ he => he
  · exact Erdos1020Aux.no_matching_of_lt_mul h (fun _ he => he)

lemma f_one (n r : ℕ) : f n r 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold f
  apply csSup_le'
  rintro m ⟨H, _, _, hM, rfl⟩
  have hE : H.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    apply hM
    refine ⟨{e}, Set.singleton_subset_iff.mpr he, ?_, ?_⟩
    · simp
    · simp
  simp [hE]

lemma f_mono_n {n m r k : ℕ} (hnm : n ≤ m) : f n r k ≤ f m r k := by
  unfold f at ⊢
  apply csSup_le'
  rintro c ⟨H, _, hU, hM, rfl⟩
  change H.edgeSet.ncard ≤ f m r k
  let g : Fin n → Fin m := Fin.castLE hnm
  have hg : Function.Injective g := Fin.castLE_injective hnm
  rw [← Erdos1020Aux.paddedImage_ncard H hg]
  apply le_f_of_hypergraph (Erdos1020Aux.paddedImage H g) rfl
  · rintro e ⟨d, hd, rfl⟩
    rw [Set.ncard_image_of_injective _ hg]
    exact hU d hd
  · exact Erdos1020Aux.no_matching_image g hg hM

lemma clique_le_f {n r k : ℕ} (hpos : 0 < r * k) (hrk : r * k - 1 ≤ n) :
    (r * k - 1).choose r ≤ f n r k := by
  rw [← f_eq_choose_of_lt_mul (by omega : r * k - 1 < r * k)]
  exact f_mono_n hrk

lemma f_mono_k {n r k l : ℕ} (hkl : k ≤ l) : f n r k ≤ f n r l := by
  unfold f at ⊢
  apply csSup_le'
  rintro c ⟨H, hV, hU, hM, rfl⟩
  exact le_f_of_hypergraph H hV hU (Erdos1020Aux.no_matching_mono hkl hM)

lemma f_zero (n r : ℕ) : f n r 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold f
  apply csSup_le'
  rintro c ⟨H, _, _, hM, _⟩
  exact False.elim (hM ⟨∅, Set.empty_subset _, by simp⟩)

lemma formula_at_min {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    f (r * k - 1) r k = max ((r * k - 1).choose r)
      ((r * k - 1).choose r - (r * k - 1 - k + 1).choose r) := by
  have hprod : 0 < r * k := Nat.mul_pos hr hk
  rw [f_eq_choose_of_lt_mul (by omega : r * k - 1 < r * k)]
  exact (max_eq_left (Nat.sub_le _ _)).symm

/-- A uniform matching-free finset family is an admissible hypergraph for `f`. -/
lemma card_le_f {n r k : ℕ} (F : Finset (Finset (Fin n)))
    (hsize : (F : Set (Finset (Fin n))).Sized r) (hfree : ¬ HasMatching F k) :
    F.card ≤ f n r k := by
  rw [← setFamily_ncard]
  apply le_f_of_hypergraph (familyHypergraph F) rfl
  · rintro e ⟨d, hd, rfl⟩
    simpa using hsize hd
  · exact fun h => hfree ((hasMatching_iff_setFamily F k).mpr h)

/-- The shifted deletion/link recurrence for the actual extremal function.
This does not assume the matching conjecture or a lower-rank extremal formula. -/
theorem f_succ_le {n r k : ℕ} (hr : 0 < r) (hrk : r * k ≤ n + 1) :
    f (n + 1) r k ≤ f n r k + f n (r - 1) k := by
  classical
  unfold f at ⊢
  apply csSup_le'
  rintro m ⟨H, _, hU, hfree, rfl⟩
  change H.edgeSet.ncard ≤ f n r k + f n (r - 1) k
  let F := toFamily H.edgeSet
  have hFsize : (F : Set (Finset (Fin (n + 1)))).Sized r := by
    intro e he
    simpa using hU (e : Set (Fin (n + 1))) ((mem_toFamily H.edgeSet e).mp he)
  have hFfree : ¬ HasMatching F k := by
    intro hm
    apply hfree
    have hm' := (hasMatching_iff_setFamily F k).mp hm
    simpa only [F, setFamily_toFamily] using hm'
  obtain ⟨D, L, hcard, hDsize, hLsize, hDfree, hLfree⟩ :=
    exists_matching_free_split F hr hrk hFsize hFfree
  rw [← card_toFamily H.edgeSet]
  change F.card ≤ f n r k + f n (r - 1) k
  rw [← hcard]
  exact add_le_add (card_le_f D hDsize hDfree) (card_le_f L hLsize hLfree)


/-- The sharp partition-average upper bound for the actual extremal function. -/
theorem f_le_choose_at_mul (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    f (r * k) r k ≤ (r * k - 1).choose r := by
  unfold f
  apply csSup_le'
  rintro m ⟨H, _, hU, hM, rfl⟩
  exact Erdos1020Aux.PartitionAverage.uniform_family_bound_at_mul r k hr hk
    H.edgeSet hU hM

/-- The upper bound below the partition endpoint, including `r*k-1`. -/
theorem f_le_clique_of_le_mul {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hn : n ≤ r * k) : f n r k ≤ (r * k - 1).choose r :=
  (f_mono_n hn).trans (f_le_choose_at_mul r k hr hk)

/-- The known rank-two upper bound, proved by elementary shifted graph classification. -/
theorem f_rank_two_upper (k n : ℕ) (hk : 0 < k) (hn : 2 * k - 1 ≤ n) :
    f n 2 k ≤ max ((2 * k - 1).choose 2)
      (n.choose 2 - (n - k + 1).choose 2) := by
  by_cases hsmall : n ≤ 2 * k
  · exact (f_le_clique_of_le_mul (by omega) hk hsmall).trans (le_max_left _ _)
  have hlarge : 2 * k ≤ n := by omega
  unfold f
  apply csSup_le'
  rintro m ⟨H, _, hU, hfree, rfl⟩
  let F := toFamily H.edgeSet
  have hFsize : (F : Set (Finset (Fin n))).Sized 2 := by
    intro e he
    simpa using hU (e : Set (Fin n)) ((mem_toFamily H.edgeSet e).mp he)
  have hFfree : ¬ HasMatching F k := by
    intro hm
    apply hfree
    have hm' := (hasMatching_iff_setFamily F k).mp hm
    simpa only [F, setFamily_toFamily] using hm'
  rw [← card_toFamily H.edgeSet]
  exact RankTwo.matching_free_card_le hk hlarge F hFsize hFfree

/-- For a fixed positive matching parameter, the ordinary rank-two upper
bound and the genuine short critical windows in ranks at least three imply
the ordinary upper bound in every rank at least two.

The endpoint `n = r*k` is proved by partition averaging, and propagation uses
the proved recurrence `f_succ_le` and induction on rank. Neither an abstract
recurrence hypothesis nor a full-range higher-rank upper bound is assumed. -/
theorem f_upper_bound_of_critical_window (k : ℕ) (hk : 0 < k)
    (h₂ : ∀ n, 2 * k - 1 ≤ n →
      f n 2 k ≤ max ((2 * k - 1).choose 2)
        (n.choose 2 - (n - k + 1).choose 2))
    (hwindow : ∀ r, 3 ≤ r → ∀ n, r * k < n → n ≤ r * k + (k - 1) / 2 →
      f n r k ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) :
    ∀ r, 2 ≤ r → ∀ n, r * k - 1 ≤ n →
      f n r k ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr n hn
    by_cases hr₂ : r = 2
    · subst r
      exact h₂ n hn
    have hr₃ : 3 ≤ r := by omega
    apply Erdos1020Aux.CriticalWindow.bound_of_critical_window r k hr hk
      (fun m => f m r k) ?_ ?_ n hn
    · intro m hm hmw
      by_cases hmrk : m ≤ r * k
      · exact (f_le_clique_of_le_mul (by omega) hk hmrk).trans (le_max_left _ _)
      · exact hwindow r hr₃ m (by omega) hmw
    · intro m hm
      have hrkm : r * k ≤ m := by omega
      have hkn : k ≤ m := by nlinarith
      have hlowmul : (r - 1) * k ≤ r * k :=
        Nat.mul_le_mul_right k (Nat.sub_le r 1)
      have hlow := ih (r - 1) (by omega) (by omega) m (by omega)
      have hdom := Erdos1020Aux.WindowLink.link_star_dominates r k m hr hk (by omega)
      have hlink : f m (r - 1) k ≤ Erdos1020Aux.CriticalWindow.star (r - 1) k m :=
        hlow.trans (max_le hdom le_rfl)
      rw [Erdos1020Aux.CriticalWindow.star_succ_sub_eq_link r k m (by omega) hk hkn]
      exact (f_succ_le (by omega) (by omega)).trans (Nat.add_le_add_left hlink _)

/-- Exact reduction for the actual `f`: the full ordinary upper bound is
equivalent to the rank-two upper bound and just the strict short windows
`r*k < n ≤ r*k + floor((k-1)/2)` for ranks `r ≥ 3`. -/
theorem f_upper_bound_iff_rank_two_and_critical_window (k : ℕ) (hk : 0 < k) :
    (∀ r, 2 ≤ r → ∀ n, r * k - 1 ≤ n →
      f n r k ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    (∀ n, 2 * k - 1 ≤ n →
      f n 2 k ≤ max ((2 * k - 1).choose 2)
        (n.choose 2 - (n - k + 1).choose 2)) ∧
    (∀ r, 3 ≤ r → ∀ n, r * k < n → n ≤ r * k + (k - 1) / 2 →
      f n r k ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro h
    constructor
    · exact h 2 (by omega)
    · intro r hr n hn _
      exact h r (by omega) n (by omega)
  · rintro ⟨h₂, hwindow⟩
    exact f_upper_bound_of_critical_window k hk h₂ hwindow


/-- With the rank-two base proved, only the genuine higher-rank critical windows remain. -/
theorem f_upper_bound_of_genuine_window (k : ℕ) (hk : 0 < k)
    (hwindow : ∀ r, 3 ≤ r → ∀ n, r * k < n → n ≤ r * k + (k - 1) / 2 →
      f n r k ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) :
    ∀ r, 2 ≤ r → ∀ n, r * k - 1 ≤ n →
      f n r k ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r) :=
  f_upper_bound_of_critical_window k hk (fun n hn => f_rank_two_upper k n hk hn) hwindow

/-- Exact reduction for actual `f`, with no rank-two or recurrence hypothesis remaining. -/
theorem f_upper_bound_iff_critical_window (k : ℕ) (hk : 0 < k) :
    (∀ r, 2 ≤ r → ∀ n, r * k - 1 ≤ n →
      f n r k ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    (∀ r, 3 ≤ r → ∀ n, r * k < n → n ≤ r * k + (k - 1) / 2 →
      f n r k ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro h r hr n hn _
    exact h r (by omega) n (by omega)
  · exact f_upper_bound_of_genuine_window k hk

/-- For matching parameter two the genuine window is empty, so the upper bound is unconditional. -/
theorem f_k_two_upper (r n : ℕ) (hr : 2 ≤ r) (hn : r * 2 - 1 ≤ n) :
    f n r 2 ≤ max ((r * 2 - 1).choose r)
      (n.choose r - (n - 2 + 1).choose r) := by
  apply f_upper_bound_of_genuine_window 2 (by omega) ?_ r hr n hn
  intro t _ m hlo hhi
  omega

/-- The star construction: all `r`-sets meeting a fixed `(k-1)`-set.
The inequality also covers `n = k-1`, where natural subtraction in
`n-k+1` need not equal `n-(k-1)`. -/
lemma star_le_f {n r k : ℕ} (hk : 0 < k) (hn : k - 1 ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ f n r k := by
  obtain ⟨S, _, hS⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (n := k - 1) (by simpa using hn)
  have hstar := le_f_of_hypergraph (Erdos1020Aux.starUniform n r S) rfl
    (fun _ he => he.1) (Erdos1020Aux.starUniform_no_matching (by omega : S.ncard < k))
  rw [Erdos1020Aux.starUniform_ncard, hS] at hstar
  have hc := Nat.choose_le_choose r (show n - (k - 1) ≤ n - k + 1 by omega)
  omega

/-- Both standard constructions give the conjectured lower bound throughout
its natural range (in fact, already for positive rank). -/
lemma max_le_f {n r k : ℕ} (hr : 0 < r) (hk : 0 < k) (hn : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k := by
  have hkn : k - 1 ≤ n := by
    have : k ≤ r * k := by nlinarith
    omega
  exact max_le (clique_le_f (Nat.mul_pos hr hk) hn) (star_le_f hk hkn)

/-- With the constructions in hand, only the upper bound is needed for equality. -/
theorem f_equality_of_upper_bound {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n)
    (hupper : f n r k ≤ max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) :=
  le_antisymm hupper (max_le_f hr hk hn)

/-- The full original equality statement is equivalent to upper bounds only on
`r*k < n ≤ r*k + floor((k-1)/2)`, for `r ≥ 3` and `k > 0`.
This is a reduction, not a proof of those remaining critical-window bounds. -/
theorem f_original_equality_iff_critical_window :
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    (∀ (k : ℕ), 0 < k → ∀ r, 3 ≤ r → ∀ n,
      r * k < n → n ≤ r * k + (k - 1) / 2 →
      f n r k ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro h k hk r hr n hn _
    exact (h r hr n k hk (by omega)).le
  · intro h r hr n k hk hn
    apply f_equality_of_upper_bound (by omega) hk hn
    exact f_upper_bound_of_genuine_window k hk (h k hk) r (by omega) n hn

/-- The exact formula for rank two. -/
theorem f_rank_two_eq (k n : ℕ) (hk : 0 < k) (hn : 2 * k - 1 ≤ n) :
    f n 2 k = max ((2 * k - 1).choose 2)
      (n.choose 2 - (n - k + 1).choose 2) :=
  f_equality_of_upper_bound (by omega) hk hn (f_rank_two_upper k n hk hn)

/-- The exact formula for `k ≤ 2` (including `k = 0`), in ranks at least two.
For positive `k ≤ 2`, the genuine critical window is empty. -/
theorem f_eq_of_k_le_two {n r k : ℕ} (hr : 2 ≤ r) (hk : k ≤ 2)
    (hn : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  by_cases hk0 : k = 0
  · subst k
    have hc : n.choose r ≤ (n + 1).choose r :=
      Nat.choose_le_choose r (Nat.le_succ n)
    simp [f_zero, Nat.choose_eq_zero_of_lt (by omega : 0 < r),
      Nat.sub_eq_zero_of_le hc]
  · have hkpos : 0 < k := by omega
    apply f_equality_of_upper_bound (by omega) hkpos hn
    apply f_upper_bound_of_genuine_window k hkpos ?_ r hr n hn
    intro t _ m hlo hhi
    have hwidth : (k - 1) / 2 = 0 := by omega
    omega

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
