import FormalConjecturesUtil
import Submission.Large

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

section Constructions

variable {n r k : ℕ}

/-- A matching uses at most the available number of vertices of `S`. -/
private lemma capacity {M : Set (Set (Fin n))} (hM : M.PairwiseDisjoint id)
    (S : Set (Fin n)) (p : ℕ) (hp : ∀ e ∈ M, p ≤ (e ∩ S).ncard) :
    p * M.ncard ≤ S.ncard := by
  have hdisj : M.PairwiseDisjoint (fun e ↦ e ∩ S) := by
    intro a ha b hb hab
    exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left (hM ha hb hab)
  have hfin := M.toFinite
  calc
    p * M.ncard = ∑ e ∈ hfin.toFinset, p := by
      simp [Set.ncard_eq_toFinset_card M hfin, Nat.mul_comm]
    _ ≤ ∑ e ∈ hfin.toFinset, (e ∩ S).ncard :=
      Finset.sum_le_sum fun e he ↦ hp e (hfin.mem_toFinset.mp he)
    _ = (⋃ e ∈ M, e ∩ S).ncard := by
      rw [hfin.ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdisj,
        finsum_mem_eq_finite_toFinset_sum _ hfin]
    _ ≤ S.ncard := Set.ncard_le_ncard (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)

theorem le_f {F : Set (Set (Fin n))} (hF : ∀ e ∈ F, Set.ncard e = r)
    (hm : ¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id) : F.ncard ≤ f n r k := by
  let H : Hypergraph (Fin n) := ⟨Set.univ, F, fun {_} _ ↦ Set.subset_univ _⟩
  refine le_csSup ?_ ⟨H, rfl, hF, hm, rfl⟩
  refine ⟨Nat.card (Set (Fin n)), ?_⟩
  rintro m ⟨G, _, _, _, rfl⟩
  exact Set.ncard_le_card _

theorem f_le_iff {a : ℕ} : f n r k ≤ a ↔ ∀ F : Set (Set (Fin n)),
    (∀ e ∈ F, Set.ncard e = r) →
    (¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id) → F.ncard ≤ a := by
  refine ⟨fun h _ hF hm ↦ (le_f hF hm).trans h, fun h ↦ csSup_le' ?_⟩
  rintro m ⟨G, _, hG, hm, rfl⟩
  exact h G.edgeSet hG hm

/-- All `r`-sets on `r*k-1` vertices. -/
theorem clique_le_f (hr : 1 ≤ r) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    (r * k - 1).choose r ≤ f n r k := by
  obtain ⟨S, _, hS⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (by simpa using hrk : r * k - 1 ≤ _)
  rw [← hS, ← Set.ncard_powerset_ncard (Set.toFinite S)]
  apply le_f (fun e he ↦ he.2)
  rintro ⟨M, hM, hsize, hd⟩
  have hcap := capacity hd S r fun e he ↦ by
    rw [Set.inter_eq_self_of_subset_left (hM he).1, (hM he).2]
  rw [hsize, hS] at hcap
  have := Nat.mul_pos hr hk
  omega

/-- All `r`-sets meeting a fixed set of size `k-1`. -/
theorem star_le_f (hk : 0 < k) (hkn : k ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ f n r k := by
  let V : Set (Fin n) := Set.univ
  have hV : V.ncard = n := by simp [V]
  obtain ⟨S, _, hS⟩ := Set.exists_subset_card_eq (s := V) (n := k - 1) (by omega)
  have hSc : Sᶜ.ncard = n - k + 1 := by rw [Set.ncard_compl, Nat.card_fin, hS]; omega
  have hsub : {e ⊆ Sᶜ | e.ncard = r} ⊆ {e ⊆ V | e.ncard = r} :=
    fun e he ↦ ⟨e.subset_univ, he.2⟩
  have hcard := Set.ncard_sdiff hsub
  rw [Set.ncard_powerset_ncard (Set.toFinite V),
    Set.ncard_powerset_ncard (Set.toFinite Sᶜ), hV, hSc] at hcard
  rw [← hcard]
  apply le_f (fun e he ↦ he.1.2)
  rintro ⟨M, hM, hsize, hd⟩
  have hcap := capacity hd S 1 fun e he ↦ by
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    by_contra h
    apply (hM he).2
    exact ⟨fun v hv hvS ↦ h ⟨v, hv, hvS⟩, (hM he).1.2⟩
  rw [hsize, hS, one_mul] at hcap
  omega

theorem matching_lower (hr : 2 ≤ r) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k := by
  have h := Nat.mul_le_mul_right k hr
  exact max_le (clique_le_f (by omega) hk hrk) (star_le_f hk (by omega))

/-- An upper bound in the finset formulation suffices. -/
theorem f_le_of_finset {a : ℕ} (hr : 0 < r)
    (upper : ∀ F : Finset (Finset (Fin n)), (∀ e ∈ F, e.card = r) →
      (¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ F) ∧ Pairwise (fun i j ↦ Disjoint (g i) (g j))) →
      F.card ≤ a) : f n r k ≤ a := by
  classical
  apply f_le_iff.mpr
  intro A hA hm
  let u : Set (Fin n) → Finset (Fin n) := fun e ↦ e.toFinite.toFinset
  let F := A.toFinite.toFinset.image u
  have hu : Function.Injective u := fun _ _ h ↦ Set.Finite.toFinset_inj.mp h
  have hF : ∀ e ∈ F, (e : Set (Fin n)) ∈ A := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    simpa [u] using (A.toFinite.mem_toFinset.mp hx)
  have hs : ∀ e ∈ F, e.card = r := fun e he ↦ by
    simpa only [Set.ncard_coe_finset] using hA _ (hF e he)
  have hcard : F.card = A.ncard := by
    rw [Finset.card_image_of_injective _ hu, Set.ncard_eq_toFinset_card A A.toFinite]
  rw [← hcard]
  apply upper F hs
  rintro ⟨g, hg, hd⟩
  let v : Fin k → Set (Fin n) := fun i ↦ g i
  have hv : Function.Injective v := by
    intro i j hij
    by_contra ne
    have he : Disjoint (g i) (g j) := hd ne
    rw [Finset.coe_injective hij, disjoint_self] at he
    have := hs _ (hg j)
    rw [show g j = ∅ from he, Finset.card_empty] at this
    exact Nat.ne_of_gt hr this.symm
  apply hm
  refine ⟨Set.range v, Set.range_subset_iff.mpr (fun i ↦ hF _ (hg i)), ?_, ?_⟩
  · rw [Set.ncard_range_of_injective hv, Nat.card_fin]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact Finset.disjoint_coe.mpr (hd (fun h ↦ hij (congrArg v h)))

end Constructions

/-- The large-ground-set case. For instance `b = k-1` works whenever
`n ≥ k + (r-1)*(2*k-1)`; a smaller `b` often suffices. -/
theorem matching_large {n r k b : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    (hn : k + (r-1)*(k+b) ≤ n) (hb : (r-1)*(k-1) ≤ r*b + 1) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  have hmin : r*k - 1 ≤ n := by
    have he : r*k = (r-1)*k+k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ r by omega)]
    rw [Nat.mul_add] at hn
    omega
  refine le_antisymm (f_le_of_finset (by omega) ?_) (matching_lower hr hk hmin)
  exact fun F hF hm ↦ le_max_of_le_right (upper_large hr hk hn hb F hF hm)

/-- Only the strict interior range needs an adjacent-level inequality. -/
theorem matching_of_adjacent {n r k : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) (h : 3 ≤ k → r * k < n → Adjacent r k) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  refine le_antisymm (f_le_of_finset (by omega) ?_) (matching_lower hr hk hn)
  intro F hF hm
  by_cases hone : k = 1
  · subst k
    have h₀ : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      exact hm ⟨fun _ ↦ e, fun _ ↦ he, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    rw [h₀, Finset.card_empty]
    exact Nat.zero_le _
  rcases lt_trichotomy n (r * k) with hlt | heq | hgt
  · apply le_max_of_le_left
    have hs : F ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := by
      intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF e he⟩
    rw [show r * k - 1 = n by omega]
    simpa using Finset.card_le_card hs
  · exact le_max_of_le_left (upper_of_exact (by omega) hk heq.symm F hF hm)
  · refine upper_of_adjacent hr (by omega) hn ?_ F hF hm
    by_cases htwo : k = 2
    · subst k
      exact adjacent_two hr
    · exact h (by omega) hgt

/-- The two smallest matching parameters and the two smallest admissible ground-set sizes. -/
theorem matching_endpoints {n r k : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) (hend : k ≤ 2 ∨ n ≤ r * k) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  exact matching_of_adjacent hr hk hn fun _ _ ↦ by omega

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
