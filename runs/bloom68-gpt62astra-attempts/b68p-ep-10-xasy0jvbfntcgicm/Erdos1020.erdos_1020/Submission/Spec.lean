import FormalConjecturesUtil
import Submission.Counting
import Submission.Large
import Submission.Pairs
import Submission.Trace
import Submission.Triples
import Submission.Quads
import Submission.Critical
import Submission.Cover
import Submission.Midpoint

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

open Set
private abbrev scores (n r k : ℕ) := {m : ℕ | ∃ H : Hypergraph (Fin n),
  H.vertexSet = Set.univ ∧ (∀ e ∈ H.edgeSet, e.ncard = r) ∧
  (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧ H.edgeSet.ncard = m}
private def layer {n : ℕ} (S : Set (Fin n)) (r : ℕ) := {e : Set (Fin n) | e ⊆ S ∧ e.ncard = r}
private lemma layer_size {n : ℕ} (S : Set (Fin n)) (r : ℕ) :
    (layer S r).ncard = S.ncard.choose r := Set.ncard_powerset_ncard S.toFinite r
private lemma layer_univ_size (n r : ℕ) : (layer (univ : Set (Fin n)) r).ncard = n.choose r := by
  simp [layer_size]
private lemma score_bound {n r k m} (hm : m ∈ scores n r k) : m ≤ n.choose r := by
  obtain ⟨H, _, he, _, rfl⟩ := hm
  rw [← layer_univ_size]
  exact ncard_le_ncard fun e he' => ⟨subset_univ _, he e he'⟩
private lemma mem_f {n r k} (E : Set (Set (Fin n))) (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) : E.ncard ≤ f n r k := by
  apply le_csSup (s := scores n r k) ⟨n.choose r, fun _ hm' => score_bound hm'⟩
  exact ⟨⟨univ, E, fun {_} _ => subset_univ _⟩, rfl, hu, hm, rfl⟩

private lemma layer_nomatch {n r k : ℕ} (S : Set (Fin n)) (hlt : S.ncard < r*k) :
    ¬ ∃ M ⊆ layer S r, M.ncard = k ∧ M.PairwiseDisjoint id := by
  classical
  rintro ⟨M, hM, hsize, hd⟩
  have sub : (⋃ e ∈ M, e) ⊆ S := by
    refine iUnion₂_subset fun e he => (hM he).1
  have bound := ncard_le_ncard sub
  have add := M.toFinite.ncard_biUnion (s := id) (fun e _ => e.toFinite) hd
  simp only [id_eq] at add
  rw [add, finsum_mem_eq_finite_toFinset_sum _ M.toFinite] at bound
  have h : (∑ e ∈ M.toFinite.toFinset, e.ncard) = ∑ _e ∈ M.toFinite.toFinset, r :=
    Finset.sum_congr rfl (fun e he => (hM (by simpa using he)).2)
  rw [h, Finset.sum_const, ← Set.ncard_eq_toFinset_card, hsize] at bound
  exact hlt.not_ge (by simpa [nsmul_eq_mul, Nat.mul_comm] using bound)

lemma all_edges_if_insufficient_vertices {n r k : ℕ} (hn : n < r*k) : f n r k = n.choose r := by
  refine le_antisymm (csSup_le' (s := scores n r k) (fun _ hm => score_bound hm)) ?_
  rw [← layer_univ_size]
  exact mem_f _ (fun _ he => he.2) (layer_nomatch _ (by simpa using hn))

lemma clique_lb {n r k : ℕ} (hp : 0 < r*k) (hn : r*k-1 ≤ n) :
    (r*k-1).choose r ≤ f n r k := by
  obtain ⟨S, _, hS⟩ := Set.exists_subset_card_eq (s := (univ : Set (Fin n))) (n := r*k-1) (by simpa using hn)
  rw [← hS, ← layer_size]
  exact mem_f _ (fun _ he => he.2) (layer_nomatch _ (by omega))

private lemma cover_nomatch {n k : ℕ} (S : Set (Fin n)) (E : Set (Set (Fin n)))
    (hlt : S.ncard < k) (h : ∀ e ∈ E, (e ∩ S).Nonempty) :
    ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id := by
  classical
  rintro ⟨M, hM, hsize, hd⟩
  choose a ha using fun e (he : e ∈ M) => h e (hM he)
  let φ : M → S := fun e => ⟨a e e.2, (ha e e.2).2⟩
  have inj : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    have hne' : (x : Set (Fin n)) ≠ y := fun hh => hne (Subtype.ext hh)
    have d : Disjoint (x : Set (Fin n)) y := hd x.2 y.2 hne'
    have hval : a x x.2 = a y y.2 := congrArg Subtype.val hxy
    exact Set.disjoint_left.mp d (ha x x.2).1 (hval ▸ (ha y y.2).1)
  have bound : M.ncard ≤ S.ncard := Nat.card_le_card_of_injective φ inj
  omega

lemma cover_lb {n r k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    n.choose r - (n-k+1).choose r ≤ f n r k := by
  classical
  obtain ⟨S, _, hS⟩ := Set.exists_subset_card_eq (s := (univ : Set (Fin n))) (n := k-1) (by simpa using (show k-1 ≤ n by omega))
  let E := layer univ r \ layer Sᶜ r
  have sub : layer Sᶜ r ⊆ layer univ r := fun e he => ⟨subset_univ _, he.2⟩
  have cnt : E.ncard = n.choose r - (n-k+1).choose r := by
    change (layer univ r \ layer Sᶜ r).ncard = _
    rw [ncard_sdiff sub, layer_univ_size, layer_size, ncard_compl, hS]
    simp only [Nat.card_fin]; congr 2; omega
  rw [← cnt]
  apply mem_f _ (fun _ he => he.1.2) (cover_nomatch S E (by omega) ?_)
  intro e he
  by_contra h
  have d : Disjoint e S := Set.not_nonempty_iff_eq_empty.mp h |> Set.disjoint_iff_inter_eq_empty.mpr
  exact he.2 ⟨Set.disjoint_left.mp d, he.1.2⟩

lemma f_one (n r : ℕ) : f n r 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le' (s := scores n r 1)
  rintro m ⟨H, _, _, hm, rfl⟩
  have emp : H.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he =>
    hm ⟨{e}, Set.singleton_subset_iff.mpr he, Set.ncard_singleton _, Set.pairwiseDisjoint_singleton _ _⟩
  simp [emp]

lemma general_lower {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k) (hn : r*k-1 ≤ n) :
    max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r) ≤ f n r k := by
  have h2 : 2*k ≤ r*k := Nat.mul_le_mul_right k (by omega)
  exact max_le (clique_lb (by positivity) hn) (cover_lb hk (by omega))

private lemma ekr_upper {n r : ℕ} (hr : 0 < r) (hn : 2*r ≤ n) :
    f n r 2 ≤ (n-1).choose (r-1) := by
  classical
  apply csSup_le' (s := scores n r 2)
  rintro m ⟨H, _, hu, hm, rfl⟩
  let A := Finset.univ.filter (fun a : Finset (Fin n) => (a : Set (Fin n)) ∈ H.edgeSet)
  have memA (a : Finset (Fin n)) : a ∈ A ↔ (a : Set (Fin n)) ∈ H.edgeSet := by simp [A]
  have I : ((↑) : Finset (Fin n) → Set (Fin n)) '' (A : Set (Finset (Fin n))) = H.edgeSet := by
    ext e
    refine ⟨fun ⟨a,ha,hae⟩ => hae ▸ (memA a).mp ha, fun he => ?_⟩
    exact ⟨e.toFinset, (memA _).mpr (by simpa), by simp⟩
  rw [← I, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  apply Finset.erdos_ko_rado (r := r) _ _ (by omega)
  · intro a ha b hb hab
    have ha' := (memA _).mp ha
    have hb' := (memA _).mp hb
    have hc : Disjoint (a : Set (Fin n)) (b : Set (Fin n)) := Finset.disjoint_coe.mpr hab
    have hne : (a : Set (Fin n)) ≠ (b : Set (Fin n)) := by
      intro hx
      have hd : Disjoint (a : Set (Fin n)) (a : Set (Fin n)) := by simpa only [← hx] using hc
      have hh := hu _ ha'
      have eA : (a : Set (Fin n)) = ∅ := disjoint_self.mp hd
      rw [eA, Set.ncard_empty] at hh
      omega
    exact hm ⟨{(a : Set (Fin n)), (b : Set (Fin n))}, Set.insert_subset ha' (Set.singleton_subset_iff.mpr hb'), Set.ncard_pair hne,
      Set.pairwise_pair.mpr (fun _ => ⟨hc, hc.symm⟩)⟩
  · intro a ha
    simpa using hu _ ((memA _).mp ha)

lemma spec_two {r n : ℕ} (hr : 3 ≤ r) (hn : r*2-1 ≤ n) : f n r 2 =
    max ((r*2-1).choose r) (n.choose r - (n-2+1).choose r) := by
  apply le_antisymm _ (general_lower hr (by omega) hn)
  by_cases h : 2*r ≤ n
  · have eq : (n-1).choose (r-1) = n.choose r - (n-2+1).choose r := by
      have hb := Nat.choose_succ_left (n-1) r (by omega)
      rw [show n-1+1=n by omega] at hb
      rw [show n-2+1=n-1 by omega]
      omega
    exact (ekr_upper (by omega) h).trans (eq ▸ le_max_right _ _)
  · rw [all_edges_if_insufficient_vertices (by omega), show n = r*2-1 by omega]
    exact le_max_left _ _

/-- The packing estimate, lifted from families to the attained maximum. -/
lemma f_packing_bound {n r k q : ℕ} (hr : 0 < r) (hn : r*q ≤ n) (hk : 0 < k) :
    f n r k * q ≤ n.choose r * (k-1) := by
  have h0 : 0 ∈ scores n r k := by
    refine ⟨⟨univ, ∅, by simp⟩, rfl, by simp, ?_, Set.ncard_empty _⟩
    rintro ⟨M,hM,hc,_⟩
    simp only [Set.subset_empty_iff] at hM
    simp [hM] at hc
    omega
  have hm : f n r k ∈ scores n r k :=
    Nat.sSup_mem ⟨0,h0⟩ ⟨n.choose r,fun _ h => score_bound h⟩
  obtain ⟨H, _, hu, hmatch, hcard⟩ := hm
  rw [← hcard]
  exact Counting.packing_bound hr hn _ hu hmatch

/-- When `n = r*k`, a packing into `k` rows covers all the vertices.
At least one row must be missing. The clique on all but one vertex is optimal. -/
lemma f_perfect {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    f (r*k) r k = (r*k - 1).choose r := by
  have hp : 0 < r*k := Nat.mul_pos hr hk
  have h := f_packing_bound (q := k) hr (le_refl (r*k)) hk
  have hc := Nat.choose_mul_succ_eq (r*k-1) r
  rw [show r*k-1+1 = r*k by omega, show r*k-r = r*(k-1) by rw [Nat.mul_sub_left_distrib]; simp] at hc
  have eq : (r*k-1).choose r * k = (r*k).choose r * (k-1) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    nlinarith only [hc]
  exact le_antisymm (Nat.le_of_mul_le_mul_right (eq ▸ h) hk) (clique_lb hp (by omega))

/-- Apply an edge-family upper bound directly to the extremal edge count. -/
lemma f_le_of_setUpperBound {n r k b : ℕ} (h : Shift.SetUpperBound n r k b) :
    f n r k ≤ b := by
  apply csSup_le' (s := scores n r k)
  rintro m ⟨H, _, hu, hm, rfl⟩
  exact h H.edgeSet hu hm

/-- The deletion/link recurrence for the extremal number. -/
lemma f_succ_le {n r k : ℕ} (hn : r*k ≤ n+1) :
    f (n+1) r k ≤ f n r k + f n (r-1) k :=
  f_le_of_setUpperBound (Shift.setUpperBound_succ hn (fun E => mem_f E) (fun E => mem_f E))

/-- The conjectured upper bound in rank two. -/
lemma f_pairs_le {n k : ℕ} (hn : 2*k ≤ n) : f n 2 k ≤
    max ((2*k-1).choose 2) (n.choose 2 - (n-k+1).choose 2) :=
  f_le_of_setUpperBound (Shift.upperBound_iff_set.mp (Pairs.upperBound hn))

/-- The conjectured equality in the elementary large-ground-set range. -/
lemma formula_large {n r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) (hn : r*k-1 ≤ n)
    (hn' : r^3 * (k-1)^2 + 1 ≤ n) : f n r k =
    max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r) :=
  le_antisymm ((f_le_of_setUpperBound (Large.upper_bound_of_pred_range hr hk hn')).trans
    (le_max_right _ _)) (general_lower hr (by omega) hn)

/-- It suffices to check a tradeoff between the deletion and last link on the
single ground-set size `r*k`. This tradeoff is an additional hypothesis. -/
lemma formula_of_lastLinkSlope {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k) (hn : r*k-1 ≤ n)
    (hyp : Trace.LastLinkSlope r k) : f n r k =
    max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r) := by
  apply le_antisymm _ (general_lower hr hk hn)
  by_cases h : r*k ≤ n
  · have hl : 1*k ≤ r*k := Nat.mul_le_mul_right k (by omega)
    rw [show n - k + 1 = n - (k-1) by simp at hl; omega]
    exact f_le_of_setUpperBound (Trace.setUpperBound_of_lastLinkSlope h hyp)
  · rw [all_edges_if_insufficient_vertices (by omega), show n = r*k-1 by omega]
    exact le_max_left _ _

/-- The formula for triple systems, obtained by summing the three-packet width certificate. -/
theorem formula_triples {n k : ℕ} (hk : 0 < k) (hn : 3*k-1 ≤ n) : f n 3 k =
    max ((3*k-1).choose 3) (n.choose 3 - (n-k+1).choose 3) := by
  by_cases h : 3 ≤ k
  · exact formula_of_lastLinkSlope (by decide) hk hn (Triples.slope h)
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · have hn' : n-1+1 = n := by omega
    simp [f_one, hn']
  · exact spec_two (by decide) hn

/-- The exact matching formula in rank four, via the adjacent-width packet inequalities. -/
theorem formula_quads {n k : ℕ} (hk : 0 < k) (hn : 4*k-1 ≤ n) : f n 4 k =
    max ((4*k-1).choose 4) (n.choose 4 - (n-k+1).choose 4) := by
  by_cases h : 3 ≤ k
  · exact formula_of_lastLinkSlope (by decide) hk hn (Quads.slope h)
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · have hn' : n-1+1 = n := by omega
    simp [f_one, hn']
  · exact spec_two (by decide) hn

/-- The extremal number cannot decrease when isolated vertices are added. -/
lemma f_mono {n n' r k : ℕ} (h : n ≤ n') : f n r k ≤ f n' r k := by
  classical
  apply csSup_le' (s := scores n r k)
  rintro m ⟨H, _, hu, hfree, rfl⟩
  let φ := Fin.castLEEmb h
  let mapE : Set (Fin n) → Set (Fin n') := Set.image φ
  have inj : Function.Injective mapE := Set.image_injective.mpr φ.injective
  rw [← Set.ncard_image_of_injective H.edgeSet inj]
  apply mem_f
  · rintro _ ⟨e, he, rfl⟩
    exact (Set.ncard_image_of_injective _ φ.injective).trans (hu e he)
  · rintro ⟨M, hM, hc, hd⟩
    let Q := H.edgeSet ∩ mapE ⁻¹' M
    have eq : mapE '' Q = M := by
      ext e
      exact ⟨fun ⟨_, ht, hte⟩ => hte ▸ ht.2, fun he => by
        obtain ⟨t, ht, rfl⟩ := hM he
        exact ⟨t, ⟨ht, he⟩, rfl⟩⟩
    apply hfree ⟨Q, inter_subset_left, ?_, ?_⟩
    · rwa [← Set.ncard_image_of_injective Q inj, eq]
    · intro a ha b hb hab
      apply Set.disjoint_left.mpr
      intro v h₁ h₂
      exact Set.disjoint_left.mp (hd ha.2 hb.2 (inj.ne hab)) ⟨v, h₁, rfl⟩ ⟨v, h₂, rfl⟩

private lemma star_succ {n s t : ℕ} (hs : s ≤ n) : Trace.starCount (n+1) s (t+1) =
    Trace.starCount n s (t+1) + Trace.starCount n s t := by
  unfold Trace.starCount
  rw [show n+1-s = n-s+1 by omega, Nat.choose_succ_succ, Nat.choose_succ_succ]
  have := Nat.choose_le_choose t (Nat.sub_le n s)
  have := Nat.choose_le_choose (t+1) (Nat.sub_le n s)
  simp only [Nat.succ_eq_add_one] at *
  omega

private lemma star_ge_summands (m s t : ℕ) : s * m.choose t ≤ Trace.starCount (m+s) s (t+1) := by
  simp only [Trace.starCount, Nat.add_sub_cancel]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.succ_mul]
    have h1 := Nat.choose_le_choose t (Nat.le_add_right m s)
    have h2 := Nat.choose_le_choose (t+1) (Nat.le_add_right m s)
    simp only [Nat.succ_eq_add_one] at *
    omega

private lemma clique_eq_s_mul (s t : ℕ) (m : ℕ) (hm : m+1 = (t+1)*(s+1)) :
    m.choose (t+1) = s * m.choose t := by
  have h := Nat.add_one_mul_choose_eq m t
  rw [Nat.choose_succ_succ, hm] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ t)
  nlinarith only [h]

private lemma star_ge_clique {n r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hn : r*k-1 + (k-1) ≤ n) : (r*k-1).choose r ≤ Trace.starCount n (k-1) r := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hn ⊢
  have hpos : 0 < (t+1)*(s+1) := by positivity
  have hm : (t+1)*(s+1)-1+1 = (t+1)*(s+1) := by omega
  rw [clique_eq_s_mul _ _ _ hm]
  have hge : (t+1)*(s+1)-1 ≤ n-s := by omega
  exact (Nat.mul_le_mul_left _ (Nat.choose_le_choose t hge)).trans (by
    simpa only [Nat.sub_add_cancel (show s ≤ n by omega)] using star_ge_summands (n-s) s t)

/-- At fixed rank and matching size the two candidate binomial counts cross
between `r*k−1` and `r*k−1 + (k−1)`. -/
private lemma exists_crossing {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    ∃ m, r*k-1 ≤ m ∧ m+1 ≤ r*k-1 + (k-1) ∧
      Trace.starCount m (k-1) r < (r*k-1).choose r ∧
      (r*k-1).choose r ≤ Trace.starCount (m+1) (k-1) r := by
  classical
  let b := r*k-1
  let P (j : ℕ) := b.choose r ≤ Trace.starCount (b+j) (k-1) r
  have endP : P (k-1) := star_ge_clique (by omega) (by omega) (le_refl _)
  have ex : ∃ j, P j := ⟨_, endP⟩
  let j := Nat.find ex
  have hP : P j := Nat.find_spec ex
  have hj : j ≤ k-1 := Nat.find_min' ex endP
  have h0 : ¬ P 0 := by
    have hroom : r ≤ b-(k-1) := by
      dsimp [b]
      have h₁ : r+k ≤ r*k := by
        obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hr
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
        nlinarith
      omega
    have h₁ := Nat.choose_pos hroom
    have h₂ := Nat.choose_pos (hroom.trans (Nat.sub_le ..))
    simp only [P, Nat.add_zero, Trace.starCount]
    omega
  have hj' : j ≠ 0 := fun h => h0 (h ▸ hP)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj'
  have hnP : ¬ P i := Nat.find_min ex (show i < j by omega)
  exact ⟨b+i, by dsimp only [b]; omega, by change b+i+1 ≤ b+(k-1); omega,
    lt_of_not_ge hnP, by simpa only [P, hi, Nat.succ_eq_add_one, Nat.add_assoc] using hP⟩

/-- The two upper bounds needed at a crossover between the clique and star counts. -/
def CrossingBound (r k : ℕ) : Prop := ∀ m, r*k-1 ≤ m → m+1 ≤ r*k-1 + (k-1) →
    Trace.starCount m (k-1) r < (r*k-1).choose r →
    (r*k-1).choose r ≤ Trace.starCount (m+1) (k-1) r →
    f m r k ≤ (r*k-1).choose r ∧ f (m+1) r k ≤ Trace.starCount (m+1) (k-1) r

/-- For each fixed `k` it suffices at each rank ≥ 3 to handle just two consecutive
ground-set sizes (the crossover); all smaller sizes follow by monotonicity and
all larger sizes follow by induction from the deletion/link recurrence. -/
lemma all_of_crossings {k : ℕ} (hk : 2 ≤ k) (hyp : ∀ r ≥ 3, CrossingBound r k) :
    ∀ r ≥ 2, ∀ n, r*k ≤ n →
      f n r k ≤ max ((r*k-1).choose r) (Trace.starCount n (k-1) r) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro n hn
    simpa only [Trace.starCount, show n-(k-1) = n-k+1 by omega] using f_pairs_le hn
  | succ t ht ih =>
    obtain ⟨m, hm, hm', a, b⟩ := exists_crossing (r := t+1) (by omega) hk
    obtain ⟨h₀,h₁⟩ := hyp (t+1) (by omega) m hm hm' a b
    intro n hn
    by_cases h : n ≤ m
    · exact ((f_mono h).trans h₀).trans (le_max_left _ _)
    have hs : m+1 ≤ n := by omega
    suffices f n (t+1) k ≤ Trace.starCount n (k-1) (t+1) from this.trans (le_max_right _ _)
    clear h hn
    induction n, hs using Nat.le_induction with
    | base => exact h₁
    | succ n hn hi =>
      rw [Nat.succ_mul] at hm
      have htk : t*k ≤ n := by omega
      have hL := ih n htk
      rw [max_eq_right (star_ge_clique (by omega) (by omega) (by omega))] at hL
      rw [star_succ (by omega)]
      exact (f_succ_le (by rw [Nat.succ_mul]; omega)).trans (Nat.add_le_add hi hL)

/-- The full equality is equivalent to the two upper-bound checks at each crossover.
The cases `k ≤ 2` do not need crossover checks. -/
theorem formula_iff_crossings :
    (∀ r, 3 ≤ r → ∀ n k, 0 < k → r*k-1 ≤ n →
      f n r k = max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)) ↔
    ∀ k ≥ 3, ∀ r ≥ 3, CrossingBound r k := by
  constructor
  · intro h k hk r hr m hm hm' hlt hge
    have h₁ : 2*k ≤ r*k := Nat.mul_le_mul_right k (by omega)
    have h₂ := h r hr m k (by omega) hm
    have h₃ := h r hr (m+1) k (by omega) (by omega)
    rw [show m-k+1 = m-(k-1) by omega] at h₂
    rw [show m+1-k+1 = m+1-(k-1) by omega] at h₃
    change f m r k = max _ (Trace.starCount m (k-1) r) at h₂
    change f (m+1) r k = max _ (Trace.starCount (m+1) (k-1) r) at h₃
    exact ⟨h₂.le.trans (max_eq_left hlt.le).le, h₃.le.trans (max_eq_right hge).le⟩
  · intro h r hr n k hk hn
    apply le_antisymm _ (general_lower hr hk hn)
    by_cases hsmall : n < r*k
    · rw [all_edges_if_insufficient_vertices hsmall, show n = r*k-1 by omega]
      exact le_max_left _ _
    obtain h₁ | h₁ := lt_or_ge k 3
    · interval_cases k
      · rw [f_one]; exact Nat.zero_le _
      · exact (spec_two hr hn).le
    have hb : 1*k ≤ r*k := Nat.mul_le_mul_right k (by omega)
    rw [show n-k+1 = n-(k-1) by simp only [Nat.one_mul] at hb; omega]
    exact all_of_crossings (by omega) (h k h₁) r (by omega) n (by omega)

/-- With triple systems accounted for, the remaining conjecture consists of the two
upper bounds at each crossover with `r ≥ 4` and `k ≥ 3`. -/
theorem formula_iff_crossings_ge_four :
    (∀ r, 3 ≤ r → ∀ n k, 0 < k → r*k-1 ≤ n →
      f n r k = max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)) ↔
    ∀ k ≥ 3, ∀ r ≥ 4, CrossingBound r k := by
  rw [formula_iff_crossings]
  refine ⟨fun h k hk r hr => h k hk r (by omega), ?_⟩
  intro h k hk r hr
  by_cases hr' : 4 ≤ r
  · exact h k hk r hr'
  have heq : r = 3 := by omega
  subst r
  intro m hm _ hlt hge
  have h₁ := (formula_triples (by omega : 0 < k) hm).le
  have h₂ := (formula_triples (by omega : 0 < k) (n := m+1) (by omega)).le
  rw [show m-k+1 = m-(k-1) by omega] at h₁
  rw [show m+1-k+1 = m+1-(k-1) by omega] at h₂
  exact ⟨h₁.trans (max_eq_left hlt.le).le, h₂.trans (max_eq_right hge).le⟩

/-- With ranks three and four accounted for, the remaining conjecture consists of the two
upper bounds at each crossover with `r ≥ 5` and `k ≥ 3`. -/
theorem formula_iff_crossings_ge_five :
    (∀ r, 3 ≤ r → ∀ n k, 0 < k → r*k-1 ≤ n →
      f n r k = max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)) ↔
    ∀ k ≥ 3, ∀ r ≥ 5, CrossingBound r k := by
  rw [formula_iff_crossings_ge_four]
  refine ⟨fun h k hk r hr => h k hk r (by omega), ?_⟩
  intro h k hk r hr
  by_cases hr' : 5 ≤ r
  · exact h k hk r hr'
  have heq : r = 4 := by omega
  subst r
  intro m hm _ hlt hge
  have h₁ := (formula_quads (by omega : 0 < k) hm).le
  have h₂ := (formula_quads (by omega : 0 < k) (n := m+1) (by omega)).le
  rw [show m-k+1 = m-(k-1) by omega] at h₁
  rw [show m+1-k+1 = m+1-(k-1) by omega] at h₂
  exact ⟨h₁.trans (max_eq_left hlt.le).le, h₂.trans (max_eq_right hge).le⟩

private lemma f_le_iff_upperBound {n r k b : ℕ} : f n r k ≤ b ↔ Shift.UpperBound n r k b :=
  ⟨fun h => Shift.upperBound_iff_set.mpr (fun E hu hm => (mem_f E hu hm).trans h),
    fun h => f_le_of_setUpperBound (Shift.upperBound_iff_set.mp h)⟩

/-- The two crossover checks, now restricted to shifted systems on which a `(k-1)`-matching
survives deletion of any one vertex. -/
def ResilientCrossing (r k : ℕ) : Prop := ∀ m, r*k-1 ≤ m → m+1 ≤ r*k-1 + (k-1) →
    Trace.starCount m (k-1) r < (r*k-1).choose r →
    (r*k-1).choose r ≤ Trace.starCount (m+1) (k-1) r →
    Critical.ResilientBound m r k (Critical.bound m r k) ∧
      Critical.ResilientBound (m+1) r k (Critical.bound (m+1) r k)

private lemma crossing_of_resilient {r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k)
    (prev : ∀ n, r*k-1 ≤ n → f n r k ≤ Critical.bound n r k)
    (hz : ResilientCrossing r (k+1)) : CrossingBound r (k+1) := by
  intro m hm hm' hlt hge
  obtain ⟨h₁,h₂⟩ := hz m hm hm' hlt hge
  have aux (t : ℕ) (ht : r*(k+1)-1 ≤ t)
      (h : Critical.ResilientBound t r (k+1) (Critical.bound t r (k+1))) :
      f t r (k+1) ≤ Critical.bound t r (k+1) := by
    have hpos := Nat.mul_pos (show 0 < r by omega) (show 0 < k by omega)
    cases t with
    | zero => rw [Nat.mul_succ] at ht; omega
    | succ n =>
      apply f_le_iff_upperBound.mpr (Critical.upper_of_resilient hr hk ht _ h)
      apply f_le_iff_upperBound.mp (prev n _)
      rw [Nat.mul_succ] at ht
      omega
  exact ⟨(aux m hm h₁).trans (max_eq_left hlt.le).le,
    (aux (m+1) (by omega) h₂).trans (max_eq_right hge).le⟩

/-- Inducting also on the largest allowed matching size eliminates the nonresilient
families from the remaining conjecture. -/
theorem formula_iff_resilient_crossings :
    (∀ r, 3 ≤ r → ∀ n k, 0 < k → r*k-1 ≤ n →
      f n r k = max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)) ↔
    ∀ k ≥ 3, ∀ r ≥ 5, ResilientCrossing r k := by
  constructor
  · intro full k hk r hr m hm _ _ _
    have aux (t : ℕ) (ht : r*k-1 ≤ t) :
        Critical.ResilientBound t r k (Critical.bound t r k) := by
      have h := (full r (by omega) t k (by omega) ht).le
      have h₁ := Nat.mul_le_mul_right k (show 2 ≤ r by omega)
      rw [show t-k+1 = t-(k-1) by omega] at h
      exact fun A _ hu hm _ => f_le_iff_upperBound.mp h A hu hm
    exact ⟨aux m hm, aux (m+1) (by omega)⟩
  · intro z
    have all (k : ℕ) (hk : 2 ≤ k) : ∀ r ≥ 3, ∀ n, r*k-1 ≤ n → f n r k ≤ Critical.bound n r k := by
      induction k, hk using Nat.le_induction with
      | base =>
        intro r hr n hn
        have h := (spec_two hr hn).le
        rw [show n-2+1=n-(2-1) by omega] at h
        exact h
      | succ k hk ih =>
        have cross (r : ℕ) (hr : 3 ≤ r) : CrossingBound r (k+1) := by
          by_cases hr' : 5 ≤ r
          · exact crossing_of_resilient hr hk (ih r hr) (z (k+1) (by omega) r hr')
          have low (t : ℕ) (ht : r*(k+1)-1 ≤ t) : f t r (k+1) ≤ Critical.bound t r (k+1) := by
            have h₁ := Nat.mul_le_mul_right (k+1) (show 2 ≤ r by omega)
            have he : t-(k+1)+1 = t-((k+1)-1) := by omega
            rcases (show r = 3 ∨ r = 4 by omega) with rfl | rfl
            · simpa only [he, Critical.bound, Trace.starCount] using (formula_triples (by omega) ht).le
            · simpa only [he, Critical.bound, Trace.starCount] using (formula_quads (by omega) ht).le
          intro m hm _ hlt hge
          exact ⟨(low m hm).trans (max_eq_left hlt.le).le,
            (low (m+1) (by omega)).trans (max_eq_right hge).le⟩
        intro r hr n hn
        by_cases h : r*(k+1) ≤ n
        · exact all_of_crossings (by omega) cross r (by omega) n h
        rw [all_edges_if_insufficient_vertices (by omega : n < r*(k+1)), show n = r*(k+1)-1 by omega]
        exact le_max_left _ _
    intro r hr n k hk hn
    apply le_antisymm _ (general_lower hr hk hn)
    by_cases hk' : 2 ≤ k
    · have h := Nat.mul_le_mul_right k (show 2 ≤ r by omega)
      rw [show n-k+1 = n-(k-1) by omega]
      exact all k hk' r hr n hn
    obtain rfl : k = 1 := by omega
    rw [f_one]
    exact Nat.zero_le _

/-- A potential obstruction at size `n`: only families of covering number greater than `k`
(and with a `(k-1)`-matching avoiding any specified vertex) need be tested. -/
def ObstructionBound (n r k : ℕ) : Prop := ∀ A : Shift.Family n, Shift.IsShifted A →
    Shift.Uniform A r → Shift.NoMatching A k → Critical.Resilient A (k-1) →
    (¬ ∃ c : Finset (Fin n), c.card ≤ k ∧ ∀ e ∈ A, ∃ v ∈ c, v ∈ e) →
    A.card ≤ Critical.bound n r k

private lemma obstruction_iff {n r k : ℕ} (hk : 0 < k) (hr : 0 < r) (hn : r*k-1 ≤ n) :
    ObstructionBound n r k ↔ Critical.ResilientBound n r k (Critical.bound n r k) := by
  refine ⟨?_,fun h A hs hu hm hd _ => h A hs hu hm hd⟩
  intro h A hs hu hm hd
  classical
  by_cases hsmall : n < r*k
  · have eq : r*k-1 = n := by omega
    apply (le_trans _ (le_max_left _ _))
    rw [eq]
    have hsub : A ⊆ Finset.univ.powersetCard r := fun e he =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu e he⟩
    simpa using Finset.card_le_card hsub
  by_cases hcov : ∃ c : Finset (Fin n), c.card ≤ k ∧ ∀ e ∈ A, ∃ v ∈ c, v ∈ e
  · obtain ⟨c,hc,hits⟩ := hcov
    have b := Cover.star_of_cover hr hk (by omega : r*k ≤ n) hu hm c hc hits
    have hkn : k ≤ r*k := by simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ r from hr)
    rw [show n-k+1=n-(k-1) by omega] at b
    exact b.trans (le_max_right _ _)
  exact h A hs hu hm hd hcov

/-- Exact remaining family-level checks at the two crossover sizes. -/
theorem formula_iff_obstruction_crossings :
    (∀ r, 3 ≤ r → ∀ n k, 0 < k → r*k-1 ≤ n →
      f n r k = max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r)) ↔
    ∀ k ≥ 3, ∀ r ≥ 5, ∀ m, r*k-1 ≤ m → m+1 ≤ r*k-1 + (k-1) →
      Trace.starCount m (k-1) r < (r*k-1).choose r →
      (r*k-1).choose r ≤ Trace.starCount (m+1) (k-1) r →
      ObstructionBound m r k ∧ ObstructionBound (m+1) r k := by
  rw [formula_iff_resilient_crossings]
  constructor <;> intro hyp k hk r hr m hm hm' hlt hge
  · rw [obstruction_iff (by omega) (by omega) hm, obstruction_iff (by omega) (by omega) (by omega)]
    exact hyp k hk r hr m hm hm' hlt hge
  · obtain ⟨a,b⟩ := hyp k hk r hr m hm hm' hlt hge
    exact ⟨(obstruction_iff (by omega) (by omega) hm).mp a,
      (obstruction_iff (by omega) (by omega) (by omega)).mp b⟩

/-- The star dominates as soon as the midpoint of its Pascal summands reaches `rk-1`. -/
theorem star_ge_clique_midpoint {r k n : ℕ} (hr : 0 < r) (hk : 0 < k)
    (hn : r*k-1 + (k+1)/2 ≤ n) : (r*k-1).choose r ≤ Trace.starCount n (k-1) r := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_one_sub_one] at *
  have hp : 0 < (t+1)*(s+1) := by positivity
  have hb := Nat.mul_le_mul_right (s+1) (show 1 ≤ t+1 by omega)
  simp only [one_mul] at hb
  rw [clique_eq_s_mul s t _ (by omega)]
  exact Midpoint.lower (by omega) (by omega)

/-- For forbidden sizes three and four, only the one-extra-vertex ground size
is needed at each rank: the other crossover check follows from perfect packing. -/
theorem crossing_of_one_extra {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) (hk' : k ≤ 4)
    (h : f (r*k+1) r k ≤ Critical.bound (r*k+1) r k) : CrossingBound r k := by
  intro m hm _ hlt hge
  have hn : m ≤ r*k := by
    by_contra! hn
    exact hlt.not_ge (star_ge_clique_midpoint (by omega) (by omega) (by omega))
  have hp := (f_perfect (show 0 < r by omega) (show 0 < k by omega)).le
  refine ⟨(f_mono hn).trans hp, ?_⟩
  rcases lt_or_eq_of_le hn with hsmall | rfl
  · exact ((f_mono (show m+1 ≤ r*k by omega)).trans hp).trans hge
  · exact h.trans (max_eq_right hge).le

end Bounds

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
