import FormalConjecturesUtil

/-!
# The Erdős matching bound for large vertex sets

The induction keeps track of an ambient set `S` of vertices. Deleting `v` replaces `S`
by `S \ {v}`; the edge sets keep their original labels. Thus induction uses the cardinality
of the remaining vertex set without needing to identify its subtype with a new `Fin`.
-/

namespace Erdos1020.Large

open Set

variable {α : Type*} [Finite α]

private abbrev UniformOn (S : Set α) (E : Set (Set α)) (r : ℕ) : Prop :=
  ∀ e ∈ E, e ⊆ S ∧ e.ncard = r

private abbrev NoMatching (E : Set (Set α)) (k : ℕ) : Prop :=
  ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id

private def through (E : Set (Set α)) (v : α) : Set (Set α) := {e ∈ E | v ∈ e}

private def avoiding (E : Set (Set α)) (v : α) : Set (Set α) := {e ∈ E | v ∉ e}

/-- Removing prescribed vertices injects the edges that contain them into a smaller layer. -/
private lemma prescribed_bound {S A : Set α} {E : Set (Set α)} {r : ℕ}
    (hu : UniformOn S E r) (hAS : A ⊆ S) (hA : ∀ e ∈ E, A ⊆ e) :
    E.ncard ≤ (S.ncard - A.ncard).choose (r - A.ncard) := by
  rw [← ncard_sdiff hAS, ← ncard_powerset_ncard (S \ A).toFinite]
  apply ncard_le_ncard_of_injOn (fun e : Set α => e \ A)
  · intro e he
    exact ⟨fun _ hx => ⟨(hu e he).1 hx.1, hx.2⟩, by rw [ncard_sdiff (hA e he), (hu e he).2]⟩
  · intro e he f hf h
    exact (sdiff_union_of_subset (hA e he)).symm.trans
      ((congrArg (fun t : Set α => t ∪ A) h).trans (sdiff_union_of_subset (hA f hf)))

private lemma degree_bound {S : Set α} {E : Set (Set α)} {r : ℕ} (hu : UniformOn S E r)
    {v : α} (hv : v ∈ S) : (through E v).ncard ≤ (S.ncard - 1).choose (r - 1) := by
  simpa only [ncard_singleton] using prescribed_bound (E := through E v) (A := {v})
    (fun e he => hu e he.1) (singleton_subset_iff.mpr hv)
    (fun _ he => singleton_subset_iff.mpr he.2)

private lemma codegree_bound {S : Set α} {E : Set (Set α)} {r : ℕ} (hu : UniformOn S E r)
    {v x : α} (hv : v ∈ S) (hx : x ∈ S) (hne : v ≠ x) :
    (through (through E v) x).ncard ≤ (S.ncard - 2).choose (r - 2) := by
  simpa only [ncard_pair hne] using prescribed_bound (E := through (through E v) x) (A := {v, x})
    (fun e he => hu e he.1.1) (insert_subset hv (singleton_subset_iff.mpr hx))
    (fun _ he => insert_subset he.1.2 (singleton_subset_iff.mpr he.2))

/-- A union bound with a uniform bound on the cardinality of each part. -/
private lemma cover_count {ι : Type*} [Finite ι] {C : Set ι} {A : Set α} (F : ι → Set α)
    {d : ℕ} (hc : ∀ a ∈ A, ∃ i ∈ C, a ∈ F i) (hd : ∀ i ∈ C, (F i).ncard ≤ d) :
    A.ncard ≤ C.ncard * d := by
  classical
  calc
    A.ncard ≤ (⋃ i ∈ C, F i).ncard := by
      refine ncard_le_ncard ?_
      intro a ha
      obtain ⟨i, hi, hia⟩ := hc a ha
      exact mem_iUnion₂.mpr ⟨i, hi, hia⟩
    _ ≤ ∑ᶠ i ∈ C, (F i).ncard := C.toFinite.ncard_biUnion_le F
    _ ≤ C.ncard * d := by
      rw [finsum_mem_eq_finite_toFinset_sum _ C.toFinite, ncard_eq_toFinset_card C C.toFinite]
      simpa only [nsmul_eq_mul, Nat.cast_id] using C.toFinite.toFinset.sum_le_card_nsmul (fun i => (F i).ncard) d
        (fun i hi => hd i (by simpa using hi))

private lemma vertices_bound {M : Set (Set α)} {r : ℕ} (hr : ∀ e ∈ M, e.ncard = r) :
    (⋃₀ M).ncard ≤ r * M.ncard := by
  rw [Nat.mul_comm]
  exact cover_count id (fun _ hx => mem_sUnion.mp hx) (fun e he => (hr e he).le)

private lemma degree_cover_bound {C : Set α} {E : Set (Set α)} {d : ℕ}
    (hc : ∀ e ∈ E, ∃ x ∈ C, x ∈ e) (hd : ∀ x ∈ C, (through E x).ncard ≤ d) :
    E.ncard ≤ C.ncard * d := by
  apply cover_count (through E) _ hd
  intro e he
  obtain ⟨x, hx, hxe⟩ := hc e he
  exact ⟨x, hx, he, hxe⟩

omit [Finite α] in
private lemma extend_matching {M : Set (Set α)} {e : Set α} (hd : M.PairwiseDisjoint id)
    (h : Disjoint e (⋃₀ M)) : (insert e M).PairwiseDisjoint id :=
  pairwiseDisjoint_insert.mpr ⟨hd, fun f hf _ => disjoint_sUnion_right.mp h f hf⟩

/-- The union of a maximum matching meets every edge and has at most `r * s` vertices. -/
private lemma small_cover {S : Set α} {E : Set (Set α)} {r s : ℕ} (hr : 0 < r)
    (hu : UniformOn S E r) (hm : NoMatching E (s + 1)) :
    ∃ C ⊆ S, C.ncard ≤ r * s ∧ ∀ e ∈ E, ∃ x ∈ C, x ∈ e := by
  classical
  let matchings : Set (Set (Set α)) := {M | M ⊆ E ∧ M.PairwiseDisjoint id}
  have ne : matchings.Nonempty := ⟨∅, empty_subset E, pairwiseDisjoint_empty⟩
  obtain ⟨M, ⟨hM, hd⟩, hmax⟩ := matchings.exists_max_image Set.ncard matchings.toFinite ne
  have hsize : M.ncard ≤ s := by
    by_contra! h
    obtain ⟨N, hNM, hN⟩ := exists_subset_card_eq (s := M) (show s + 1 ≤ M.ncard from h)
    exact hm ⟨N, hNM.trans hM, hN, Set.Pairwise.mono hNM hd⟩
  refine ⟨⋃₀ M, sUnion_subset (fun e he => (hu e (hM he)).1),
    (vertices_bound (fun e he => (hu e (hM he)).2)).trans (Nat.mul_le_mul_left _ hsize), ?_⟩
  intro e he
  by_contra h
  have d : Disjoint e (⋃₀ M) := disjoint_left.mpr fun _ hx hU => h ⟨_, hU, hx⟩
  have heM : e ∉ M := by
    intro heM
    obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero ((hu e he).2.trans_ne hr.ne')
    exact disjoint_left.mp d hx (mem_sUnion_of_mem hx heM)
  have hle := hmax (insert e M) ⟨insert_subset he hM, extend_matching hd d⟩
  rw [ncard_insert_of_notMem heM] at hle
  omega

/-- In the high-degree case, any `s`-matching avoiding `v` could be extended at `v`. -/
private lemma avoiding_nomatch {S : Set α} {E : Set (Set α)} {v : α} {r s : ℕ}
    (hu : UniformOn S E r) (hv : v ∈ S) (hm : NoMatching E (s + 1))
    (hdeg : r * s * (S.ncard - 2).choose (r - 2) < (through E v).ncard) :
    NoMatching (avoiding E v) s := by
  classical
  rintro ⟨M, hM, hsize, hd⟩
  let C := ⋃₀ M
  have hCS : C ⊆ S := sUnion_subset fun e he => (hu e (hM he).1).1
  have hvC : v ∉ C := by
    rintro ⟨e, he, hve⟩
    exact (hM he).2 hve
  have hC : C.ncard ≤ r * s := hsize ▸ vertices_bound (fun e he => (hu e (hM he).1).2)
  have cover : ∀ e ∈ through E v, ∃ x ∈ C, x ∈ e := by
    intro e he
    by_contra h
    have d : Disjoint e C := disjoint_left.mpr fun _ hx hU => h ⟨_, hU, hx⟩
    have heM : e ∉ M := fun heM => (hM heM).2 he.2
    exact hm ⟨insert e M, insert_subset he.1 (fun _ hf => (hM hf).1),
      by rw [ncard_insert_of_notMem heM, hsize], extend_matching hd d⟩
  have b := degree_cover_bound cover (fun x hx => codegree_bound hu hv (hCS hx)
    (fun eq => hvC (eq ▸ hx)))
  exact hdeg.not_ge (b.trans (Nat.mul_le_mul_right _ hC))

/-- With no high-degree vertex, summing degrees over a matching cover bounds the family. -/
private lemma low_degree_bound {S : Set α} {E : Set (Set α)} {r s : ℕ} (hr : 0 < r)
    (hu : UniformOn S E r) (hm : NoMatching E (s + 1))
    (hd : ∀ v ∈ S, (through E v).ncard ≤ r * s * (S.ncard - 2).choose (r - 2)) :
    E.ncard ≤ (r * s) ^ 2 * (S.ncard - 2).choose (r - 2) := by
  obtain ⟨C, hCS, hC, cover⟩ := small_cover hr hu hm
  rw [pow_two, Nat.mul_assoc]
  exact (degree_cover_bound cover (fun x hx => hd x (hCS hx))).trans (Nat.mul_le_mul_right _ hC)

/-- At the polynomial threshold even *one* full star pays for the low-degree estimate. -/
private lemma low_le_star {n r s : ℕ} (hr : 2 ≤ r) (hs : 0 < s)
    (hn : r ^ 3 * s ^ 2 + 1 ≤ n) :
    (r * s) ^ 2 * (n - 2).choose (r - 2) ≤ n.choose r - (n - s).choose r := by
  have hp : 0 < r ^ 3 * s ^ 2 := by positivity
  have coeff : (r - 1) * (r * s) ^ 2 ≤ n - 1 := calc
    (r - 1) * (r * s) ^ 2 ≤ r * (r * s) ^ 2 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = r ^ 3 * s ^ 2 := by ring
    _ ≤ n - 1 := by omega
  have ratio := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
  rw [show n - 2 + 1 = n - 1 by omega, show r - 2 + 1 = r - 1 by omega] at ratio
  have hstar : (r * s) ^ 2 * (n - 2).choose (r - 2) ≤ (n - 1).choose (r - 1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r - 1 by omega)
    calc
      (r * s) ^ 2 * (n - 2).choose (r - 2) * (r - 1) =
          ((r - 1) * (r * s) ^ 2) * (n - 2).choose (r - 2) := by ring
      _ ≤ (n - 1) * (n - 2).choose (r - 2) := Nat.mul_le_mul_right _ coeff
      _ = _ := ratio
  have pascal := Nat.choose_eq_choose_pred_add (n := n) (k := r) (by omega) (by omega)
  have mono := Nat.choose_le_choose r (show n - s ≤ n - 1 by omega)
  omega

/-- `s` is the maximum allowed matching size. Generalizing over `S` allows induction
on the deleted hypergraph, whose ambient vertex set is `S \ {v}`. -/
private lemma upper_on {r : ℕ} (hr : 3 ≤ r) (s : ℕ) (S : Set α) (E : Set (Set α))
    (hn : r ^ 3 * s ^ 2 + 1 ≤ S.ncard) (hu : UniformOn S E r) (hm : NoMatching E (s + 1)) :
    E.ncard ≤ S.ncard.choose r - (S.ncard - s).choose r := by
  classical
  induction s generalizing S E with
  | zero =>
    have emp : E = ∅ := eq_empty_iff_forall_notMem.mpr fun e he =>
      hm ⟨{e}, singleton_subset_iff.mpr he, ncard_singleton e, pairwiseDisjoint_singleton e id⟩
    simp [emp]
  | succ s ih =>
    by_cases high : ∃ v ∈ S, r * (s + 1) * (S.ncard - 2).choose (r - 2) < (through E v).ncard
    · obtain ⟨v, hv, hdeg⟩ := high
      have hS := ncard_sdiff_singleton_of_mem hv
      have grow : r ^ 3 * s ^ 2 < r ^ 3 * (s + 1) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (Nat.lt_succ_self s) (by decide))
          (by positivity)
      have hn' : r ^ 3 * s ^ 2 + 1 ≤ (S \ {v}).ncard := by rw [hS]; omega
      have hu' : UniformOn (S \ {v}) (avoiding E v) r := by
        intro e he
        refine ⟨fun x hx => ⟨(hu e he.1).1 hx, ?_⟩, (hu e he.1).2⟩
        rintro rfl
        exact he.2 hx
      have hi := ih (S \ {v}) (avoiding E v) hn' hu' (avoiding_nomatch hu hv hm hdeg)
      rw [hS, show S.ncard - 1 - s = S.ncard - (s + 1) by omega] at hi
      have sub : E ⊆ through E v ∪ avoiding E v := fun e he =>
        if hv' : v ∈ e then Or.inl ⟨he, hv'⟩ else Or.inr ⟨he, hv'⟩
      have split := (ncard_le_ncard sub).trans (ncard_union_le _ _)
      have deg := degree_bound hu hv
      have pascal := Nat.choose_eq_choose_pred_add (n := S.ncard) (k := r) (by omega) (by omega)
      have mono := Nat.choose_le_choose r (show S.ncard - (s + 1) ≤ S.ncard - 1 by omega)
      omega
    · exact (low_degree_bound (by omega) hu hm (fun v hv => le_of_not_gt (fun h => high ⟨v, hv, h⟩))).trans
        (low_le_star (by omega) (by omega) hn)

/-- The star bound already holds at `n ≥ 1 + r³(k−1)²`. -/
theorem upper_bound_of_pred_range {n r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hn : r ^ 3 * (k - 1) ^ 2 + 1 ≤ n) (E : Set (Set (Fin n))) (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ n.choose r - (n - k + 1).choose r := by
  have hk' : k - 1 + 1 = k := by omega
  have hle : k - 1 ≤ r ^ 3 * (k - 1) ^ 2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have b := upper_on hr (k - 1) (univ : Set (Fin n)) E (by simpa using hn)
    (fun e he => ⟨subset_univ _, hu e he⟩) (by simpa only [NoMatching, hk'] using hm)
  simpa only [ncard_univ, Nat.card_fin, show n - (k - 1) = n - k + 1 by omega] using b

/-- Erdős matching upper bound for an `r`-uniform family with no `k`-matching,
in the elementary polynomial range `4 * r ^ 3 * k ^ 2 ≤ n`. -/
theorem upper_bound {n r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) (hn : 4 * r ^ 3 * k ^ 2 ≤ n)
    (E : Set (Set (Fin n))) (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ n.choose r - (n - k + 1).choose r := by
  apply upper_bound_of_pred_range hr hk _ E hu hm
  have lt : r ^ 3 * (k - 1) ^ 2 < r ^ 3 * k ^ 2 := Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (by omega) (by decide)) (by positivity)
  rw [Nat.mul_assoc] at hn
  omega

end Erdos1020.Large
