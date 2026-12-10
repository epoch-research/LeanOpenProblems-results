import Submission.Infrastructure

/-!
# An elementary large-vertex range of the Erdős matching formula

The range here is deliberately non-sharp: `r ≥ 3` and `n ≥ r^3*k^2`.
The proof uses a maximum-matching cover, a high-degree vertex, and induction
on the forbidden matching size. It does not address the intermediate range.
-/

namespace EMCInfrastructure

open Set

/-- Deleting a fixed contained set gives the standard bound on a codegree. -/
theorem containing_family_bound {α : Type*} {S T : Set α} (hS : S.Finite)
    (hTS : T ⊆ S) {E : Set (Set α)} {r : ℕ}
    (hsub : ∀ e ∈ E, e ⊆ S) (hu : ∀ e ∈ E, e.ncard = r)
    (hcontains : ∀ e ∈ E, T ⊆ e) :
    E.ncard ≤ (S.ncard - T.ncard).choose (r - T.ncard) := by
  have hi : Set.InjOn (fun e : Set α => e \ T) E := by
    intro e he f hf h
    change e \ T = f \ T at h
    have heq := Set.sdiff_union_of_subset (hcontains e he)
    have hfq := Set.sdiff_union_of_subset (hcontains f hf)
    rw [← heq, ← hfq, h]
  rw [← hi.ncard_image]
  have hb := uniform_ncard_le_choose (S := S \ T) hS.sdiff
    (E := (fun e : Set α => e \ T) '' E)
    (r := r - T.ncard)
    (by rintro _ ⟨e, he, rfl⟩; exact Set.sdiff_subset_sdiff_left (hsub e he))
    (by
      rintro _ ⟨e, he, rfl⟩
      rw [Set.ncard_sdiff (hcontains e he) (hS.subset hTS), hu e he])
  simpa only [Set.ncard_sdiff hTS (hS.subset hTS)] using hb

/-- A union bound for families meeting a finite vertex cover. -/
theorem family_bound_of_cover {α : Type*} {E : Set (Set α)} {T : Set α}
    (hT : T.Finite) {d : ℕ} (hcover : ∀ e ∈ E, (e ∩ T).Nonempty)
    (hdeg : ∀ v ∈ T, {e ∈ E | v ∈ e}.ncard ≤ d) : E.ncard ≤ T.ncard * d := by
  classical
  have heq : E = ⋃ v ∈ T, {e ∈ E | v ∈ e} := by
    ext e
    constructor
    · intro he
      obtain ⟨v, hve, hvT⟩ := hcover e he
      exact Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hvT, he, hve⟩⟩
    · intro he
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp he
      obtain ⟨_, he, _⟩ := Set.mem_iUnion.mp hv
      exact he
  calc
    E.ncard = (⋃ v ∈ T, {e ∈ E | v ∈ e}).ncard := congrArg Set.ncard heq
    _ ≤ ∑ᶠ v ∈ T, {e ∈ E | v ∈ e}.ncard := hT.ncard_biUnion_le _
    _ ≤ T.ncard * d := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hT, Set.ncard_eq_toFinset_card T hT]
      exact (Finset.sum_le_sum (fun v hv => hdeg v (hT.mem_toFinset.mp hv))).trans_eq
        (by simp)

/-- A sufficiently high-degree vertex can extend any matching avoiding it. -/
theorem avoiding_no_matching_of_high_degree {α : Type*} {S : Set α}
    (hS : S.Finite) {E : Set (Set α)} {r j : ℕ} {v : α} (hvS : v ∈ S)
    (hsub : ∀ e ∈ E, e ⊆ S) (hu : ∀ e ∈ E, e.ncard = r)
    (hno : ¬ ∃ M ⊆ E, M.ncard = j + 1 ∧ M.PairwiseDisjoint id)
    (hdeg : r * j * (S.ncard - 2).choose (r - 2) < {e ∈ E | v ∈ e}.ncard) :
    ¬ ∃ M ⊆ {e ∈ E | v ∉ e}, M.ncard = j ∧ M.PairwiseDisjoint id := by
  classical
  rintro ⟨M, hM, hc, hd⟩
  have hEf : E.Finite := hS.powerset.subset (fun e he => hsub e he)
  have hMf : M.Finite := hEf.subset (fun e he => (hM he).1)
  let U : Set α := ⋃ e ∈ M, e
  have hUS : U ⊆ S := Set.iUnion₂_subset (fun e he => hsub e (hM he).1)
  have hvU : v ∉ U := by
    intro hv
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hv
    obtain ⟨heM, hve⟩ := Set.mem_iUnion.mp he
    exact (hM heM).2 hve
  have hUc : U.ncard = r * j := by
    rw [matching_union_ncard hMf (fun e he => hS.subset (hsub e (hM he).1))
      (fun e he => hu e (hM he).1) hd, hc, Nat.mul_comm]
  let B : Set (Set α) := {e ∈ E | v ∈ e ∧ (e ∩ U).Nonempty}
  have hB : B.ncard ≤ r * j * (S.ncard - 2).choose (r - 2) := by
    rw [← hUc]
    apply family_bound_of_cover (hS.subset hUS) (fun e he => he.2.2)
    intro w hw
    have hne : v ≠ w := fun h => hvU (h ▸ hw)
    have hb := containing_family_bound hS
      (T := {v, w}) (Set.insert_subset_iff.mpr ⟨hvS, Set.singleton_subset_iff.mpr (hUS hw)⟩)
      (E := {e ∈ B | w ∈ e}) (r := r)
      (fun e he => hsub e he.1.1) (fun e he => hu e he.1.1)
      (fun e he => Set.insert_subset_iff.mpr ⟨he.1.2.1, Set.singleton_subset_iff.mpr he.2⟩)
    simpa [Set.ncard_insert_of_notMem, hne] using hb
  have hnot : ¬ {e ∈ E | v ∈ e} ⊆ B := by
    intro h
    have := Set.ncard_le_ncard h (hEf.subset (fun e he => he.1))
    omega
  obtain ⟨e, he, heB⟩ := Set.not_subset.mp hnot
  have hmiss : ¬ (e ∩ U).Nonempty := fun h => heB ⟨he.1, he.2, h⟩
  have heM : e ∉ M := fun h => (hM h).2 he.2
  apply hno ⟨insert e M, Set.insert_subset_iff.mpr ⟨he.1, fun f hf => (hM hf).1⟩, ?_, ?_⟩
  · rw [Set.ncard_insert_of_notMem heM hMf, hc]
  · apply hd.insert
    intro f hf _
    apply Set.disjoint_left.mpr
    intro x hxe hxf
    exact hmiss ⟨x, hxe, Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr ⟨hf, hxf⟩⟩⟩

/-- Elementary arithmetic consequences of the deliberately loose threshold. -/
theorem largeN_mul_le {n r k : ℕ} (hn : r ^ 3 * k ^ 2 ≤ n) : r * k ≤ n := by
  have hr2 : r ≤ r * r := Nat.le_mul_self r
  have hr3 : r ≤ r ^ 3 := by nlinarith [Nat.mul_le_mul_left r hr2]
  exact (Nat.mul_le_mul hr3 (by nlinarith [Nat.le_mul_self k] : k ≤ k ^ 2)).trans hn

/-- The induction leaves a margin of at least two vertices. -/
theorem largeN_margin {n r j : ℕ} (hr : 3 ≤ r)
    (hn : r ^ 3 * (j + 1) ^ 2 ≤ n) : r ^ 3 * j ^ 2 + 2 ≤ n := by
  have hpow : 2 ≤ r ^ 3 := by nlinarith [Nat.pow_le_pow_left hr 3]
  have hj : j ^ 2 + 1 ≤ (j + 1) ^ 2 := by nlinarith only [Nat.zero_le j]
  have hm := Nat.mul_le_mul_left (r ^ 3) hj
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

/-- The low-degree cover estimate is smaller than a single full star. -/
theorem largeN_low_degree_lt {n r j : ℕ} (hr : 3 ≤ r) (hj : 0 < j)
    (hn : r ^ 3 * (j + 1) ^ 2 ≤ n) :
    (r * j) * (r * j * (n - 2).choose (r - 2)) < (n - 1).choose (r - 1) := by
  have hmul := largeN_mul_le hn
  have hrn : r ≤ n := (Nat.le_mul_of_pos_right r (by omega : 0 < j + 1)).trans hmul
  have hmargin := largeN_margin hr hn
  have hcoeff : (r * j) * (r * j) * (r - 1) < n - 1 := by
    have hle := Nat.mul_le_mul_left ((r * j) * (r * j)) (Nat.sub_le r 1)
    have heq : (r * j) * (r * j) * r = r ^ 3 * j ^ 2 := by ring
    rw [heq] at hle
    omega
  have hpos : 0 < (n - 2).choose (r - 2) := Nat.choose_pos (by omega)
  have hid := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
  rw [show n - 2 + 1 = n - 1 by omega, show r - 2 + 1 = r - 1 by omega] at hid
  have hlt := Nat.mul_lt_mul_of_pos_right hcoeff hpos
  rw [hid] at hlt
  apply Nat.lt_of_mul_lt_mul_right (a := r - 1)
  calc
    (r * j * (r * j * (n - 2).choose (r - 2))) * (r - 1) =
        (r * j * (r * j) * (r - 1)) * (n - 2).choose (r - 2) := by ring
    _ < (n - 1).choose (r - 1) * (r - 1) := hlt

/-- A single full star is contained in the numerical `(k-1)`-star bound. -/
theorem one_star_le_star {n r j : ℕ} (hr : 0 < r) (hn : 0 < n)
    (hj : 0 < j) (hjn : j ≤ n) :
    (n - 1).choose (r - 1) ≤ n.choose r - (n - j).choose r := by
  have hp := Nat.choose_succ_left (n - 1) r hr
  rw [Nat.sub_add_cancel hn] at hp
  have hm := Nat.choose_le_choose r (show n - j ≤ n - 1 by omega)
  omega

/-- Large-n upper bound for a uniform family on any finite ambient vertex set.
Keeping the ambient set explicit makes vertex deletion an ordinary set difference. -/
theorem family_ncard_le_largeN {α : Type*} {r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    {S : Set α} (hS : S.Finite) (hn : r ^ 3 * k ^ 2 ≤ S.ncard)
    {E : Set (Set α)} (hsub : ∀ e ∈ E, e ⊆ S) (hu : ∀ e ∈ E, e.ncard = r)
    (hno : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ S.ncard.choose r - (S.ncard - k + 1).choose r := by
  classical
  induction k generalizing S E with
  | zero => omega
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      have he := (no_one_matching_iff_empty E).mp hno
      simp [he]
    have hjpos : 0 < j := by omega
    have hEf : E.Finite := hS.powerset.subset (fun e he => hsub e he)
    have hmul := largeN_mul_le hn
    have hkn : j + 1 ≤ S.ncard :=
      (Nat.le_mul_of_pos_left (j + 1) (by omega : 0 < r)).trans hmul
    have hrn : r ≤ S.ncard := (Nat.le_mul_of_pos_right r hk).trans hmul
    have hnpos : 0 < S.ncard := by omega
    have hidx : S.ncard - (j + 1) + 1 = S.ncard - j := by omega
    change E.ncard ≤ S.ncard.choose r - (S.ncard - (j + 1) + 1).choose r
    rw [hidx]
    by_contra hbad
    have hex : ∃ v ∈ S,
        r * j * (S.ncard - 2).choose (r - 2) < {e ∈ E | v ∈ e}.ncard := by
      by_contra h
      have hall : ∀ v ∈ S, {e ∈ E | v ∈ e}.ncard ≤
          r * j * (S.ncard - 2).choose (r - 2) := by
        intro v hv
        exact Nat.le_of_not_gt (fun hvd => h ⟨v, hv, hvd⟩)
      obtain ⟨C, hCf, hCc, hCcover⟩ := exists_small_cover hEf (by omega : 0 < r) hu hno
      have hCI : (C ∩ S).ncard ≤ r * j := by
        have : (C ∩ S).ncard ≤ r * (j + 1 - 1) :=
          (Set.ncard_le_ncard Set.inter_subset_left hCf).trans hCc
        simpa using this
      have hcover : ∀ e ∈ E, (e ∩ (C ∩ S)).Nonempty := by
        intro e he
        obtain ⟨v, hve, hvC⟩ := hCcover e he
        exact ⟨v, hve, hvC, hsub e he hve⟩
      have hb := family_bound_of_cover (hCf.inter_of_left S) hcover
        (fun v hv => hall v hv.2)
      have hb' := hb.trans (Nat.mul_le_mul_right
        (r * j * (S.ncard - 2).choose (r - 2)) hCI)
      have hlt := largeN_low_degree_lt hr hjpos hn
      have hstar := one_star_le_star (r := r) (by omega) hnpos hjpos (by omega)
      omega
    obtain ⟨v, hvS, hvdeg⟩ := hex
    let E₀ : Set (Set α) := {e ∈ E | v ∉ e}
    let E₁ : Set (Set α) := {e ∈ E | v ∈ e}
    have hno₀ : ¬ ∃ M ⊆ E₀, M.ncard = j ∧ M.PairwiseDisjoint id :=
      avoiding_no_matching_of_high_degree hS hvS hsub hu hno hvdeg
    have hsub₀ : ∀ e ∈ E₀, e ⊆ S \ {v} := by
      intro e he x hx
      exact ⟨hsub e he.1 hx, fun hxv => he.2 (Set.mem_singleton_iff.mp hxv ▸ hx)⟩
    have hSc : (S \ {v}).ncard = S.ncard - 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hvS) (Set.finite_singleton v),
        Set.ncard_singleton]
    have hn₀ : r ^ 3 * j ^ 2 ≤ (S \ {v}).ncard := by
      rw [hSc]
      have := largeN_margin hr hn
      omega
    have hb₀ := ih hjpos hS.sdiff hn₀ hsub₀ (fun e he => hu e he.1) hno₀
    rw [hSc, show S.ncard - 1 - j + 1 = S.ncard - j by omega] at hb₀
    have hb₁ : E₁.ncard ≤ (S.ncard - 1).choose (r - 1) := by
      have hb := containing_family_bound hS (Set.singleton_subset_iff.mpr hvS)
        (E := E₁) (r := r) (fun e he => hsub e he.1) (fun e he => hu e he.1)
        (fun e he => Set.singleton_subset_iff.mpr he.2)
      simpa only [Set.ncard_singleton] using hb
    have heq : E = E₀ ∪ E₁ := by
      ext e
      simp only [E₀, E₁, Set.mem_union, Set.mem_ofPred_eq]
      tauto
    have hb := Set.ncard_union_le E₀ E₁
    rw [← heq] at hb
    have hchoose := Nat.choose_succ_left (S.ncard - 1) r (by omega)
    rw [Nat.sub_add_cancel hnpos] at hchoose
    have hmono := Nat.choose_le_choose r (show S.ncard - j ≤ S.ncard - 1 by omega)
    omega

/-- The cover-star construction is extremal in a safe, explicit polynomial range. -/
theorem extremalCount_largeN {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r ^ 3 * k ^ 2 ≤ n) :
    extremalCount n r k = n.choose r - (n - k + 1).choose r := by
  have hmul := largeN_mul_le hn
  apply le_antisymm
  · apply (extremalCount_le_iff _ _ _ _).mpr
    intro E hu hno
    simpa using family_ncard_le_largeN hr hk (S := (Set.univ : Set (Fin n)))
      Set.finite_univ (by simpa using hn) (fun e _ => Set.subset_univ e) hu hno
  · exact coverStar_lower_bound hk
      ((Nat.le_mul_of_pos_left k (by omega : 0 < r)).trans hmul)

/-- The original two-candidate maximum formula in the same large-n range.
This is not a theorem about the unresolved intermediate vertex range. -/
theorem extremalCount_largeN_formula {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r ^ 3 * k ^ 2 ≤ n) :
    extremalCount n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  have hmul := largeN_mul_le hn
  have hl := clique_lower_bound (r := r) (k := k) (by omega) hk
    (show r * k - 1 ≤ n by omega)
  rw [extremalCount_largeN hr hk hn] at hl ⊢
  exact (max_eq_right hl).symm

end EMCInfrastructure
