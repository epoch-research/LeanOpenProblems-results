import Submission.LargeN

/-!
# A linear-in-matching-size large-vertex range

The binomial estimates below improve the elementary high-degree argument to
`n ≥ 2*r^3*k`. This still does not prove the sharp intermediate range.
-/

namespace EMCInfrastructure

/-- A binomial difference is bounded by the number of deleted rows times the
largest row increment. -/
theorem choose_delete_bound {n r j : ℕ} (hr : 2 ≤ r) (hj : j < n) :
    (n - 1).choose (r - 1) ≤ (n - j - 1).choose (r - 1) +
      j * (n - 2).choose (r - 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hi := ih (by omega)
    have hp := Nat.choose_succ_left (n - j - 2) (r - 1) (by omega)
    rw [show n - j - 2 + 1 = n - j - 1 by omega,
      show r - 1 - 1 = r - 2 by omega] at hp
    have hm := Nat.choose_le_choose (r - 2) (show n - j - 2 ≤ n - 2 by omega)
    rw [hp] at hi
    have heq : n - (j + 1) - 1 = n - j - 2 := by omega
    rw [heq]
    nlinarith

/-- The difference of two binomial coefficients dominates the number of
removed rows times their smallest increment. -/
theorem star_choose_lower {n r j : ℕ} (hr : 0 < r) (hj : j ≤ n) :
    j * (n - j).choose (r - 1) ≤ n.choose r - (n - j).choose r := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hi := ih (by omega)
    have hp := Nat.choose_succ_left (n - (j + 1)) r hr
    rw [show n - (j + 1) + 1 = n - j by omega] at hp
    have hm := Nat.choose_le_choose (r - 1) (show n - (j + 1) ≤ n - j by omega)
    have hm' := Nat.mul_le_mul_left j hm
    have hc := Nat.choose_le_choose r (show n - j ≤ n by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- A coarse Bonferroni lower bound which keeps the number of centers. -/
theorem star_choose_bonferroni {n r j : ℕ} (hr : 2 ≤ r) (hj : j < n) :
    j * (n - 1).choose (r - 1) ≤
      (n.choose r - (n - j).choose r) + j * j * (n - 2).choose (r - 2) := by
  have hd := choose_delete_bound hr hj
  have hm := Nat.choose_le_choose (r - 1) (show n - j - 1 ≤ n - j by omega)
  have hl := star_choose_lower (r := r) (by omega) hj.le
  have hmul := Nat.mul_le_mul_left j (hd.trans (Nat.add_le_add_right hm _))
  nlinarith

/-- The linear threshold is above the matching vertex requirement. -/
theorem linearN_mul_le {n r k : ℕ} (hn : 2 * r ^ 3 * k ≤ n) : r * k ≤ n := by
  have hr2 : r ≤ r * r := Nat.le_mul_self r
  have hr3 : r ≤ r ^ 3 := by nlinarith [Nat.mul_le_mul_left r hr2]
  exact (Nat.mul_le_mul_right k (show r ≤ 2 * r ^ 3 by omega)).trans hn

/-- A one-vertex deletion preserves the linear threshold for the next induction step. -/
theorem linearN_margin {n r j : ℕ} (hr : 3 ≤ r)
    (hn : 2 * r ^ 3 * (j + 1) ≤ n) : 2 * r ^ 3 * j + 2 ≤ n := by
  have hpow : 1 ≤ r ^ 3 := by nlinarith [Nat.pow_le_pow_left hr 3]
  nlinarith

/-- In the linear range, the low-degree cover estimate is below the full cover-star. -/
theorem linearN_low_degree_lt {n r j : ℕ} (hr : 3 ≤ r) (hj : 0 < j)
    (hn : 2 * r ^ 3 * (j + 1) ≤ n) :
    (r * j) * (r * j * (n - 2).choose (r - 2)) <
      n.choose r - (n - j).choose r := by
  have hmul := linearN_mul_le hn
  have hrn : r ≤ n := (Nat.le_mul_of_pos_right r (by omega : 0 < j + 1)).trans hmul
  have hjn : j < n := by nlinarith
  have hmargin := linearN_margin hr hn
  have hr2 : r ≤ r * r := Nat.le_mul_self r
  have hr3 : r ≤ r ^ 3 := by nlinarith [Nat.mul_le_mul_left r hr2]
  have hcoef : (r * r + 1) * (r - 1) ≤ 2 * r ^ 3 := by
    calc
      _ ≤ (r * r + 1) * r := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ 2 * r ^ 3 := by nlinarith
  have hco : (r * r + 1) * j * (r - 1) < n - 1 := by
    have h := Nat.mul_le_mul_right j hcoef
    have heq : (r * r + 1) * j * (r - 1) = (r * r + 1) * (r - 1) * j := by ring
    rw [heq]
    omega
  have hpos : 0 < (n - 2).choose (r - 2) := Nat.choose_pos (by omega)
  have hid := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
  rw [show n - 2 + 1 = n - 1 by omega, show r - 2 + 1 = r - 1 by omega] at hid
  have hlt := Nat.mul_lt_mul_of_pos_right hco hpos
  rw [hid] at hlt
  have hA : (r * r + 1) * j * (n - 2).choose (r - 2) <
      (n - 1).choose (r - 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := r - 1)
    calc
      _ = ((r * r + 1) * j * (r - 1)) * (n - 2).choose (r - 2) := by ring
      _ < (n - 1).choose (r - 1) * (r - 1) := hlt
  have hB := Nat.mul_lt_mul_of_pos_left hA hj
  have hlow : (r * j) * (r * j * (n - 2).choose (r - 2)) +
      j * j * (n - 2).choose (r - 2) < j * (n - 1).choose (r - 1) := by
    convert hB using 1; ring
  have hb := star_choose_bonferroni (r := r) (by omega) hjn
  omega

/-- Large-n upper bound for a uniform family on any finite ambient vertex set.
Keeping the ambient set explicit makes vertex deletion an ordinary set difference. -/
theorem family_ncard_le_linearN {α : Type*} {r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    {S : Set α} (hS : S.Finite) (hn : 2 * r ^ 3 * k ≤ S.ncard)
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
    have hmul := linearN_mul_le hn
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
      have hlt := linearN_low_degree_lt hr hjpos hn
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
    have hn₀ : 2 * r ^ 3 * j ≤ (S \ {v}).ncard := by
      rw [hSc]
      have := linearN_margin hr hn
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

/-- The cover-star construction is extremal in an explicit linear-in-k range. -/
theorem extremalCount_linearN {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : 2 * r ^ 3 * k ≤ n) :
    extremalCount n r k = n.choose r - (n - k + 1).choose r := by
  have hmul := linearN_mul_le hn
  apply le_antisymm
  · apply (extremalCount_le_iff _ _ _ _).mpr
    intro E hu hno
    simpa using family_ncard_le_linearN hr hk (S := (Set.univ : Set (Fin n)))
      Set.finite_univ (by simpa using hn) (fun e _ => Set.subset_univ e) hu hno
  · exact coverStar_lower_bound hk
      ((Nat.le_mul_of_pos_left k (by omega : 0 < r)).trans hmul)

/-- The original two-candidate maximum formula in the same large-n range.
This is not a theorem about the unresolved intermediate vertex range. -/
theorem extremalCount_linearN_formula {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hn : 2 * r ^ 3 * k ≤ n) :
    extremalCount n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  have hmul := linearN_mul_le hn
  have hl := clique_lower_bound (r := r) (k := k) (by omega) hk
    (show r * k - 1 ≤ n by omega)
  rw [extremalCount_linearN hr hk hn] at hl ⊢
  exact (max_eq_right hl).symm

end EMCInfrastructure
