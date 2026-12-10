import Submission.LargeN

/-!
Sharp matching upper bound for `n ≥ (r^2 + 1) * (r - 1) * (k - 1) + 1`.
The low-degree case is compared with the full `(k-1)`-point hitting family.
The existing degree-deletion and matching-cover lemmas supply the combinatorial step.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

namespace EMCLargeN

/-- Telescoping Pascal's identity bounds the loss from deleting `d` points. -/
theorem choose_delete_loss {N q d : ℕ} (hq : 0 < q) (hd : d ≤ N) :
    N.choose q ≤ (N - d).choose q + d * (N - 1).choose (q - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hi := ih (by omega)
    have hp := Nat.choose_eq_choose_pred_add (n := N - d) (k := q) (by omega) hq
    have hm := Nat.choose_le_choose (q - 1) (show N - d - 1 ≤ N - 1 by omega)
    have he : N - d - 1 = N - (d + 1) := by omega
    rw [he] at hp hm
    calc
      N.choose q ≤ (N - d).choose q + d * (N - 1).choose (q - 1) := hi
      _ ≤ (N - (d + 1)).choose q + (d + 1) * (N - 1).choose (q - 1) := by
        rw [hp]
        nlinarith

/-- The deletion loss in a denominator-free form. -/
theorem choose_delete_weighted {N q d : ℕ} (hN : 0 < N) (hq : 0 < q) (hd : d ≤ N) :
    N * N.choose q ≤ N * (N - d).choose q + d * q * N.choose q := by
  have hl := Nat.mul_le_mul_left N (choose_delete_loss hq hd)
  have hb := Nat.add_one_mul_choose_eq (N - 1) (q - 1)
  rw [Nat.sub_add_cancel hN, Nat.sub_add_cancel hq] at hb
  nlinarith [hb]

/-- Counting sets with exactly one point in a prescribed `s`-point set. -/
theorem full_star_lower {n r s : ℕ} (hr : 0 < r) (hs : s ≤ n) :
    s * (n - s).choose (r - 1) ≤ n.choose r - (n - s).choose r := by
  have h : ∀ t : ℕ, (n - s).choose r + t * (n - s).choose (r - 1) ≤
      (n - s + t).choose r := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hm := Nat.choose_le_choose (r - 1) (show n - s ≤ n - s + t by omega)
      change (n - s).choose r + (t + 1) * (n - s).choose (r - 1) ≤
        (n - s + t + 1).choose r
      rw [Nat.choose_succ_left _ _ hr]
      nlinarith
  have ht := h s
  rw [Nat.sub_add_cancel hs] at ht
  omega

/-- The linear threshold accommodates the clique construction when `k ≥ 2`. -/
theorem linear_product_size {n r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hn : (r ^ 2 + 1) * (r - 1) * (k - 1) + 1 ≤ n) : r * k + 1 ≤ n := by
  have hrsq : r ≤ r ^ 2 := le_self_pow (by omega) (by decide : 2 ≠ 0)
  have hc : 2 * r ≤ (r ^ 2 + 1) * (r - 1) := by
    calc
      2 * r = r * 2 := Nat.mul_comm _ _
      _ ≤ (r ^ 2 + 1) * (r - 1) := Nat.mul_le_mul (by omega) (by omega)
  calc
    r * k + 1 ≤ r * (2 * (k - 1)) + 1 := by gcongr; omega
    _ = (2 * r) * (k - 1) + 1 := by ring
    _ ≤ (r ^ 2 + 1) * (r - 1) * (k - 1) + 1 := by gcongr
    _ ≤ n := hn

/-- Nonbase size consequences of the linear threshold. -/
theorem linear_sizes {n r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hn : (r ^ 2 + 1) * (r - 1) * (k - 1) + 1 ≤ n) : r + 1 ≤ n ∧ k + 1 ≤ n := by
  have hp := linear_product_size hr hk hn
  have hR : r ≤ r * k := by
    simpa using Nat.mul_le_mul_left r (show 1 ≤ k by omega)
  have hK : k ≤ r * k := by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ r by omega)
  omega

/-- Deleting a vertex preserves the linear threshold for `k-1`. -/
theorem linear_delete_size {n r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hn : (r ^ 2 + 1) * (r - 1) * (k - 1) + 1 ≤ n) :
    (r ^ 2 + 1) * (r - 1) * (k - 1 - 1) + 1 ≤ n - 1 := by
  have hc : 0 < (r ^ 2 + 1) * (r - 1) := Nat.mul_pos (by omega) (by omega)
  have := Nat.mul_lt_mul_of_pos_left (show k - 1 - 1 < k - 1 by omega) hc
  omega

/-- The key comparison for `s ≥ 2`, using all `s` stars rather than a single star. -/
theorem linear_choose_comparison {n r s : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s)
    (hn : (r ^ 2 + 1) * (r - 1) * s + 1 ≤ n) :
    r ^ 2 * s * (n - 2).choose (r - 2) ≤ (n - s).choose (r - 1) := by
  have hprod : r * (s + 1) + 1 ≤ n := linear_product_size hr (by omega) (by simpa using hn)
  have hsr : s + r ≤ n := by nlinarith
  let N := n - 2
  let q := r - 2
  let d := s - 2
  let a := n - s - q
  let B := N.choose q
  let D := (n - s).choose q
  have hN : 0 < N := by dsimp [N]; omega
  have hq : 0 < q := by dsimp [q]; omega
  have hd : d ≤ N := by dsimp [d, N]; omega
  have ha : a ≤ N := by dsimp [a, q, N]; omega
  have hindex : N - d = n - s := by dsimp [N, d]; omega
  have hl : N * B ≤ N * D + d * q * B := by
    simpa only [B, D, hindex] using choose_delete_weighted hN hq hd
  have hmargin : r ^ 2 * (r - 1) * s + d * q ≤ a := by
    have hq' : r - 1 = q + 1 := by dsimp [q]; omega
    have hd' : d + 2 = s := by dsimp [d]; omega
    have ha' : a + s + q = n := by dsimp [a, q]; omega
    have hrest : d * q + s + q ≤ (r - 1) * s + 1 := by
      rw [hq', ← hd']
      nlinarith
    nlinarith [hn]
  have hscaled : N * (a * B) ≤ N * (a * D + d * q * B) := by
    have h1 := Nat.mul_le_mul_left a hl
    have h2 := Nat.mul_le_mul_right (d * q * B) ha
    nlinarith
  have hcancel : a * B ≤ a * D + d * q * B :=
    Nat.le_of_mul_le_mul_left hscaled hN
  have hbound : r ^ 2 * (r - 1) * s * B ≤ a * D := by
    have hm := Nat.mul_le_mul_right B hmargin
    nlinarith
  have hb := Nat.choose_succ_right_eq (n - s) q
  have hq' : q + 1 = r - 1 := by dsimp [q]; omega
  rw [hq'] at hb
  apply Nat.le_of_mul_le_mul_right (c := r - 1) ?_ (by omega)
  change r ^ 2 * s * B * (r - 1) ≤ (n - s).choose (r - 1) * (r - 1)
  calc
    r ^ 2 * s * B * (r - 1) = r ^ 2 * (r - 1) * s * B := by ring
    _ ≤ a * D := hbound
    _ = (n - s).choose (r - 1) * (r - 1) := by simpa [a, D, Nat.mul_comm] using hb.symm

/-- Low degrees give the full hitting-family bound at the linear threshold. -/
theorem low_degree_count_le_full_star {n r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hn : (r ^ 2 + 1) * (r - 1) * (k - 1) + 1 ≤ n) :
    r ^ 2 * (k - 1) ^ 2 * (n - 2).choose (r - 2) ≤
      n.choose r - (n - k + 1).choose r := by
  have hprod := linear_product_size hr hk hn
  have hkn : k ≤ n := by
    have : k ≤ r * k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ r by omega)
    omega
  by_cases hk2 : k = 2
  · have hold : r ^ 2 * (r - 1) * (k - 1) ^ 2 + 1 ≤ n := by
      subst k
      simp only [Nat.reduceSub, one_pow, Nat.mul_one] at hn ⊢
      nlinarith
    exact (low_degree_count_le_star (by omega) (by omega) (large_cover_size hold)).trans
      (single_star_le (by omega) hk hkn)
  have hi : n - (k - 1) = n - k + 1 := by omega
  calc
    r ^ 2 * (k - 1) ^ 2 * (n - 2).choose (r - 2) =
        (k - 1) * (r ^ 2 * (k - 1) * (n - 2).choose (r - 2)) := by ring
    _ ≤ (k - 1) * (n - (k - 1)).choose (r - 1) :=
      Nat.mul_le_mul_left _ (linear_choose_comparison hr (by omega) hn)
    _ ≤ n.choose r - (n - (k - 1)).choose r := full_star_lower (by omega) (by omega)
    _ = n.choose r - (n - k + 1).choose r := by rw [hi]

variable {α : Type*} [Finite α]

/-- Sharp linear large-n upper bound, uniformly over all finite ground sets.
The induction keeps the ambient type fixed and deletes a point from `S`. -/
theorem linear_large_n_upper_bound (r : ℕ) (hr : 3 ≤ r) (k : ℕ) (hk : 1 ≤ k)
    (S : Set α) (F : Set (Set α)) (hlarge : (r ^ 2 + 1) * (r - 1) * (k - 1) + 1 ≤ S.ncard)
    (hsub : ∀ e ∈ F, e ⊆ S) (hunif : ∀ e ∈ F, e.ncard = r)
    (hmatching : NoMatching F k) :
    F.ncard ≤ S.ncard.choose r - (S.ncard - k + 1).choose r := by
  classical
  induction k using Nat.strong_induction_on generalizing S F with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst k
      have hF : F = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro e he
        exact hmatching ⟨{e}, Set.singleton_subset_iff.mpr he, by simp, by simp⟩
      rw [hF, Set.ncard_empty]
      exact Nat.zero_le _
    have hk2 : 2 ≤ k := by omega
    obtain ⟨hnr, hnk⟩ := linear_sizes hr hk2 hlarge
    by_cases hhigh : ∃ x ∈ S,
        r * (k - 1) * (S.ncard - 2).choose (r - 2) < {e ∈ F | x ∈ e}.ncard
    · obtain ⟨x, hx, hdeg⟩ := hhigh
      have hnom := delete_noMatching hk2 hunif hsub hmatching hx hdeg
      have hsize0 : (r ^ 2 + 1) * (r - 1) * (k - 1 - 1) + 1 ≤ (S \ {x}).ncard := by
        rw [Set.ncard_sdiff_singleton_of_mem hx]
        exact linear_delete_size hr hk2 hlarge
      have hsub0 : ∀ e ∈ {e ∈ F | x ∉ e}, e ⊆ S \ {x} := by
        intro e he z hz
        refine ⟨hsub e he.1 hz, ?_⟩
        intro hzX
        exact he.2 ((Set.mem_singleton_iff.mp hzX) ▸ hz)
      have hi := ih (k - 1) (by omega) (by omega) (S \ {x}) {e ∈ F | x ∉ e}
        hsize0 hsub0 (fun e he ↦ hunif e he.1) hnom
      rw [Set.ncard_sdiff_singleton_of_mem hx] at hi
      have hpartition : {e ∈ F | x ∉ e}.ncard + {e ∈ F | x ∈ e}.ncard = F.ncard := by
        have h := Set.ncard_sdiff_add_ncard_of_subset
          (s := {e ∈ F | x ∈ e}) (t := F) (fun _ he ↦ he.1)
        simpa only [Set.sdiff_sep_self] using h
      calc
        F.ncard = {e ∈ F | x ∉ e}.ncard + {e ∈ F | x ∈ e}.ncard := hpartition.symm
        _ ≤ ((S.ncard - 1).choose r - ((S.ncard - 1) - (k - 1) + 1).choose r) +
            (S.ncard - 1).choose (r - 1) := Nat.add_le_add hi (degree_le hunif hsub hx)
        _ = S.ncard.choose r - (S.ncard - k + 1).choose r :=
          star_recurrence (by omega) hk2 (by omega)
    · have hdeg : ∀ x ∈ S, {e ∈ F | x ∈ e}.ncard ≤
          r * (k - 1) * (S.ncard - 2).choose (r - 2) := by
        intro x hx
        exact le_of_not_gt (fun h ↦ hhigh ⟨x, hx, h⟩)
      obtain ⟨T, hTS, hTcard, hcover⟩ := exists_small_cover (by omega) hunif hsub hmatching
      calc
        F.ncard ≤ T.ncard * (r * (k - 1) * (S.ncard - 2).choose (r - 2)) :=
          card_le_cover_mul hcover (fun x hx ↦ hdeg x (hTS hx))
        _ ≤ (r * (k - 1)) * (r * (k - 1) * (S.ncard - 2).choose (r - 2)) :=
          Nat.mul_le_mul_right _ hTcard
        _ = r ^ 2 * (k - 1) ^ 2 * (S.ncard - 2).choose (r - 2) := by ring
        _ ≤ S.ncard.choose r - (S.ncard - k + 1).choose r :=
          low_degree_count_le_full_star hr hk2 hlarge

/-- The sharp pointwise upper bound for hypergraphs on `Fin n`.
No assumption on `H.vertexSet` is required beyond the given ambient type. -/
theorem hypergraph_linear_large_n_upper_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hlarge : (r ^ 2 + 1) * (r - 1) * (k - 1) + 1 ≤ n) (H : Hypergraph (Fin n))
    (hunif : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hmatching : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ n.choose r - (n - k + 1).choose r := by
  have h := linear_large_n_upper_bound r hr k (by omega) (Set.univ : Set (Fin n)) H.edgeSet
    (by simpa using hlarge) (fun e _ ↦ Set.subset_univ e) hunif hmatching
  simpa using h


end EMCLargeN
