import FormalConjecturesUtil

/-!
# Transversals and rich hitting sets for finite families

The family is indexed, so coincident lists still count separately. In `greedy_near_cover`,
spending `q` vertices halves the number of unhit indices when every list has at least
`r > 0` elements of `W` and `W.card ≤ r * q`.
-/

namespace EGApprox
open Finset

variable {V ι : Type*} [DecidableEq V]

/-- A maximum-degree vertex in the list–vertex incidence graph hits at least `1/q`
of the indices. -/
private lemma hit_point (W : Finset V) (F : Finset ι) (L : ι → Finset V)
    (hW : W.Nonempty) {r q : ℕ} (hr : 0 < r) (hw : W.card ≤ r * q)
    (hl : ∀ i ∈ F, L i ⊆ W ∧ r ≤ (L i).card) :
    ∃ x ∈ W, F.card ≤ q * (F.filter fun i ↦ x ∈ L i).card := by
  classical
  obtain ⟨x, hx, hm⟩ := W.exists_max_image (fun x ↦ (F.filter fun i ↦ x ∈ L i).card) hW
  refine ⟨x, hx, Nat.le_of_mul_le_mul_left (c := r) ?_ hr⟩
  have hc := Finset.card_mul_le_card_mul (s := F) (t := W) (fun i x ↦ x ∈ L i)
    (m := r) (n := (F.filter fun i ↦ x ∈ L i).card) (fun i hi ↦ by
      simpa only [bipartiteAbove, filter_mem_eq_inter, inter_eq_right.mpr (hl i hi).1]
        using (hl i hi).2) hm
  calc
    r * F.card = F.card * r := Nat.mul_comm ..
    _ ≤ W.card * _ := hc
    _ ≤ (r * q) * _ := Nat.mul_le_mul_right _ hw
    _ = _ := Nat.mul_assoc ..

/-- With `t` greedy choices the unhit count `m` satisfies `(q+t)*m ≤ q*F.card`.
Taking `t = q` avoids any exponential estimates for a single halving. -/
private lemma hit_budget (W : Finset V) (F : Finset ι) (L : ι → Finset V)
    {r q : ℕ} (hr : 0 < r) (hw : W.card ≤ r * q)
    (hl : ∀ i ∈ F, L i ⊆ W ∧ r ≤ (L i).card) (t : ℕ) :
    ∃ U ⊆ W, U.card ≤ t ∧
      (q + t) * (F.filter fun i ↦ Disjoint (L i) U).card ≤ q * F.card := by
  classical
  induction t generalizing F with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ t ih =>
    by_cases hF : F.Nonempty
    · obtain ⟨j, hj⟩ := hF
      have hW : W.Nonempty := (card_pos.mp (hr.trans_le (hl j hj).2)).mono (hl j hj).1
      obtain ⟨x, hx, hdeg⟩ := hit_point W F L hW hr hw hl
      let B := F.filter fun i ↦ x ∉ L i
      obtain ⟨U, hU, hcard, hpot⟩ := ih B (fun i hi ↦ hl i (mem_filter.mp hi).1)
      refine ⟨insert x U, insert_subset hx hU, (card_insert_le ..).trans (Nat.succ_le_succ hcard), ?_⟩
      have hnew : (F.filter fun i ↦ Disjoint (L i) (insert x U)) =
          B.filter fun i ↦ Disjoint (L i) U := by
        ext i
        simp only [B, mem_filter, disjoint_insert_right, and_assoc]
      rw [hnew, Nat.add_succ, Nat.succ_mul]
      have hsplit : (F.filter fun i ↦ x ∈ L i).card + B.card = F.card :=
        card_filter_add_card_filter_not _
      have hrem : (B.filter fun i ↦ Disjoint (L i) U).card ≤ F.card :=
        (card_filter_le ..).trans (card_filter_le ..)
      calc
        _ ≤ q * B.card + q * (F.filter fun i ↦ x ∈ L i).card :=
          Nat.add_le_add hpot (hrem.trans hdeg)
        _ = q * F.card := by rw [← Nat.mul_add, Nat.add_comm B.card, hsplit]
    · exact ⟨∅, empty_subset _, by simp, by simp [not_nonempty_iff_eq_empty.mp hF]⟩

/-- A pool of size at most `q * b` misses at most a `2⁻ᵇ` fraction of the indexed lists.
The budget does not depend on the number of lists for fixed `b`. -/
lemma greedy_near_cover (W : Finset V) (F : Finset ι) (L : ι → Finset V)
    {r q : ℕ} (hr : 0 < r) (hq : 0 < q) (hw : W.card ≤ r * q)
    (hl : ∀ i ∈ F, L i ⊆ W ∧ r ≤ (L i).card) (b : ℕ) :
    ∃ U ⊆ W, U.card ≤ q * b ∧
      2 ^ b * (F.filter fun i ↦ Disjoint (L i) U).card ≤ F.card := by
  classical
  induction b with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ b ih =>
    obtain ⟨U, hU, hcard, hmiss⟩ := ih
    let B := F.filter fun i ↦ Disjoint (L i) U
    obtain ⟨T, hT, hTc, hpot⟩ := hit_budget W B L hr hw (fun i hi ↦ hl i (mem_filter.mp hi).1) q
    refine ⟨U ∪ T, union_subset hU hT, ?_, ?_⟩
    · rw [Nat.mul_succ]
      exact (card_union_le ..).trans (Nat.add_le_add hcard hTc)
    · have hnew : (F.filter fun i ↦ Disjoint (L i) (U ∪ T)) =
          B.filter fun i ↦ Disjoint (L i) T := by
        ext i
        simp only [B, mem_filter, disjoint_union_right, and_assoc]
      have hhalf : 2 * (B.filter fun i ↦ Disjoint (L i) T).card ≤ B.card := by
        apply Nat.le_of_mul_le_mul_left (c := q) _ hq
        rwa [← Nat.mul_assoc, Nat.mul_two]
      rw [hnew, pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hhalf).trans hmiss

/-- Owner-band form: client `i` fails if *any* one of its `J`-indexed lists misses the
pool. In particular, take two tags in `J` for two alternative-owner lists per client. -/
lemma greedy_owner_pool {κ : Type*} (W : Finset V) (F : Finset ι) (J : Finset κ)
    (L : ι → κ → Finset V) {r : ℕ} (hr : 0 < r)
    (hl : ∀ i ∈ F, ∀ j ∈ J, L i j ⊆ W ∧ r ≤ (L i j).card) (b : ℕ) :
    ∃ U ⊆ W, U.card ≤ (W.card / r + 1) * b ∧
      2 ^ b * (F.filter fun i ↦ ∃ j ∈ J, Disjoint (L i j) U).card ≤ F.card * J.card := by
  classical
  let P := F ×ˢ J
  let M (p : ι × κ) := L p.1 p.2
  obtain ⟨U, hU, hUc, hMiss⟩ := greedy_near_cover W P M hr (Nat.succ_pos _)
    (Nat.lt_mul_div_succ _ hr).le (fun p hp ↦ hl _ (mem_product.mp hp).1 _ (mem_product.mp hp).2) b
  let B := P.filter fun p ↦ Disjoint (M p) U
  have hsub : (F.filter fun i ↦ ∃ j ∈ J, Disjoint (L i j) U) ⊆ B.image Prod.fst := by
    intro i hi
    obtain ⟨hi, j, hj, h⟩ := mem_filter.mp hi
    exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, h⟩, rfl⟩
  refine ⟨U, hU, hUc, ?_⟩
  exact (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_image_le)).trans
    (hMiss.trans_eq (card_product F J))

/-- Use any given power-of-two upper bound to choose the number of halving blocks. -/
lemma greedy_hit_of_card_lt_pow (W : Finset V) (F : Finset ι) (L : ι → Finset V)
    {r q : ℕ} (hr : 0 < r) (hq : 0 < q) (hw : W.card ≤ r * q)
    (hl : ∀ i ∈ F, L i ⊆ W ∧ r ≤ (L i).card) (b : ℕ) (hF : F.card < 2 ^ b) :
    ∃ U ⊆ W, U.card ≤ q * b ∧ ∀ i ∈ F, (L i ∩ U).Nonempty := by
  obtain ⟨U, hU, hcard, hmiss⟩ := greedy_near_cover W F L hr hq hw hl b
  have hz : (F.filter fun i ↦ Disjoint (L i) U).card = 0 := by
    by_contra hn
    exact hF.not_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)).trans hmiss)
  exact ⟨U, hU, hcard, fun i hi ↦ not_disjoint_iff_nonempty_inter.mp
    (card_filter_eq_zero_iff.mp hz i hi)⟩

/-- A logarithmic-size transversal, with no nonemptiness assumptions on `F` or `W`. -/
lemma greedy_transversal (W : Finset V) (F : Finset ι) (L : ι → Finset V)
    {r : ℕ} (hr : 0 < r) (hl : ∀ i ∈ F, L i ⊆ W ∧ r ≤ (L i).card) :
    ∃ U ⊆ W, U.card ≤ (W.card / r + 1) * (Nat.log2 F.card + 1) ∧
      ∀ i ∈ F, (L i ∩ U).Nonempty :=
  greedy_hit_of_card_lt_pow W F L hr (Nat.succ_pos _) (Nat.lt_mul_div_succ _ hr).le hl _
    Nat.lt_log2_self

/-- Iterate full transversals on the unused vertices. The slack `t * (q * b)` in the
list sizes is an upper bound on all vertices that can be used in the `t` rounds. -/
lemma greedy_multi_hit (W : Finset V) (F : Finset ι) (L : ι → Finset V)
    {r q : ℕ} (hr : 0 < r) (hq : 0 < q) (hw : W.card ≤ r * q)
    (b : ℕ) (hF : F.card < 2 ^ b) (t : ℕ)
    (hl : ∀ i ∈ F, L i ⊆ W ∧ r + t * (q * b) ≤ (L i).card) :
    ∃ U ⊆ W, U.card ≤ t * (q * b) ∧ ∀ i ∈ F, t ≤ (L i ∩ U).card := by
  induction t with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ t ih =>
    have hcost := Nat.mul_le_mul_right (q * b) (Nat.le_succ t)
    obtain ⟨U, hU, hUc, hOld⟩ := ih (fun i hi ↦
      ⟨(hl i hi).1, (Nat.add_le_add_left hcost r).trans (hl i hi).2⟩)
    have hrest (i) (hi : i ∈ F) : L i \ U ⊆ W \ U ∧ r ≤ (L i \ U).card := by
      refine ⟨sdiff_subset_sdiff_left U (hl i hi).1, ?_⟩
      apply Nat.le_of_add_le_add_right (b := U.card)
      exact ((Nat.add_le_add_left (hUc.trans hcost) r).trans (hl i hi).2).trans
        card_le_card_sdiff_add_card
    obtain ⟨T, hT, hTc, hHit⟩ := greedy_hit_of_card_lt_pow (W \ U) F (fun i ↦ L i \ U)
      hr hq ((card_le_card sdiff_subset).trans hw) hrest b hF
    refine ⟨U ∪ T, union_subset hU (hT.trans sdiff_subset), ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact (card_union_le ..).trans (Nat.add_le_add hUc hTc)
    · intro i hi
      have hUT : Disjoint U T := disjoint_sdiff.mono_right hT
      rw [inter_union_distrib_left, card_union_of_disjoint (hUT.mono inter_subset_right inter_subset_right)]
      have hNew : (L i ∩ T).Nonempty := (hHit i hi).mono (inter_subset_inter_right sdiff_subset)
      exact Nat.add_le_add (hOld i hi) (card_pos.mpr hNew)

/-- Rich CFS lists admit a common small pool with `k^62` *distinct* hits on every list. -/
lemma rich_hit (W : Finset V) (F : Finset (Finset V)) (k : ℕ) (hk : 1000 ≤ k)
    (hn : W.card ≤ k ^ 100) (hF : F.card ≤ k ^ 300)
    (hsets : ∀ L ∈ F, L ⊆ W ∧ k ^ 89 ≤ L.card) :
    ∃ U ⊆ W, U.card ≤ k ^ 76 ∧ ∀ L ∈ F, k ^ 62 ≤ (L ∩ U).card := by
  have hk₀ : 0 < k := by omega
  have hk₂ : 2 ≤ k := by omega
  let r := k ^ 89 - k ^ 76
  have hd : 2 * k ^ 76 ≤ k ^ 89 := calc
    _ ≤ k * k ^ 76 := Nat.mul_le_mul_right _ hk₂
    _ = k ^ 77 := (pow_succ' k 76).symm
    _ ≤ _ := Nat.pow_le_pow_right hk₀ (by decide)
  have hhalf : k ^ 89 ≤ 2 * r := by dsimp [r]; omega
  have hr : 0 < r := by have := pow_pos hk₀ 89; omega
  have hw : W.card ≤ r * (2 * k ^ 11) := calc
    _ ≤ k ^ 100 := hn
    _ = k ^ 89 * k ^ 11 := pow_add k 89 11
    _ ≤ (2 * r) * k ^ 11 := Nat.mul_le_mul_right _ hhalf
    _ = _ := by ac_rfl
  let b := (k.log2 + 1) * 300
  have hb : F.card < 2 ^ b := by
    dsimp [b]
    rw [pow_mul]
    apply hF.trans_lt
    gcongr
    exact Nat.lt_log2_self
  have hlog : k.log2 + 1 ≤ k ^ 2 := calc
    _ ≤ k + 1 := Nat.succ_le_succ (Nat.log2_le_self k)
    _ ≤ k * 2 := by omega
    _ ≤ k * k := Nat.mul_le_mul_left _ hk₂
    _ = _ := (pow_two k).symm
  have hc : (2 * k ^ 11) * b ≤ k ^ 14 := calc
    _ = k ^ 11 * (600 * (k.log2 + 1)) := by dsimp [b]; ring
    _ ≤ k ^ 11 * (k * k ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (show 600 ≤ k by omega) hlog)
    _ = _ := by ring
  have htotal : k ^ 62 * ((2 * k ^ 11) * b) ≤ k ^ 76 := calc
    _ ≤ k ^ 62 * k ^ 14 := Nat.mul_le_mul_left _ hc
    _ = _ := (pow_add k 62 14).symm
  have hslack : r + k ^ 62 * ((2 * k ^ 11) * b) ≤ k ^ 89 := by dsimp [r]; omega
  obtain ⟨U, hU, hUc, hHit⟩ := greedy_multi_hit W F id hr (by positivity) hw b hb (k ^ 62)
    (fun L hL ↦ ⟨(hsets L hL).1, hslack.trans (hsets L hL).2⟩)
  exact ⟨U, hU, hUc.trans htotal, hHit⟩

end EGApprox
