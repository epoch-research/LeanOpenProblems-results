import FormalConjecturesUtil

/-!
# Helper Lemmas for Erdős Problem 181

Structural lemmas for the hypercube graph, Hamming weight parity, and bipartite Ramsey reduction.
-/

namespace Erdos181

open SimpleGraph Finset Classical

/-- `u` is a back-neighbor of `v` if `v` is obtained from `u` by flipping a single `false` bit to `true`. -/
def IsBackNeighbor {n : ℕ} (u v : Fin n → Bool) : Prop :=
  ∃ i : Fin n, u i = false ∧ v = Function.update u i true

/-- The Hamming weight (number of `true` bits) of a hypercube vertex. -/
noncomputable def weight {n : ℕ} (u : Fin n → Bool) : ℕ :=
  (univ.filter (fun i : Fin n => u i = true)).card

lemma filter_ne_update_self {n : ℕ} (u : Fin n → Bool) (i : Fin n) (b : Bool) (hb : u i ≠ b) :
    univ.filter (fun j : Fin n => u j ≠ Function.update u i b j) = {i} := by
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hj
    by_contra hji
    rw [Function.update_of_ne hji] at hj
    exact hj rfl
  · rintro rfl
    simpa [Function.update_self] using hb

lemma isBackNeighbor_imp_adj {n : ℕ} {u v : Fin n → Bool} (h : IsBackNeighbor u v) :
    (hypercube n).Adj u v := by
  rcases h with ⟨i, hui, rfl⟩
  rw [hypercube_adj, filter_ne_update_self u i true (by simp [hui]), card_singleton]

lemma hypercube_adj_iff_isBackNeighbor {n : ℕ} (u v : Fin n → Bool) :
    (hypercube n).Adj u v ↔ IsBackNeighbor u v ∨ IsBackNeighbor v u := by
  constructor
  · intro hadj
    rw [hypercube_adj, card_eq_one] at hadj
    rcases hadj with ⟨i, hi⟩
    have mem_i : i ∈ univ.filter (fun j : Fin n => u j ≠ v j) := by
      rw [hi]; exact mem_singleton_self i
    simp only [mem_filter, mem_univ, true_and] at mem_i
    have eq_of_ne : ∀ j : Fin n, j ≠ i → u j = v j := by
      intro j hj
      by_contra hne
      have hjmem : j ∈ ({i} : Finset (Fin n)) := by
        rw [← hi]
        simp [hne]
      exact hj (mem_singleton.mp hjmem)
    cases hui : u i
    · left
      refine ⟨i, hui, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        cases hvi : v j <;> simp_all
      · rw [Function.update_of_ne hj, eq_of_ne j hj]
    · right
      have hvi : v i = false := by cases hv : v i <;> simp_all
      refine ⟨i, hvi, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, hui]
      · rw [Function.update_of_ne hj, eq_of_ne j hj]
  · rintro (h | h)
    · exact isBackNeighbor_imp_adj h
    · exact (isBackNeighbor_imp_adj h).symm

lemma weight_update_true {n : ℕ} (u : Fin n → Bool) (i : Fin n) (hui : u i = false) :
    weight (Function.update u i true) = weight u + 1 := by
  unfold weight
  have hsub : univ.filter (fun j : Fin n => Function.update u i true j = true) =
      insert i (univ.filter (fun j : Fin n => u j = true)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; simp [hj]
  have hnotmem : i ∉ univ.filter (fun j : Fin n => u j = true) := by
    simp [hui]
  rw [hsub, card_insert_of_notMem hnotmem]

lemma isBackNeighbor_weight {n : ℕ} {u v : Fin n → Bool} (h : IsBackNeighbor u v) :
    weight v = weight u + 1 := by
  rcases h with ⟨i, hui, rfl⟩
  exact weight_update_true u i hui

lemma hypercube_adj_parity_ne {n : ℕ} {u v : Fin n → Bool} (h : (hypercube n).Adj u v) :
    weight u % 2 ≠ weight v % 2 := by
  rw [hypercube_adj_iff_isBackNeighbor] at h
  rcases h with h | h
  · have hw := isBackNeighbor_weight h
    omega
  · have hw := isBackNeighbor_weight h
    omega

/-- Top-level bipartite Ramsey density reduction on `Fin (M + M)`. -/
lemma bipartite_density_dichotomy (M : ℕ) (C : SimpleGraph (Fin (M + M))) :
    2 * (univ.filter (fun p : Fin M × Fin M =>
      C.Adj (Fin.castAdd M p.1) (Fin.natAdd M p.2))).card ≥ M ^ 2 ∨
    2 * (univ.filter (fun p : Fin M × Fin M =>
      Cᶜ.Adj (Fin.castAdd M p.1) (Fin.natAdd M p.2))).card ≥ M ^ 2 := by
  have hdisj : ∀ p : Fin M × Fin M,
      Cᶜ.Adj (Fin.castAdd M p.1) (Fin.natAdd M p.2) ↔
      ¬ C.Adj (Fin.castAdd M p.1) (Fin.natAdd M p.2) := by
    intro p
    rw [compl_adj]
    have hne : Fin.castAdd M p.1 ≠ Fin.natAdd M p.2 := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    exact and_iff_right hne
  have hfilter : univ.filter (fun p : Fin M × Fin M =>
      Cᶜ.Adj (Fin.castAdd M p.1) (Fin.natAdd M p.2)) =
      univ.filter (fun p : Fin M × Fin M =>
      ¬ C.Adj (Fin.castAdd M p.1) (Fin.natAdd M p.2)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, hdisj p]
  have hsum : (univ.filter (fun p : Fin M × Fin M =>
      C.Adj (Fin.castAdd M p.1) (Fin.natAdd M p.2))).card +
      (univ.filter (fun p : Fin M × Fin M =>
      ¬ C.Adj (Fin.castAdd M p.1) (Fin.natAdd M p.2))).card = M ^ 2 := by
    rw [card_filter_add_card_filter_not]
    simp [sq]
  rw [hfilter]
  omega

/-- Any bipartite embedding of `hypercube n` into `Fin M` (preserving adjacency from even-weight
to odd-weight vertices and injective on each parity class) yields a `Copy` of `hypercube n` in `H`. -/
noncomputable def copyOfBipartiteEmbedding {n M : ℕ} (H : SimpleGraph (Fin (M + M)))
    (f : (Fin n → Bool) → Fin M)
    (hinj : ∀ u v : Fin n → Bool, weight u % 2 = weight v % 2 → f u = f v → u = v)
    (hadj : ∀ u v : Fin n → Bool, (hypercube n).Adj u v → weight u % 2 = 0 →
      H.Adj (Fin.castAdd M (f u)) (Fin.natAdd M (f v))) :
    (hypercube n).Copy H where
  toHom :=
    { toFun := fun u => if weight u % 2 = 0 then Fin.castAdd M (f u) else Fin.natAdd M (f u)
      map_rel' := by
        intro u v huv
        have hpar := hypercube_adj_parity_ne huv
        by_cases hu : weight u % 2 = 0
        · have hv : weight v % 2 ≠ 0 := by omega
          simp only [hu, ↓reduceIte, hv]
          exact hadj u v huv hu
        · have hv : weight v % 2 = 0 := by omega
          simp only [hu, ↓reduceIte, hv]
          exact (hadj v u huv.symm hv).symm }
  injective' := by
    intro u v huv
    dsimp at huv
    by_cases hu : weight u % 2 = 0 <;> by_cases hv : weight v % 2 = 0
    · simp only [hu, hv, ↓reduceIte] at huv
      exact hinj u v (by omega) (Fin.castAdd_injective M M huv)
    · simp only [hu, hv, ↓reduceIte] at huv
      have hval := congrArg Fin.val huv
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    · simp only [hu, hv, ↓reduceIte] at huv
      have hval := congrArg Fin.val huv
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    · simp only [hu, hv, ↓reduceIte] at huv
      exact hinj u v (by omega) (Fin.natAdd_injective M M huv)

/-- Recursive coordinate characterization of adjacency in `hypercube (k + 1)`. -/
lemma hypercube_succ_adj {k : ℕ} (x y : Fin (k + 1) → Bool) :
    (hypercube (k + 1)).Adj x y ↔
      (x 0 = y 0 ∧ (hypercube k).Adj (Fin.tail x) (Fin.tail y)) ∨
      (x 0 ≠ y 0 ∧ Fin.tail x = Fin.tail y) := by
  rw [hypercube_adj, hypercube_adj]
  have hsplit : (univ.filter (fun i : Fin (k + 1) => x i ≠ y i)).card =
      (if x 0 ≠ y 0 then 1 else 0) +
      (univ.filter (fun i : Fin k => Fin.tail x i ≠ Fin.tail y i)).card := by
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y]
    have hbij : (univ.filter (fun i : Fin (k + 1) =>
        Fin.cons (x 0) (Fin.tail x) i ≠ Fin.cons (y 0) (Fin.tail y) i)).card =
        ((insert (0 : Fin (k + 1)) (univ.map ⟨Fin.succ, Fin.succ_injective k⟩)).filter
          (fun i : Fin (k + 1) =>
            Fin.cons (x 0) (Fin.tail x) i ≠ Fin.cons (y 0) (Fin.tail y) i)).card := by
      congr 2
      ext i
      simp only [mem_univ, mem_insert, mem_map, Function.Embedding.coeFn_mk, true_and, true_iff]
      exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
    rw [hbij, filter_insert]
    have hnotmem : (0 : Fin (k + 1)) ∉
        (univ.map ⟨Fin.succ, Fin.succ_injective k⟩).filter
          (fun i : Fin (k + 1) =>
            Fin.cons (x 0) (Fin.tail x) i ≠ Fin.cons (y 0) (Fin.tail y) i) := by
      simp [Fin.succ_ne_zero]
    have hmap : ((univ.map ⟨Fin.succ, Fin.succ_injective k⟩).filter
          (fun i : Fin (k + 1) =>
            Fin.cons (x 0) (Fin.tail x) i ≠ Fin.cons (y 0) (Fin.tail y) i)).card =
        (univ.filter (fun i : Fin k => Fin.tail x i ≠ Fin.tail y i)).card := by
      rw [filter_map, card_map]
      rfl
    split_ifs with h0
    · rw [card_insert_of_notMem hnotmem, hmap, add_comm]; rfl
    · rw [hmap, zero_add]; rfl
  rw [hsplit]
  by_cases h0 : x 0 = y 0
  · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, zero_add, true_and, false_and, or_false]
  · have hite : (if x 0 ≠ y 0 then 1 else 0) = 1 := if_pos h0
    rw [hite]
    simp only [h0, ne_eq, not_false_eq_true, false_and, true_and, false_or]
    have htail : (univ.filter (fun i : Fin k => Fin.tail x i ≠ Fin.tail y i)).card = 0 ↔
        Fin.tail x = Fin.tail y := by
      rw [card_eq_zero, filter_eq_empty_iff]
      simp [funext_iff]
    rw [← htail]
    exact Nat.add_eq_left

/-- Reduction of `diagonalGraphRamsey (hypercube n) ≤ M + M` to bipartite embedding on `Fin M`
with density at least `1 / 2`. -/
lemma diagonalGraphRamsey_hypercube_le_of_bipartite {n M : ℕ}
    (h_embed : ∀ (R : Fin M → Fin M → Prop),
      2 * (univ.filter (fun p : Fin M × Fin M => R p.1 p.2)).card ≥ M ^ 2 →
      ∃ f : (Fin n → Bool) → Fin M,
        (∀ u v : Fin n → Bool, weight u % 2 = weight v % 2 → f u = f v → u = v) ∧
        (∀ u v : Fin n → Bool, (hypercube n).Adj u v → weight u % 2 = 0 → R (f u) (f v))) :
    diagonalGraphRamsey (hypercube n) ≤ M + M := by
  unfold diagonalGraphRamsey graphRamsey
  apply Nat.sInf_le
  intro C
  rcases bipartite_density_dichotomy M C with hC | hCc
  · left
    rcases h_embed (fun a b => C.Adj (Fin.castAdd M a) (Fin.natAdd M b)) (by convert hC) with ⟨f, hinj, hadj⟩
    exact ⟨copyOfBipartiteEmbedding C f hinj hadj⟩
  · right
    rcases h_embed (fun a b => Cᶜ.Adj (Fin.castAdd M a) (Fin.natAdd M b)) (by convert hCc) with ⟨f, hinj, hadj⟩
    exact ⟨copyOfBipartiteEmbedding Cᶜ f hinj hadj⟩

/-- Sorting-free Harmonic Hall / Greedy Selection Lemma: if `∑ x ∈ S, 1 / |A x| ≤ 1` and
`|A x| ≥ 1` for all `x ∈ S`, then there exists an injective choice `f x ∈ A x` on `S`. -/
lemma exists_injOn_of_sum_inv_card_le_one {α β : Type*} [Nonempty β]
    (S : Finset α) (A : α → Finset β)
    (h_pos : ∀ x ∈ S, 1 ≤ (A x).card)
    (h_sum : ∑ x ∈ S, ((A x).card : ℝ)⁻¹ ≤ 1) :
    ∃ f : α → β, Set.InjOn f S ∧ ∀ x ∈ S, f x ∈ A x := by
  induction' S using Finset.strongInduction with S ih
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => Classical.arbitrary β, by simp, by simp⟩
  · obtain ⟨x₀, hx₀S, hmax⟩ := S.exists_max_image (fun x => (A x).card) hne
    let S' := S.erase x₀
    have hS'_ssub : S' ⊂ S := erase_ssubset hx₀S
    have h_pos' : ∀ x ∈ S', 1 ≤ (A x).card := fun x hx => h_pos x (mem_of_mem_erase hx)
    have h_sum' : ∑ x ∈ S', ((A x).card : ℝ)⁻¹ ≤ 1 := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset x₀ S) ?_) h_sum
      intro x _ _
      positivity
    obtain ⟨f', hf'_inj, hf'_mem⟩ := ih S' hS'_ssub h_pos' h_sum'
    have hcard_S : (S.card : ℝ) ≤ (A x₀).card := by
      have hx₀_pos : (0 : ℝ) < (A x₀).card := by exact_mod_cast h_pos x₀ hx₀S
      have hle : ∑ x ∈ S, ((A x₀).card : ℝ)⁻¹ ≤ ∑ x ∈ S, ((A x).card : ℝ)⁻¹ := by
        apply sum_le_sum
        intro x hx
        have hx_pos : (0 : ℝ) < (A x).card := by exact_mod_cast h_pos x hx
        exact inv_anti₀ hx_pos (by exact_mod_cast hmax x hx)
      rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at hle
      have hdiv : (S.card : ℝ) / (A x₀).card ≤ 1 := le_trans hle h_sum
      have hmul := (div_le_iff₀ hx₀_pos).mp hdiv
      linarith
    have hcard_lt : (S'.image f').card < (A x₀).card := by
      have himg : (S'.image f').card ≤ S'.card := card_image_le
      have hS' : S'.card + 1 = S.card := card_erase_add_one hx₀S
      have h1 : S.card ≤ (A x₀).card := by exact_mod_cast hcard_S
      omega
    obtain ⟨v₀, hv₀A, hv₀_not_img⟩ := exists_mem_notMem_of_card_lt_card hcard_lt
    refine ⟨Function.update f' x₀ v₀, ?_, ?_⟩
    · intro a ha b hb hab
      by_cases ha0 : a = x₀ <;> by_cases hb0 : b = x₀
      · rw [ha0, hb0]
      · subst ha0
        rw [Function.update_self, Function.update_of_ne hb0] at hab
        exfalso
        exact hv₀_not_img (mem_image.mpr ⟨b, mem_erase.mpr ⟨hb0, hb⟩, hab.symm⟩)
      · subst hb0
        rw [Function.update_self, Function.update_of_ne ha0] at hab
        exfalso
        exact hv₀_not_img (mem_image.mpr ⟨a, mem_erase.mpr ⟨ha0, ha⟩, hab⟩)
      · rw [Function.update_of_ne ha0, Function.update_of_ne hb0] at hab
        exact hf'_inj (mem_erase.mpr ⟨ha0, ha⟩) (mem_erase.mpr ⟨hb0, hb⟩) hab
    · intro x hx
      by_cases hx0 : x = x₀
      · subst hx0; simpa using hv₀A
      · rw [Function.update_of_ne hx0]
        exact hf'_mem x (mem_erase.mpr ⟨hx0, hx⟩)

/-- Zero-sorting median threshold lemma: for any finite nonempty `A` and any degree function
`deg : α → ℕ` bounded by `B`, the maximum threshold `m ≤ B` satisfied by at least half of `A`
also has `deg v ≤ m` for at least half of `A`. -/
lemma exists_median_threshold {α : Type*} (A : Finset α) (hA : A.Nonempty)
    (B : ℕ) (deg : α → ℕ) (hdeg : ∀ v ∈ A, deg v ≤ B) :
    ∃ m ≤ B,
      2 * (A.filter (fun v => deg v ≥ m)).card ≥ A.card ∧
      2 * (A.filter (fun v => deg v ≤ m)).card ≥ A.card := by
  let S := (range (B + 1)).filter (fun d => 2 * (A.filter (fun v => deg v ≥ d)).card ≥ A.card)
  have h0 : 0 ∈ S := by
    simp only [S, mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have hAll : A.filter (fun v => deg v ≥ 0) = A := filter_true_of_mem (fun _ _ => Nat.zero_le _)
    rw [hAll]
    omega
  let m := S.max' ⟨0, h0⟩
  have hmS : m ∈ S := max'_mem S ⟨0, h0⟩
  have hm_prop : m < B + 1 ∧ 2 * (A.filter (fun v => deg v ≥ m)).card ≥ A.card := by
    simpa [S] using hmS
  refine ⟨m, by omega, hm_prop.2, ?_⟩
  have h_lt : 2 * (A.filter (fun v => deg v ≥ m + 1)).card < A.card := by
    by_contra hge
    have hge' : 2 * (A.filter (fun v => deg v ≥ m + 1)).card ≥ A.card := by omega
    by_cases hmB : m + 1 < B + 1
    · have hm1S : m + 1 ∈ S := by
        simp only [S, mem_filter, mem_range]
        exact ⟨hmB, hge'⟩
      have hle : m + 1 ≤ m := le_max' S (m + 1) hm1S
      omega
    · have hemp : A.filter (fun v => deg v ≥ m + 1) = ∅ := by
        rw [filter_eq_empty_iff]
        intro v hv
        have := hdeg v hv
        omega
      have hpos : 0 < A.card := card_pos.mpr hA
      rw [hemp, card_empty] at hge'
      omega
  have hpart : (A.filter (fun v => deg v ≥ m + 1)).card +
      (A.filter (fun v => ¬ (deg v ≥ m + 1))).card = A.card :=
    card_filter_add_card_filter_not (fun v => deg v ≥ m + 1)
  have hfilt : A.filter (fun v => ¬ (deg v ≥ m + 1)) = A.filter (fun v => deg v ≤ m) := by
    ext v
    simp only [mem_filter, and_congr_right_iff]
    intro _
    omega
  rw [hfilt] at hpart
  omega

/-- Exact density non-decrease under median threshold filtering: for `A⁺ = A.filter (deg v ≥ m)`,
`A.card * ∑ v ∈ A⁺, deg v ≥ A⁺.card * ∑ v ∈ A, deg v`. -/
lemma median_filter_sum_ge {α : Type*} (A : Finset α) (deg : α → ℕ) (m : ℕ) :
    let A_pos := A.filter (fun v => deg v ≥ m)
    A.card * (∑ v ∈ A_pos, deg v) ≥ A_pos.card * (∑ v ∈ A, deg v) := by
  intro A_pos
  let A_neg := A.filter (fun v => ¬ (deg v ≥ m))
  have hcard : A_pos.card + A_neg.card = A.card :=
    card_filter_add_card_filter_not (fun v => deg v ≥ m)
  have hsum : (∑ v ∈ A_pos, deg v) + (∑ v ∈ A_neg, deg v) = ∑ v ∈ A, deg v :=
    sum_filter_add_sum_filter_not A (fun v => deg v ≥ m) deg
  have hpos_ge : A_pos.card * m ≤ ∑ v ∈ A_pos, deg v := by
    calc A_pos.card * m = ∑ _v ∈ A_pos, m := by simp
      _ ≤ ∑ v ∈ A_pos, deg v := sum_le_sum (fun v hv => (mem_filter.mp hv).2)
  have hneg_le : ∑ v ∈ A_neg, deg v ≤ A_neg.card * m := by
    calc ∑ v ∈ A_neg, deg v ≤ ∑ _v ∈ A_neg, m := by
          apply sum_le_sum
          intro v hv
          have hlt : ¬ (deg v ≥ m) := (mem_filter.mp hv).2
          omega
      _ = A_neg.card * m := by simp
  have h1 : A_neg.card * (A_pos.card * m) ≤ A_neg.card * (∑ v ∈ A_pos, deg v) :=
    Nat.mul_le_mul_left A_neg.card hpos_ge
  have h2 : A_pos.card * (∑ v ∈ A_neg, deg v) ≤ A_pos.card * (A_neg.card * m) :=
    Nat.mul_le_mul_left A_pos.card hneg_le
  rw [← hcard, ← hsum, Nat.add_mul, Nat.mul_add]
  linarith

/-- Recursive Hamming weight formula for `x : Fin (k + 1) → Bool`. -/
lemma weight_succ {k : ℕ} (x : Fin (k + 1) → Bool) :
    weight x = (if x 0 = true then 1 else 0) + weight (Fin.tail x) := by
  unfold weight
  have hbij : (univ.filter (fun i : Fin (k + 1) => x i = true)).card =
      ((insert (0 : Fin (k + 1)) (univ.map ⟨Fin.succ, Fin.succ_injective k⟩)).filter
        (fun i : Fin (k + 1) => x i = true)).card := by
    congr 2
    ext i
    simp only [mem_univ, mem_insert, mem_map, Function.Embedding.coeFn_mk, true_and, true_iff]
    exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
  rw [hbij, filter_insert]
  have hnotmem : (0 : Fin (k + 1)) ∉
      (univ.map ⟨Fin.succ, Fin.succ_injective k⟩).filter (fun i : Fin (k + 1) => x i = true) := by
    simp [Fin.succ_ne_zero]
  have hmap : ((univ.map ⟨Fin.succ, Fin.succ_injective k⟩).filter
        (fun i : Fin (k + 1) => x i = true)).card =
      (univ.filter (fun i : Fin k => Fin.tail x i = true)).card := by
    rw [filter_map, card_map]
    rfl
  split_ifs with h0
  · rw [card_insert_of_notMem hnotmem, hmap, add_comm]
  · rw [hmap, zero_add]

lemma weight_cons {k : ℕ} (b : Bool) (w : Fin k → Bool) :
    weight (Fin.cons b w : Fin (k + 1) → Bool) = (if b = true then 1 else 0) + weight w := by
  rw [weight_succ]
  simp

/-- Predicate stating that `f : (Fin k → Bool) → Fin M` is a valid parity-injective bipartite
embedding of `hypercube k` into candidate sets `F` at parity offset `p`. -/
def IsBipartiteEmbedding {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F : (Fin k → Bool) → Finset (Fin M)) (f : (Fin k → Bool) → Fin M) : Prop :=
  (∀ x, f x ∈ F x) ∧
  (∀ u v, (weight u + p) % 2 = (weight v + p) % 2 → f u = f v → u = v) ∧
  (∀ u v, (hypercube k).Adj u v → (weight u + p) % 2 = 0 → R (f u) (f v))

/-- Gluing two embeddings `f₀, f₁ : (Fin k → Bool) → Fin M` along coordinate `0`. -/
def glueFun {k M : ℕ} (f₀ f₁ : (Fin k → Bool) → Fin M) (u : Fin (k + 1) → Bool) : Fin M :=
  if u 0 then f₁ (Fin.tail u) else f₀ (Fin.tail u)

/-- Stateless recursive gluing lemma for bipartite hypercube embeddings from dimension `k` to `k + 1`. -/
lemma glue_bipartite_embedding {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F : (Fin (k + 1) → Bool) → Finset (Fin M))
    (f₀ f₁ : (Fin k → Bool) → Fin M)
    (hf₀_mem : ∀ w, f₀ w ∈ F (Fin.cons false w))
    (hf₀_inj : ∀ u v, (weight u + p) % 2 = (weight v + p) % 2 → f₀ u = f₀ v → u = v)
    (hf₀_adj : ∀ u v, (hypercube k).Adj u v → (weight u + p) % 2 = 0 → R (f₀ u) (f₀ v))
    (hf₁_mem : ∀ w, f₁ w ∈ F (Fin.cons true w))
    (hf₁_cross : ∀ w, if (weight w + p) % 2 = 0 then R (f₀ w) (f₁ w) else R (f₁ w) (f₀ w))
    (hf₁_disj : ∀ u w, (weight u + p) % 2 = (weight w + p + 1) % 2 → f₁ w ≠ f₀ u)
    (hf₁_inj : ∀ u v, (weight u + p + 1) % 2 = (weight v + p + 1) % 2 → f₁ u = f₁ v → u = v)
    (hf₁_adj : ∀ u v, (hypercube k).Adj u v → (weight u + p + 1) % 2 = 0 → R (f₁ u) (f₁ v)) :
    IsBipartiteEmbedding R p F (glueFun f₀ f₁) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    dsimp [glueFun]
    have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hcons, hx0]
      exact hf₀_mem (Fin.tail x)
    · simp only [↓reduceIte]
      rw [← hcons, hx0]
      exact hf₁_mem (Fin.tail x)
  · intro u v hpar hfeq
    dsimp [glueFun] at hfeq
    have hwu := weight_succ u
    have hwv := weight_succ v
    cases hu0 : u 0 <;> cases hv0 : v 0
    · simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte] at hfeq hwu hwv
      have htail := hf₀_inj (Fin.tail u) (Fin.tail v) (by omega) hfeq
      rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, hu0, hv0, htail]
    · simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte] at hfeq hwu hwv
      exfalso
      exact hf₁_disj (Fin.tail u) (Fin.tail v) (by omega) hfeq.symm
    · simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte] at hfeq hwu hwv
      exfalso
      exact hf₁_disj (Fin.tail v) (Fin.tail u) (by omega) hfeq
    · simp only [hu0, hv0, ↓reduceIte] at hfeq hwu hwv
      have htail := hf₁_inj (Fin.tail u) (Fin.tail v) (by omega) hfeq
      rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, hu0, hv0, htail]
  · intro u v hadj hpar
    dsimp [glueFun]
    rw [hypercube_succ_adj] at hadj
    have hwu := weight_succ u
    have hwv := weight_succ v
    rcases hadj with ⟨h0, htail_adj⟩ | ⟨h0, htail_eq⟩
    · cases hu0 : u 0
      · have hv0 : v 0 = false := by rw [← h0, hu0]
        simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte] at hwu hwv ⊢
        exact hf₀_adj (Fin.tail u) (Fin.tail v) htail_adj (by omega)
      · have hv0 : v 0 = true := by rw [← h0, hu0]
        simp only [hu0, hv0, ↓reduceIte] at hwu hwv ⊢
        exact hf₁_adj (Fin.tail u) (Fin.tail v) htail_adj (by omega)
    · cases hu0 : u 0
      · have hv0 : v 0 = true := by
          cases hv : v 0
          · exfalso; apply h0; rw [hu0, hv]
          · rfl
        simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte] at hwu hwv ⊢
        rw [← htail_eq]
        have hcross := hf₁_cross (Fin.tail u)
        have hpar' : (weight (Fin.tail u) + p) % 2 = 0 := by omega
        simpa [hpar'] using hcross
      · have hv0 : v 0 = false := by
          cases hv : v 0
          · rfl
          · exfalso; apply h0; rw [hu0, hv]
        simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte] at hwu hwv ⊢
        rw [← htail_eq]
        have hcross := hf₁_cross (Fin.tail u)
        have hpar' : (weight (Fin.tail u) + p) % 2 ≠ 0 := by omega
        simpa [hpar'] using hcross

/-- Base case `k = 0` of recursive bipartite hypercube embedding: if the single candidate set
`F (fun i => i.elim0)` is nonempty, a valid embedding of `hypercube 0` exists. -/
lemma base_bipartite_embedding {M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F : (Fin 0 → Bool) → Finset (Fin M))
    (hne : (F (fun i => i.elim0)).Nonempty) :
    ∃ f : (Fin 0 → Bool) → Fin M, IsBipartiteEmbedding R p F f := by
  obtain ⟨v₀, hv₀⟩ := hne
  refine ⟨fun _ => v₀, ?_, ?_, ?_⟩
  · intro x
    have hx : x = (fun i => i.elim0) := Subsingleton.elim _ _
    rw [hx]
    exact hv₀
  · intro u v _ _
    exact Subsingleton.elim u v
  · intro u v hadj _
    exfalso
    exact (hypercube 0).ne_of_adj hadj (Subsingleton.elim u v)

/-- Candidate set `F₁` for the `1`-subcube after embedding the `0`-subcube via `f₀`. -/
noncomputable def nextCandidates1 {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F : (Fin (k + 1) → Bool) → Finset (Fin M))
    (f₀ : (Fin k → Bool) → Fin M) (w : Fin k → Bool) : Finset (Fin M) :=
  ((F (Fin.cons true w)).filter (fun y =>
    if (weight w + p) % 2 = 0 then R (f₀ w) y else R y (f₀ w))) \
  ((univ.filter (fun u : Fin k → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2)).image f₀)

/-- Inductive step `k → k + 1`: any valid embedding `f₀` of `hypercube k` into `F₀ ⊆ F (0, ·)`
and any valid embedding `f₁` of `hypercube k` into `nextCandidates1 R p F f₀` glue to a valid
embedding of `hypercube (k + 1)` into `F`. -/
lemma step_bipartite_embedding {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F : (Fin (k + 1) → Bool) → Finset (Fin M))
    (F₀ : (Fin k → Bool) → Finset (Fin M))
    (hF₀_sub : ∀ w, F₀ w ⊆ F (Fin.cons false w))
    (f₀ : (Fin k → Bool) → Fin M)
    (hf₀ : IsBipartiteEmbedding R p F₀ f₀)
    (f₁ : (Fin k → Bool) → Fin M)
    (hf₁ : IsBipartiteEmbedding R (p + 1) (nextCandidates1 R p F f₀) f₁) :
    IsBipartiteEmbedding R p F (glueFun f₀ f₁) := by
  rcases hf₀ with ⟨hf₀_mem, hf₀_inj, hf₀_adj⟩
  rcases hf₁ with ⟨hf₁_mem, hf₁_inj, hf₁_adj⟩
  apply glue_bipartite_embedding R p F f₀ f₁
  · exact fun w => hF₀_sub w (hf₀_mem w)
  · exact hf₀_inj
  · exact hf₀_adj
  · intro w
    have hm := hf₁_mem w
    simp only [nextCandidates1, mem_sdiff, mem_filter] at hm
    exact hm.1.1
  · intro w
    have hm := hf₁_mem w
    simp only [nextCandidates1, mem_sdiff, mem_filter] at hm
    exact hm.1.2
  · intro u w hpar hfeq
    have hm := hf₁_mem w
    simp only [nextCandidates1, mem_sdiff, mem_image, mem_filter, mem_univ, true_and] at hm
    exact hm.2 ⟨u, hpar, hfeq.symm⟩
  · exact hf₁_inj
  · exact hf₁_adj

/-- Recursive minimax / continuation value `gameVal R p F Φ` over valid bipartite embeddings of
`hypercube k` into `F`, assigning value `1` to empty leaf candidate sets. -/
noncomputable def gameVal {k M : ℕ} (R : Fin M → Fin M → Prop) :
    (p : ℕ) → (F : (Fin k → Bool) → Finset (Fin M)) →
    (((Fin k → Bool) → Fin M) → ℝ) → ℝ :=
  match k with
  | 0 => fun _ F Φ =>
      if h : (F (fun i => i.elim0)).Nonempty then
        (F (fun i => i.elim0)).inf' h (fun v₀ => Φ (fun _ => v₀))
      else 1
  | _ + 1 => fun p F Φ =>
      gameVal R p (fun w => F (Fin.cons false w)) (fun f₀ =>
        gameVal R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ =>
          Φ (glueFun f₀ f₁)))

/-- Fundamental theorem of `gameVal`: if `gameVal R p F Φ < 1`, there exists a valid bipartite
embedding `f` of `hypercube k` into `F` with `Φ f ≤ gameVal R p F Φ`. -/
lemma exists_bipartite_embedding_of_gameVal_lt_one {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F : (Fin k → Bool) → Finset (Fin M)) (Φ : ((Fin k → Bool) → Fin M) → ℝ),
      gameVal R p F Φ < 1 →
      ∃ f : (Fin k → Bool) → Fin M, IsBipartiteEmbedding R p F f ∧ Φ f ≤ gameVal R p F Φ := by
  induction k with
  | zero =>
    intro p F Φ hlt
    dsimp [gameVal] at hlt ⊢
    split_ifs at hlt with hne
    · rw [dif_pos hne]
      obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := exists_mem_eq_inf' hne (fun v₀ => Φ (fun _ => v₀))
      refine ⟨fun _ => v₀, ?_, le_of_eq hv₀_eq.symm⟩
      refine ⟨?_, ?_, ?_⟩
      · intro x
        have hx : x = (fun i => i.elim0) := Subsingleton.elim _ _
        rw [hx]
        exact hv₀_mem
      · intro u v _ _
        exact Subsingleton.elim u v
      · intro u v hadj _
        exfalso
        exact (hypercube 0).ne_of_adj hadj (Subsingleton.elim u v)
    · linarith
  | succ k ih =>
    intro p F Φ hlt
    dsimp [gameVal] at hlt ⊢
    obtain ⟨f₀, hf₀_emb, hf₀_le⟩ := ih p (fun w => F (Fin.cons false w)) _ hlt
    have hlt₁ : gameVal R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ => Φ (glueFun f₀ f₁)) < 1 :=
      lt_of_le_of_lt hf₀_le hlt
    obtain ⟨f₁, hf₁_emb, hf₁_le⟩ := ih (p + 1) (nextCandidates1 R p F f₀) _ hlt₁
    exact ⟨glueFun f₀ f₁, step_bipartite_embedding R p F _ (fun _ => Subset.rfl) f₀ hf₀_emb f₁ hf₁_emb,
      le_trans hf₁_le hf₀_le⟩

/-- Monotonicity of `gameVal` in the potential `Φ`. -/
lemma gameVal_mono {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F : (Fin k → Bool) → Finset (Fin M)) (Φ Ψ : ((Fin k → Bool) → Fin M) → ℝ),
      (∀ f, Φ f ≤ Ψ f) → gameVal R p F Φ ≤ gameVal R p F Ψ := by
  induction k with
  | zero =>
    intro p F Φ Ψ hle
    dsimp [gameVal]
    split_ifs with hne
    · exact le_inf' hne _ (fun v₀ hv₀ => le_trans (inf'_le _ hv₀) (hle (fun _ => v₀)))
    · exact le_rfl
  | succ k ih =>
    intro p F Φ Ψ hle
    dsimp [gameVal]
    apply ih
    intro f₀
    apply ih
    intro f₁
    exact hle (glueFun f₀ f₁)

/-- At `k = 0`, for any nonempty subset `L ⊆ F pt`, `gameVal` is bounded by the average over `L`. -/
lemma gameVal_zero_le_avg {M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F : (Fin 0 → Bool) → Finset (Fin M)) (Φ : ((Fin 0 → Bool) → Fin M) → ℝ)
    (L : Finset (Fin M)) (hL_sub : L ⊆ F (fun i => i.elim0)) (hL_ne : L.Nonempty) :
    gameVal R p F Φ ≤ (∑ v₀ ∈ L, Φ (fun _ => v₀)) / (L.card : ℝ) := by
  have hF_ne : (F (fun i => i.elim0)).Nonempty := hL_ne.mono hL_sub
  dsimp [gameVal]
  rw [dif_pos hF_ne]
  have hL_pos : (0 : ℝ) < L.card := Nat.cast_pos.mpr (card_pos.mpr hL_ne)
  rw [le_div_iff₀ hL_pos]
  calc (F (fun i => i.elim0)).inf' hF_ne (fun v₀ => Φ (fun _ => v₀)) * (L.card : ℝ)
      = ∑ _v₀ ∈ L, (F (fun i => i.elim0)).inf' hF_ne (fun v₀ => Φ (fun _ => v₀)) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v₀ ∈ L, Φ (fun _ => v₀) := by
        apply sum_le_sum
        intro v₀ hv₀
        exact inf'_le _ (hL_sub hv₀)

/-- Pulling a non-negative constant `C ≥ 0` out of `gameVal`. -/
lemma gameVal_add_const_le {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F : (Fin k → Bool) → Finset (Fin M)) (C : ℝ) (_hC : 0 ≤ C)
      (Φ : ((Fin k → Bool) → Fin M) → ℝ),
      gameVal R p F (fun f => C + Φ f) ≤ C + gameVal R p F Φ := by
  induction k with
  | zero =>
    intro p F C hC Φ
    dsimp [gameVal]
    split_ifs with hne
    · obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := exists_mem_eq_inf' hne (fun v₀ => Φ (fun _ => v₀))
      rw [hv₀_eq]
      exact inf'_le _ hv₀_mem
    · linarith
  | succ k ih =>
    intro p F C hC Φ
    dsimp [gameVal]
    refine le_trans (gameVal_mono R p _ _ _ (fun f₀ => ih (p + 1) _ C hC _)) ?_
    exact ih p _ C hC _

/-- If `Φ f ≤ 1` for all `f`, then `gameVal R p F Φ ≤ 1`. -/
lemma gameVal_le_one {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F : (Fin k → Bool) → Finset (Fin M)) (Φ : ((Fin k → Bool) → Fin M) → ℝ),
      (∀ f, Φ f ≤ 1) → gameVal R p F Φ ≤ 1 := by
  induction k with
  | zero =>
    intro p F Φ hle
    dsimp [gameVal]
    split_ifs with hne
    · obtain ⟨v₀, hv₀_mem⟩ := hne
      exact le_trans (inf'_le _ hv₀_mem) (hle (fun _ => v₀))
    · exact le_rfl
  | succ k ih =>
    intro p F Φ hle
    dsimp [gameVal]
    exact ih p _ _ (fun f₀ => ih (p + 1) _ _ (fun f₁ => hle (glueFun f₀ f₁)))

/-- Pure neighborhood candidate set `A₁` for the `1`-subcube (without collision removal). -/
noncomputable def pureCandidates1 {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (A : (Fin (k + 1) → Bool) → Finset (Fin M))
    (f₀ : (Fin k → Bool) → Fin M) (w : Fin k → Bool) : Finset (Fin M) :=
  (A (Fin.cons true w)).filter (fun y =>
    if (weight w + p) % 2 = 0 then R (f₀ w) y else R y (f₀ w))

/-- Separating pure neighborhood intersection from collision removal at step `k + 1 → k`. -/
lemma pureCandidates1_sdiff_subset {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F A U : (Fin (k + 1) → Bool) → Finset (Fin M))
    (hAU : ∀ x, A x \ U x ⊆ F x)
    (f₀ : (Fin k → Bool) → Fin M) (w : Fin k → Bool) :
    pureCandidates1 R p A f₀ w \ (U (Fin.cons true w) ∪ univ.image f₀) ⊆
      nextCandidates1 R p F f₀ w := by
  intro y hy
  simp only [pureCandidates1, nextCandidates1, mem_sdiff, mem_union, mem_filter,
    mem_image, mem_univ, true_and] at hy ⊢
  refine ⟨⟨?_, hy.1.2⟩, ?_⟩
  · apply hAU (Fin.cons true w)
    rw [mem_sdiff]
    exact ⟨hy.1.1, fun hU => hy.2 (Or.inl hU)⟩
  · rintro ⟨u, _, rfl⟩
    exact hy.2 (Or.inr ⟨u, rfl⟩)

/-- Cardinality bound for the accumulated used set `U₁` on the `1`-subcube. -/
lemma card_union_image_le {k M : ℕ} (U : Finset (Fin M)) (f₀ : (Fin k → Bool) → Fin M)
    (θ : ℕ) (hU : U.card + 2 ^ (k + 1) ≤ θ) :
    (U ∪ univ.image f₀).card + 2 ^ k ≤ θ := by
  have h1 : (U ∪ univ.image f₀).card ≤ U.card + (univ.image f₀).card := card_union_le _ _
  have h2 : (univ.image f₀).card ≤ (univ : Finset (Fin k → Bool)).card := card_image_le
  have h3 : (univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp
  have h4 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  omega

/-- At `k = 0`, separating the collision set `U` from the pure neighborhood set `A` bounds
`gameVal` purely in terms of `A (fun i => i.elim0)`, with coefficient `1` on any constant `C ≥ 0`
and factor `2` on the non-constant part `Ψ ≥ 0`. -/
lemma gameVal_zero_pure_bound {M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F A U : (Fin 0 → Bool) → Finset (Fin M)) (θ : ℕ) (hθ : 1 ≤ θ)
    (hAU : ∀ x, A x \ U x ⊆ F x)
    (hU : ∀ x, (U x).card + 1 ≤ θ)
    (C : ℝ) (hC : 0 ≤ C) (Ψ : ((Fin 0 → Bool) → Fin M) → ℝ) (hΨ : ∀ f, 0 ≤ Ψ f) :
    let pt : Fin 0 → Bool := fun i => i.elim0
    gameVal R p F (fun f => min 1 (C + Ψ f)) ≤
      C + (if (A pt).card < 2 * θ then (1 : ℝ) else 0) +
        2 * (∑ v₀ ∈ A pt, Ψ (fun _ => v₀)) / ((A pt).card : ℝ) := by
  intro pt
  have hsum_nonneg : 0 ≤ 2 * (∑ v₀ ∈ A pt, Ψ (fun _ => v₀)) / ((A pt).card : ℝ) := by
    apply div_nonneg
    · exact mul_nonneg zero_le_two (sum_nonneg (fun v₀ _ => hΨ (fun _ => v₀)))
    · positivity
  split_ifs with hlt
  · have hle1 : gameVal R p F (fun f => min 1 (C + Ψ f)) ≤ 1 :=
      gameVal_le_one R p F _ (fun _ => min_le_left 1 _)
    linarith
  · let L := A pt \ U pt
    have hL_sub : L ⊆ F pt := hAU pt
    have hU_pt : (U pt).card + 1 ≤ θ := hU pt
    have hL_card : (A pt).card ≤ 2 * L.card := by
      have hdiff : (A pt).card - (U pt).card ≤ L.card := le_card_sdiff (U pt) (A pt)
      omega
    have hL_pos_nat : 0 < L.card := by omega
    have hL_ne : L.Nonempty := card_pos.mp hL_pos_nat
    have h1 : gameVal R p F (fun f => min 1 (C + Ψ f)) ≤ gameVal R p F (fun f => C + Ψ f) :=
      gameVal_mono R p F _ _ (fun _ => min_le_right 1 _)
    have h2 : gameVal R p F (fun f => C + Ψ f) ≤ C + gameVal R p F Ψ :=
      gameVal_add_const_le R p F C hC Ψ
    have h3 : gameVal R p F Ψ ≤ (∑ v₀ ∈ L, Ψ (fun _ => v₀)) / (L.card : ℝ) :=
      gameVal_zero_le_avg R p F Ψ L hL_sub hL_ne
    have h4 : (∑ v₀ ∈ L, Ψ (fun _ => v₀)) / (L.card : ℝ) ≤
        2 * (∑ v₀ ∈ A pt, Ψ (fun _ => v₀)) / ((A pt).card : ℝ) := by
      have hL_pos : (0 : ℝ) < L.card := Nat.cast_pos.mpr hL_pos_nat
      have hA_pos : (0 : ℝ) < (A pt).card := by
        have : 0 < (A pt).card := by omega
        exact Nat.cast_pos.mpr this
      rw [div_le_div_iff₀ hL_pos hA_pos]
      have hsum_le : ∑ v₀ ∈ L, Ψ (fun _ => v₀) ≤ ∑ v₀ ∈ A pt, Ψ (fun _ => v₀) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun v₀ _ _ => hΨ (fun _ => v₀))
      have hcard_real : ((A pt).card : ℝ) ≤ 2 * (L.card : ℝ) := by exact_mod_cast hL_card
      have hsum_L_nonneg : 0 ≤ ∑ v₀ ∈ L, Ψ (fun _ => v₀) :=
        sum_nonneg (fun v₀ _ => hΨ (fun _ => v₀))
      nlinarith
    linarith

/-- Maximin over subsets `L ⊆ A` obtained by removing at most `θ` elements (`L.card + θ ≥ A.card`). -/
noncomputable def sdiffMaximin {M : ℕ} (θ : ℕ) (A : Finset (Fin M)) (Φ : Fin M → ℝ) : ℝ :=
  let S := A.powerset.filter (fun L => L.card + θ ≥ A.card ∧ L.Nonempty)
  if hS : S.Nonempty then
    S.sup' hS (fun L => if hL : L.Nonempty then L.inf' hL Φ else 0)
  else 1

lemma le_sdiffMaximin_of_subset {M : ℕ} (θ : ℕ) {A L : Finset (Fin M)} (Φ : Fin M → ℝ)
    (hLA : L ⊆ A) (hcard : L.card + θ ≥ A.card) (hL : L.Nonempty) :
    L.inf' hL Φ ≤ sdiffMaximin θ A Φ := by
  dsimp [sdiffMaximin]
  have hmem : L ∈ A.powerset.filter (fun L => L.card + θ ≥ A.card ∧ L.Nonempty) := by
    simp only [mem_filter, mem_powerset]
    exact ⟨hLA, hcard, hL⟩
  have hS : (A.powerset.filter (fun L => L.card + θ ≥ A.card ∧ L.Nonempty)).Nonempty := ⟨L, hmem⟩
  rw [dif_pos hS]
  have hsup := le_sup' (fun L : Finset (Fin M) => if hL : L.Nonempty then L.inf' hL Φ else 0) hmem
  simpa [dif_pos hL] using hsup

lemma sdiffMaximin_mono {M : ℕ} (θ : ℕ) (A : Finset (Fin M)) (Φ Ψ : Fin M → ℝ) (hle : ∀ v, Φ v ≤ Ψ v) :
    sdiffMaximin θ A Φ ≤ sdiffMaximin θ A Ψ := by
  dsimp [sdiffMaximin]
  split_ifs with hS
  · apply sup'_le hS
    intro L hL_mem
    have hL : L.Nonempty := (mem_filter.mp hL_mem).2.2
    have h1 : (if h : L.Nonempty then L.inf' h Φ else 0) ≤ (if h : L.Nonempty then L.inf' h Ψ else 0) := by
      simp only [dif_pos hL]
      exact le_inf' hL _ (fun v hv => le_trans (inf'_le _ hv) (hle v))
    exact le_trans h1 (le_sup' (fun L : Finset (Fin M) => if h : L.Nonempty then L.inf' h Ψ else 0) hL_mem)
  · exact le_rfl

lemma sdiffMaximin_add_const_le {M : ℕ} (θ : ℕ) (A : Finset (Fin M)) (C : ℝ) (hC : 0 ≤ C) (Φ : Fin M → ℝ) :
    sdiffMaximin θ A (fun v => C + Φ v) ≤ C + sdiffMaximin θ A Φ := by
  dsimp [sdiffMaximin]
  split_ifs with hS
  · apply sup'_le hS
    intro L hL_mem
    have hL : L.Nonempty := (mem_filter.mp hL_mem).2.2
    rw [dif_pos hL]
    obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := exists_mem_eq_inf' hL Φ
    have hinf : L.inf' hL (fun v => C + Φ v) ≤ C + L.inf' hL Φ := by
      rw [hv₀_eq]
      exact inf'_le _ hv₀_mem
    have hsup := le_sup' (fun L : Finset (Fin M) => if h : L.Nonempty then L.inf' h Φ else 0) hL_mem
    rw [dif_pos hL] at hsup
    linarith
  · linarith

lemma sdiffMaximin_le_one {M : ℕ} (θ : ℕ) (A : Finset (Fin M)) (Φ : Fin M → ℝ) (hle : ∀ v, Φ v ≤ 1) :
    sdiffMaximin θ A Φ ≤ 1 := by
  dsimp [sdiffMaximin]
  split_ifs with hS
  · apply sup'_le hS
    intro L hL_mem
    have hL : L.Nonempty := (mem_filter.mp hL_mem).2.2
    rw [dif_pos hL]
    obtain ⟨v₀, hv₀_mem⟩ := hL
    exact le_trans (inf'_le _ hv₀_mem) (hle v₀)
  · exact le_rfl

/-- Antitonicity of `sdiffMaximin` in the candidate set `A`: restricting `A` to any subset `A' ⊆ A`
of size `A'.card ≥ 2 * θ` (`θ ≥ 1`) can only increase `sdiffMaximin`. -/
lemma sdiffMaximin_anti {M : ℕ} (θ : ℕ) (hθ : 1 ≤ θ) {A A' : Finset (Fin M)}
    (hsub : A' ⊆ A) (hcard' : 2 * θ ≤ A'.card) (Φ : Fin M → ℝ) :
    sdiffMaximin θ A Φ ≤ sdiffMaximin θ A' Φ := by
  dsimp [sdiffMaximin]
  have hA_ne : A.Nonempty := card_pos.mp (by have := card_le_card hsub; omega)
  have hA_mem : A ∈ A.powerset.filter (fun L => L.card + θ ≥ A.card ∧ L.Nonempty) := by
    simp only [mem_filter, mem_powerset, Subset.rfl, true_and]
    exact ⟨by omega, hA_ne⟩
  have hS : (A.powerset.filter (fun L => L.card + θ ≥ A.card ∧ L.Nonempty)).Nonempty := ⟨A, hA_mem⟩
  rw [dif_pos hS]
  apply sup'_le hS
  intro L hL_mem
  rcases (mem_filter.mp hL_mem) with ⟨hLA_pow, hL_card, hL_ne⟩
  have hLA : L ⊆ A := mem_powerset.mp hLA_pow
  rw [dif_pos hL_ne]
  let L' := L ∩ A'
  have hsub_union : A' ⊆ L' ∪ (A \ L) := by
    intro x hx
    rw [mem_union, mem_inter, mem_sdiff]
    by_cases hxL : x ∈ L
    · exact Or.inl ⟨hxL, hx⟩
    · exact Or.inr ⟨hsub hx, hxL⟩
  have hcard_L' : L'.card + θ ≥ A'.card := by
    have h1 : A'.card ≤ (L' ∪ (A \ L)).card := card_le_card hsub_union
    have h2 : (L' ∪ (A \ L)).card ≤ L'.card + (A \ L).card := card_union_le _ _
    have h3 : (A \ L).card = A.card - L.card := card_sdiff_of_subset hLA
    omega
  have hL'_ne : L'.Nonempty := card_pos.mp (by omega)
  have hinf : L.inf' hL_ne Φ ≤ L'.inf' hL'_ne Φ :=
    le_inf' hL'_ne _ (fun v hv => inf'_le _ (mem_of_mem_inter_left hv))
  exact le_trans hinf (le_sdiffMaximin_of_subset θ Φ inter_subset_right hcard_L' hL'_ne)

lemma sdiffMaximin_le_two_avg {M : ℕ} (θ : ℕ) (A : Finset (Fin M)) (hA_card : 2 * θ ≤ A.card)
    (hA : A.Nonempty) (Ψ : Fin M → ℝ) (hΨ : ∀ v, 0 ≤ Ψ v) :
    sdiffMaximin θ A Ψ ≤ 2 * (∑ v ∈ A, Ψ v) / (A.card : ℝ) := by
  dsimp [sdiffMaximin]
  have hA_mem : A ∈ A.powerset.filter (fun L => L.card + θ ≥ A.card ∧ L.Nonempty) := by
    simp only [mem_filter, mem_powerset, Subset.rfl, true_and]
    exact ⟨by omega, hA⟩
  have hS : (A.powerset.filter (fun L => L.card + θ ≥ A.card ∧ L.Nonempty)).Nonempty := ⟨A, hA_mem⟩
  rw [dif_pos hS]
  apply sup'_le hS
  intro L hL_mem
  rcases (mem_filter.mp hL_mem) with ⟨hLA_pow, hL_card, hL_ne⟩
  have hLA : L ⊆ A := mem_powerset.mp hLA_pow
  rw [dif_pos hL_ne]
  have hL_pos : (0 : ℝ) < L.card := Nat.cast_pos.mpr (card_pos.mpr hL_ne)
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr hA)
  have havg : L.inf' hL_ne Ψ ≤ (∑ v ∈ L, Ψ v) / (L.card : ℝ) := by
    rw [le_div_iff₀ hL_pos]
    calc L.inf' hL_ne Ψ * (L.card : ℝ) = ∑ _v ∈ L, L.inf' hL_ne Ψ := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ L, Ψ v := sum_le_sum (fun v hv => inf'_le _ hv)
  refine le_trans havg ?_
  rw [div_le_div_iff₀ hL_pos hA_pos]
  have hsum_le : ∑ v ∈ L, Ψ v ≤ ∑ v ∈ A, Ψ v :=
    sum_le_sum_of_subset_of_nonneg hLA (fun v _ _ => hΨ v)
  have hcard_real : (A.card : ℝ) ≤ 2 * (L.card : ℝ) := by
    have : A.card ≤ 2 * L.card := by omega
    exact_mod_cast this
  have hsum_L_nonneg : 0 ≤ ∑ v ∈ L, Ψ v := sum_nonneg (fun v _ => hΨ v)
  nlinarith

/-- Pure-neighborhood recursive value `pureVal θ R p A Φ`, depending only on pure neighborhood
intersections `pureCandidates1` without any collision sets `U`. -/
noncomputable def pureVal {k M : ℕ} (θ : ℕ) (R : Fin M → Fin M → Prop) :
    (p : ℕ) → (A : (Fin k → Bool) → Finset (Fin M)) →
    (((Fin k → Bool) → Fin M) → ℝ) → ℝ :=
  match k with
  | 0 => fun _ A Φ =>
      let pt : Fin 0 → Bool := fun i => i.elim0
      if (A pt).card < 2 * θ then 1
      else sdiffMaximin θ (A pt) (fun v₀ => Φ (fun _ => v₀))
  | _ + 1 => fun p A Φ =>
      pureVal θ R p (fun w => A (Fin.cons false w)) (fun f₀ =>
        pureVal θ R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ =>
          Φ (glueFun f₀ f₁)))

/-- Global De-Collision Theorem: for all `k`, `gameVal` (with collision removal `nextCandidates1`)
is bounded above by `pureVal` (which uses only pure neighborhood intersections `pureCandidates1`). -/
lemma gameVal_le_pureVal {k M : ℕ} (θ : ℕ) (hθ : 1 ≤ θ) (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F A U : (Fin k → Bool) → Finset (Fin M))
      (_hAU : ∀ x, A x \ U x ⊆ F x)
      (_hU : ∀ x, (U x).card + 2 ^ k ≤ θ)
      (Φ : ((Fin k → Bool) → Fin M) → ℝ),
      gameVal R p F (fun f => min 1 (Φ f)) ≤ pureVal θ R p A Φ := by
  induction k with
  | zero =>
    intro p F A U hAU hU Φ
    let pt : Fin 0 → Bool := fun i => i.elim0
    dsimp [pureVal]
    split_ifs with hlt
    · exact gameVal_le_one R p F _ (fun _ => min_le_left 1 _)
    · change ¬ (A pt).card < 2 * θ at hlt
      let L := A pt \ U pt
      have hU_pt : (U pt).card + 1 ≤ θ := by simpa using hU pt
      have hL_card : L.card + θ ≥ (A pt).card := by
        have hdiff : (A pt).card - (U pt).card ≤ L.card := le_card_sdiff (U pt) (A pt)
        omega
      have hL_ne : L.Nonempty := card_pos.mp (by omega)
      have hF_ne : (F pt).Nonempty := hL_ne.mono (hAU pt)
      have h1 : gameVal R p F (fun f => min 1 (Φ f)) ≤ gameVal R p F Φ :=
        gameVal_mono R p F _ _ (fun _ => min_le_right 1 _)
      refine le_trans h1 ?_
      dsimp [gameVal]
      rw [dif_pos hF_ne]
      have hinf_le : (F pt).inf' hF_ne (fun v₀ => Φ (fun _ => v₀)) ≤
          L.inf' hL_ne (fun v₀ => Φ (fun _ => v₀)) :=
        le_inf' hL_ne _ (fun v₀ hv₀ => inf'_le _ (hAU pt hv₀))
      exact le_trans hinf_le (le_sdiffMaximin_of_subset θ _ sdiff_subset hL_card hL_ne)
  | succ k ih =>
    intro p F A U hAU hU Φ
    dsimp [gameVal, pureVal]
    have hstep1 : ∀ f₀ : (Fin k → Bool) → Fin M,
        gameVal R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ => min 1 (Φ (glueFun f₀ f₁))) ≤
          min 1 (pureVal θ R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ => Φ (glueFun f₀ f₁))) := by
      intro f₀
      apply le_min
      · exact gameVal_le_one R (p + 1) _ _ (fun _ => min_le_left 1 _)
      · exact ih (p + 1) (nextCandidates1 R p F f₀) (pureCandidates1 R p A f₀)
          (fun w => U (Fin.cons true w) ∪ univ.image f₀)
          (pureCandidates1_sdiff_subset R p F A U hAU f₀)
          (fun w => card_union_image_le (U (Fin.cons true w)) f₀ θ (hU (Fin.cons true w)))
          (fun f₁ => Φ (glueFun f₀ f₁))
    refine le_trans (gameVal_mono R p _ _ _ hstep1) ?_
    have hU0 : ∀ w : Fin k → Bool, (U (Fin.cons false w)).card + 2 ^ k ≤ θ := by
      intro w
      have hw := hU (Fin.cons false w)
      have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact ih p (fun w => F (Fin.cons false w)) (fun w => A (Fin.cons false w))
      (fun w => U (Fin.cons false w)) (fun w => hAU (Fin.cons false w)) hU0 _

/-- Monotonicity of `pureVal` in the potential `Φ`. -/
lemma pureVal_mono {k M : ℕ} (θ : ℕ) (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M)) (Φ Ψ : ((Fin k → Bool) → Fin M) → ℝ),
      (∀ f, Φ f ≤ Ψ f) → pureVal θ R p A Φ ≤ pureVal θ R p A Ψ := by
  induction k with
  | zero =>
    intro p A Φ Ψ hle
    dsimp [pureVal]
    split_ifs with hlt
    · exact le_rfl
    · exact sdiffMaximin_mono θ _ _ _ (fun v₀ => hle (fun _ => v₀))
  | succ k ih =>
    intro p A Φ Ψ hle
    dsimp [pureVal]
    apply ih
    intro f₀
    apply ih
    intro f₁
    exact hle (glueFun f₀ f₁)

/-- If `Φ f ≤ 1` for all `f`, then `pureVal θ R p A Φ ≤ 1`. -/
lemma pureVal_le_one {k M : ℕ} (θ : ℕ) (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M)) (Φ : ((Fin k → Bool) → Fin M) → ℝ),
      (∀ f, Φ f ≤ 1) → pureVal θ R p A Φ ≤ 1 := by
  induction k with
  | zero =>
    intro p A Φ hle
    dsimp [pureVal]
    split_ifs with hlt
    · exact le_rfl
    · exact sdiffMaximin_le_one θ _ _ (fun v₀ => hle (fun _ => v₀))
  | succ k ih =>
    intro p A Φ hle
    dsimp [pureVal]
    exact ih p _ _ (fun f₀ => ih (p + 1) _ _ (fun f₁ => hle (glueFun f₀ f₁)))

/-- Antitonicity of `pureVal` in the candidate family `A`: shrinking `A` to any subset family
`A' ⊆ A` (for `Φ ≤ 1`) can only increase `pureVal`. -/
lemma pureVal_anti {k M : ℕ} (θ : ℕ) (hθ : 1 ≤ θ) (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A A' : (Fin k → Bool) → Finset (Fin M))
      (_hsub : ∀ x, A' x ⊆ A x)
      (Φ : ((Fin k → Bool) → Fin M) → ℝ) (_hle1 : ∀ f, Φ f ≤ 1),
      pureVal θ R p A Φ ≤ pureVal θ R p A' Φ := by
  induction k with
  | zero =>
    intro p A A' hsub Φ hle1
    let pt : Fin 0 → Bool := fun i => i.elim0
    dsimp [pureVal]
    split_ifs with hlt hlt1 hlt2
    · exact le_rfl
    · exfalso
      change (A pt).card < 2 * θ at hlt
      change ¬ (A' pt).card < 2 * θ at hlt1
      have := card_le_card (hsub pt)
      omega
    · exact sdiffMaximin_le_one θ _ _ (fun v₀ => hle1 (fun _ => v₀))
    · change ¬ (A' pt).card < 2 * θ at hlt2
      exact sdiffMaximin_anti θ hθ (hsub pt) (by omega) _
  | succ k ih =>
    intro p A A' hsub Φ hle1
    dsimp [pureVal]
    have hstep1 : ∀ f₀ : (Fin k → Bool) → Fin M,
        pureVal θ R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ => Φ (glueFun f₀ f₁)) ≤
          pureVal θ R (p + 1) (pureCandidates1 R p A' f₀) (fun f₁ => Φ (glueFun f₀ f₁)) := by
      intro f₀
      apply ih (p + 1)
      · intro w
        exact filter_subset_filter _ (hsub (Fin.cons true w))
      · exact fun f₁ => hle1 (glueFun f₀ f₁)
    refine le_trans (pureVal_mono θ R p _ _ _ hstep1) ?_
    apply ih p (fun w => A (Fin.cons false w)) (fun w => A' (Fin.cons false w))
    · exact fun w => hsub (Fin.cons false w)
    · exact fun f₀ => pureVal_le_one θ R (p + 1) _ _ (fun f₁ => hle1 (glueFun f₀ f₁))

/-- Pulling a non-negative constant `C ≥ 0` out of `pureVal`. -/
lemma pureVal_add_const_le {k M : ℕ} (θ : ℕ) (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M)) (C : ℝ) (_hC : 0 ≤ C)
      (Φ : ((Fin k → Bool) → Fin M) → ℝ),
      pureVal θ R p A (fun f => C + Φ f) ≤ C + pureVal θ R p A Φ := by
  induction k with
  | zero =>
    intro p A C hC Φ
    dsimp [pureVal]
    split_ifs with hlt
    · linarith
    · exact sdiffMaximin_add_const_le θ _ C hC _
  | succ k ih =>
    intro p A C hC Φ
    dsimp [pureVal]
    refine le_trans (pureVal_mono θ R p _ _ _ (fun f₀ => ih (p + 1) _ C hC _)) ?_
    exact ih p _ C hC _

/-- At `k = 0`, `pureVal` with `C + Ψ` (`C, Ψ ≥ 0`) is bounded by `C`, the threshold indicator,
and `2` times the average of `Ψ` over `A pt`. -/
lemma pureVal_zero_le_avg {M : ℕ} (θ : ℕ) (hθ : 1 ≤ θ) (R : Fin M → Fin M → Prop) (p : ℕ)
    (A : (Fin 0 → Bool) → Finset (Fin M))
    (C : ℝ) (hC : 0 ≤ C) (Ψ : ((Fin 0 → Bool) → Fin M) → ℝ) (hΨ : ∀ f, 0 ≤ Ψ f) :
    let pt : Fin 0 → Bool := fun i => i.elim0
    pureVal θ R p A (fun f => C + Ψ f) ≤
      C + (if (A pt).card < 2 * θ then (1 : ℝ) else 0) +
        2 * (∑ v₀ ∈ A pt, Ψ (fun _ => v₀)) / ((A pt).card : ℝ) := by
  intro pt
  have hsum_nonneg : 0 ≤ 2 * (∑ v₀ ∈ A pt, Ψ (fun _ => v₀)) / ((A pt).card : ℝ) := by
    apply div_nonneg
    · exact mul_nonneg zero_le_two (sum_nonneg (fun v₀ _ => hΨ (fun _ => v₀)))
    · positivity
  have h1 : pureVal θ R p A (fun f => C + Ψ f) ≤ C + pureVal θ R p A Ψ :=
    pureVal_add_const_le θ R p A C hC Ψ
  dsimp [pureVal] at h1 ⊢
  split_ifs at h1 ⊢ with hlt
  · linarith
  · change ¬ (A pt).card < 2 * θ at hlt
    have hA_ne : (A pt).Nonempty := card_pos.mp (by omega)
    have h2 := sdiffMaximin_le_two_avg θ (A pt) (by omega) hA_ne
      (fun v₀ => Ψ (fun _ => v₀)) (fun v₀ => hΨ (fun _ => v₀))
    linarith

/-- Corollary of the Global De-Collision Theorem: if `pureVal (2 ^ n) R 0 (fun _ => univ) (fun _ => 0) < 1`,
then `hypercube n` has a valid bipartite embedding into `R`. -/
lemma exists_bipartite_embedding_of_pureVal_lt_one {n M : ℕ} (R : Fin M → Fin M → Prop)
    (hlt : pureVal (2 ^ n) R 0 (fun _ : Fin n → Bool => univ) (fun _ => 0) < 1) :
    ∃ f : (Fin n → Bool) → Fin M, IsBipartiteEmbedding R 0 (fun _ => univ) f := by
  have hθ : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hle := gameVal_le_pureVal (2 ^ n) hθ R 0
    (fun _ : Fin n → Bool => univ) (fun _ => univ) (fun _ => ∅)
    (fun _ => sdiff_subset) (fun _ => by simp) (fun _ => 0)
  have hmin : (fun _ : (Fin n → Bool) → Fin M => min (1 : ℝ) 0) = (fun _ => 0) := by
    funext _; exact min_eq_right zero_le_one
  rw [hmin] at hle
  obtain ⟨f, hf, _⟩ := exists_bipartite_embedding_of_gameVal_lt_one R 0 (fun _ => univ) (fun _ => 0)
    (lt_of_le_of_lt hle hlt)
  exact ⟨f, hf⟩

/-- Predicate stating that `f : (Fin k → Bool) → Fin M` is a bipartite graph homomorphism of
`hypercube k` into candidate sets `A` at parity offset `p` (without injectivity). -/
def IsBipartiteHom {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (A : (Fin k → Bool) → Finset (Fin M)) (f : (Fin k → Bool) → Fin M) : Prop :=
  (∀ x, f x ∈ A x) ∧
  (∀ u v, (hypercube k).Adj u v → (weight u + p) % 2 = 0 → R (f u) (f v))

/-- Gluing two bipartite homomorphisms `f₀` (into `A (0, ·)`) and `f₁` (into `pureCandidates1 R p A f₀`)
yields a bipartite homomorphism of `hypercube (k + 1)` into `A`. -/
lemma glue_isBipartiteHom {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (A : (Fin (k + 1) → Bool) → Finset (Fin M))
    (f₀ f₁ : (Fin k → Bool) → Fin M)
    (hf₀ : IsBipartiteHom R p (fun w => A (Fin.cons false w)) f₀)
    (hf₁ : IsBipartiteHom R (p + 1) (pureCandidates1 R p A f₀) f₁) :
    IsBipartiteHom R p A (glueFun f₀ f₁) := by
  rcases hf₀ with ⟨hf₀_mem, hf₀_adj⟩
  rcases hf₁ with ⟨hf₁_mem, hf₁_adj⟩
  refine ⟨?_, ?_⟩
  · intro x
    dsimp [glueFun]
    have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hcons, hx0]
      exact hf₀_mem (Fin.tail x)
    · simp only [↓reduceIte]
      rw [← hcons, hx0]
      exact (mem_filter.mp (hf₁_mem (Fin.tail x))).1
  · intro u v hadj hpar
    dsimp [glueFun]
    rw [hypercube_succ_adj] at hadj
    have hwu := weight_succ u
    have hwv := weight_succ v
    rcases hadj with ⟨h0, htail_adj⟩ | ⟨h0, htail_eq⟩
    · cases hu0 : u 0
      · have hv0 : v 0 = false := by rw [← h0, hu0]
        simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte] at hwu hwv ⊢
        exact hf₀_adj (Fin.tail u) (Fin.tail v) htail_adj (by omega)
      · have hv0 : v 0 = true := by rw [← h0, hu0]
        simp only [hu0, hv0, ↓reduceIte] at hwu hwv ⊢
        exact hf₁_adj (Fin.tail u) (Fin.tail v) htail_adj (by omega)
    · cases hu0 : u 0
      · have hv0 : v 0 = true := by
          cases hv : v 0
          · exfalso; apply h0; rw [hu0, hv]
          · rfl
        simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte] at hwu hwv ⊢
        rw [← htail_eq]
        have hcross := (mem_filter.mp (hf₁_mem (Fin.tail u))).2
        have hpar' : (weight (Fin.tail u) + p) % 2 = 0 := by omega
        simpa [hpar'] using hcross
      · have hv0 : v 0 = false := by
          cases hv : v 0
          · rfl
          · exfalso; apply h0; rw [hu0, hv]
        simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte] at hwu hwv ⊢
        rw [← htail_eq]
        have hcross := (mem_filter.mp (hf₁_mem (Fin.tail u))).2
        have hpar' : (weight (Fin.tail u) + p) % 2 ≠ 0 := by omega
        simpa [hpar'] using hcross

/-- `pureVal θ R p A Φ` only depends on the values of `Φ f` for valid bipartite homomorphisms
`IsBipartiteHom R p A f`. -/
lemma pureVal_mono_on_hom {k M : ℕ} (θ : ℕ) (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M)) (Φ Ψ : ((Fin k → Bool) → Fin M) → ℝ),
      (∀ f, IsBipartiteHom R p A f → Φ f ≤ Ψ f) →
      pureVal θ R p A Φ ≤ pureVal θ R p A Ψ := by
  induction k with
  | zero =>
    intro p A Φ Ψ hle
    let pt : Fin 0 → Bool := fun i => i.elim0
    dsimp [pureVal]
    split_ifs with hlt
    · exact le_rfl
    · dsimp [sdiffMaximin]
      split_ifs with hS
      · apply sup'_le hS
        intro L hL_mem
        rcases (mem_filter.mp hL_mem) with ⟨hLA_pow, _, hL_ne⟩
        have hLA : L ⊆ A pt := mem_powerset.mp hLA_pow
        have h1 : (if h : L.Nonempty then L.inf' h (fun v₀ => Φ (fun _ => v₀)) else 0) ≤
            (if h : L.Nonempty then L.inf' h (fun v₀ => Ψ (fun _ => v₀)) else 0) := by
          simp only [dif_pos hL_ne]
          apply le_inf' hL_ne
          intro v₀ hv₀
          refine le_trans (inf'_le _ hv₀) (hle (fun _ => v₀) ⟨?_, ?_⟩)
          · intro x
            have hx : x = pt := Subsingleton.elim _ _
            rw [hx]
            exact hLA hv₀
          · intro u v hadj _
            exfalso
            exact (hypercube 0).ne_of_adj hadj (Subsingleton.elim u v)
        exact le_trans h1 (le_sup' (fun L : Finset (Fin M) =>
          if h : L.Nonempty then L.inf' h (fun v₀ => Ψ (fun _ => v₀)) else 0) hL_mem)
      · exact le_rfl
  | succ k ih =>
    intro p A Φ Ψ hle
    dsimp [pureVal]
    apply ih p (fun w => A (Fin.cons false w))
    intro f₀ hf₀
    apply ih (p + 1) (pureCandidates1 R p A f₀)
    intro f₁ hf₁
    exact hle (glueFun f₀ f₁) (glue_isBipartiteHom R p A f₀ f₁ hf₀ hf₁)

/-- Universal Step Rule for `pureVal`: at dimension `k + 1`, we may restrict the `0`-subcube
candidate sets to any subset family `A₀' w ⊆ A (Fin.cons false w)` and assume `IsBipartiteHom R p A₀' f₀`
when bounding the `1`-subcube `pureVal`. -/
lemma pureVal_succ_le_of_subset {k M : ℕ} (θ : ℕ) (hθ : 1 ≤ θ) (R : Fin M → Fin M → Prop)
    (p : ℕ) (A : (Fin (k + 1) → Bool) → Finset (Fin M))
    (A₀' : (Fin k → Bool) → Finset (Fin M))
    (hA₀'_sub : ∀ w, A₀' w ⊆ A (Fin.cons false w))
    (Φ : ((Fin (k + 1) → Bool) → Fin M) → ℝ) (hle1 : ∀ f, Φ f ≤ 1)
    (Ψ₀ : ((Fin k → Bool) → Fin M) → ℝ)
    (hstep1 : ∀ f₀, IsBipartiteHom R p A₀' f₀ →
      pureVal θ R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ => Φ (glueFun f₀ f₁)) ≤ Ψ₀ f₀) :
    pureVal θ R p A Φ ≤ pureVal θ R p A₀' Ψ₀ := by
  dsimp [pureVal]
  have h1 : pureVal θ R p (fun w => A (Fin.cons false w))
      (fun f₀ => pureVal θ R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ => Φ (glueFun f₀ f₁))) ≤
      pureVal θ R p A₀'
      (fun f₀ => pureVal θ R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ => Φ (glueFun f₀ f₁))) := by
    apply pureVal_anti θ hθ R p (fun w => A (Fin.cons false w)) A₀' hA₀'_sub
    intro f₀
    exact pureVal_le_one θ R (p + 1) _ _ (fun f₁ => hle1 (glueFun f₀ f₁))
  exact le_trans h1 (pureVal_mono_on_hom θ R p A₀' _ _ hstep1)

/-- Pigeonhole threshold bound for `sdiffMaximin`: if more than `θ` elements of `A`
satisfy `Φ v ≤ B`, then `sdiffMaximin θ A Φ ≤ B`. -/
lemma sdiffMaximin_le_of_filter_card {M : ℕ} (θ : ℕ) (A : Finset (Fin M)) (Φ : Fin M → ℝ) (B : ℝ)
    (hgood : θ < (A.filter (fun v => Φ v ≤ B)).card) :
    sdiffMaximin θ A Φ ≤ B := by
  dsimp [sdiffMaximin]
  let G := A.filter (fun v => Φ v ≤ B)
  change θ < G.card at hgood
  have hG_sub : G ⊆ A := filter_subset _ A
  have hA_card : G.card ≤ A.card := card_le_card hG_sub
  have hA : A.Nonempty := card_pos.mp (by omega)
  have hA_mem : A ∈ A.powerset.filter (fun L => L.card + θ ≥ A.card ∧ L.Nonempty) := by
    simp only [mem_filter, mem_powerset, Subset.rfl, true_and]
    exact ⟨by omega, hA⟩
  have hS : (A.powerset.filter (fun L => L.card + θ ≥ A.card ∧ L.Nonempty)).Nonempty := ⟨A, hA_mem⟩
  rw [dif_pos hS]
  apply sup'_le hS
  intro L hL_mem
  rcases (mem_filter.mp hL_mem) with ⟨hLA_pow, hL_card, hL_ne⟩
  have hLA : L ⊆ A := mem_powerset.mp hLA_pow
  rw [dif_pos hL_ne]
  have hLG_ne : (L ∩ G).Nonempty := by
    apply card_pos.mp
    have hsub_union : G ⊆ (L ∩ G) ∪ (A \ L) := by
      intro x hx
      rw [mem_union, mem_inter, mem_sdiff]
      by_cases hxL : x ∈ L
      · exact Or.inl ⟨hxL, hx⟩
      · exact Or.inr ⟨mem_of_mem_filter x hx, hxL⟩
    have h1 : G.card ≤ ((L ∩ G) ∪ (A \ L)).card := card_le_card hsub_union
    have h2 : ((L ∩ G) ∪ (A \ L)).card ≤ (L ∩ G).card + (A \ L).card := card_union_le _ _
    have h3 : (A \ L).card = A.card - L.card := card_sdiff_of_subset hLA
    omega
  obtain ⟨v₀, hv₀⟩ := hLG_ne
  rcases mem_inter.mp hv₀ with ⟨hv₀L, hv₀G⟩
  exact le_trans (inf'_le _ hv₀L) (mem_filter.mp hv₀G).2

/-- Exact linear rollout expectation operator `linAvg R p F Φ` over `hypercube k`. -/
noncomputable def linAvg {k M : ℕ} (R : Fin M → Fin M → Prop) :
    (p : ℕ) → (F : (Fin k → Bool) → Finset (Fin M)) →
    (((Fin k → Bool) → Fin M) → ℝ) → ℝ :=
  match k with
  | 0 => fun _ F Φ =>
      (∑ v₀ ∈ F (fun i => i.elim0), Φ (fun _ => v₀)) / ((F (fun i => i.elim0)).card : ℝ)
  | _ + 1 => fun p F Φ =>
      linAvg R p (fun w => F (Fin.cons false w)) (fun f₀ =>
        linAvg R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ =>
          Φ (glueFun f₀ f₁)))

/-- Total expected empty-leaf defect `emptyDefect R p F` under `linAvg`. -/
noncomputable def emptyDefect {k M : ℕ} (R : Fin M → Fin M → Prop) :
    (p : ℕ) → (F : (Fin k → Bool) → Finset (Fin M)) → ℝ :=
  match k with
  | 0 => fun _ F =>
      if (F (fun i => i.elim0)).card = 0 then 1 else 0
  | _ + 1 => fun p F =>
      emptyDefect R p (fun w => F (Fin.cons false w)) +
      linAvg R p (fun w => F (Fin.cons false w)) (fun f₀ =>
        emptyDefect R (p + 1) (nextCandidates1 R p F f₀))

lemma linAvg_nonneg {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F : (Fin k → Bool) → Finset (Fin M)) (Φ : ((Fin k → Bool) → Fin M) → ℝ),
      (∀ f, 0 ≤ Φ f) → 0 ≤ linAvg R p F Φ := by
  induction k with
  | zero =>
    intro p F Φ hΦ
    dsimp [linAvg]
    exact div_nonneg (sum_nonneg (fun v₀ _ => hΦ (fun _ => v₀))) (Nat.cast_nonneg _)
  | succ k ih =>
    intro p F Φ hΦ
    dsimp [linAvg]
    exact ih p _ _ (fun f₀ => ih (p + 1) _ _ (fun f₁ => hΦ (glueFun f₀ f₁)))

lemma emptyDefect_nonneg {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F : (Fin k → Bool) → Finset (Fin M)), 0 ≤ emptyDefect R p F := by
  induction k with
  | zero =>
    intro p F
    dsimp [emptyDefect]
    split_ifs <;> positivity
  | succ k ih =>
    intro p F
    dsimp [emptyDefect]
    exact add_nonneg (ih p _) (linAvg_nonneg R p _ _ (fun f₀ => ih (p + 1) _))

lemma linAvg_mono {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F : (Fin k → Bool) → Finset (Fin M)) (Φ Ψ : ((Fin k → Bool) → Fin M) → ℝ),
      (∀ f, Φ f ≤ Ψ f) → linAvg R p F Φ ≤ linAvg R p F Ψ := by
  induction k with
  | zero =>
    intro p F Φ Ψ hle
    dsimp [linAvg]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun v₀ _ => hle (fun _ => v₀))) (Nat.cast_nonneg _)
  | succ k ih =>
    intro p F Φ Ψ hle
    dsimp [linAvg]
    exact ih p _ _ _ (fun f₀ => ih (p + 1) _ _ _ (fun f₁ => hle (glueFun f₀ f₁)))

lemma linAvg_add {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F : (Fin k → Bool) → Finset (Fin M)) (Φ Ψ : ((Fin k → Bool) → Fin M) → ℝ),
      linAvg R p F (fun f => Φ f + Ψ f) = linAvg R p F Φ + linAvg R p F Ψ := by
  induction k with
  | zero =>
    intro p F Φ Ψ
    dsimp [linAvg]
    rw [sum_add_distrib, add_div]
  | succ k ih =>
    intro p F Φ Ψ
    dsimp [linAvg]
    have h1 : (fun f₀ => linAvg R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ =>
        Φ (glueFun f₀ f₁) + Ψ (glueFun f₀ f₁))) =
      (fun f₀ => linAvg R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ => Φ (glueFun f₀ f₁)) +
        linAvg R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ => Ψ (glueFun f₀ f₁))) := by
      funext f₀
      exact ih (p + 1) _ _ _
    rw [h1]
    exact ih p _ _ _

lemma linAvg_zero {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F : (Fin k → Bool) → Finset (Fin M)),
      linAvg R p F (fun _ => 0) = 0 := by
  induction k with
  | zero =>
    intro p F
    dsimp [linAvg]
    simp
  | succ k ih =>
    intro p F
    dsimp [linAvg]
    have h1 : (fun f₀ => linAvg R (p + 1) (nextCandidates1 R p F f₀) (fun _ => 0)) = (fun _ => 0) := by
      funext f₀
      exact ih (p + 1) _
    rw [h1]
    exact ih p _

/-- Master Inequality connecting `gameVal` to the exact linear operator `linAvg` and `emptyDefect`
with factor `1` (no factor-of-2 blowup). -/
lemma gameVal_le_emptyDefect_add_linAvg {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F : (Fin k → Bool) → Finset (Fin M)) (Φ : ((Fin k → Bool) → Fin M) → ℝ),
      (∀ f, 0 ≤ Φ f) →
      gameVal R p F (fun f => min 1 (Φ f)) ≤ emptyDefect R p F + linAvg R p F Φ := by
  induction k with
  | zero =>
    intro p F Φ hΦ
    let pt : Fin 0 → Bool := fun i => i.elim0
    dsimp [emptyDefect, linAvg]
    split_ifs with hemp
    · have hle1 : gameVal R p F (fun f => min 1 (Φ f)) ≤ 1 :=
        gameVal_le_one R p F _ (fun _ => min_le_left 1 _)
      have hnonneg : 0 ≤ (∑ v₀ ∈ F pt, Φ (fun _ => v₀)) / ((F pt).card : ℝ) :=
        div_nonneg (sum_nonneg (fun v₀ _ => hΦ (fun _ => v₀))) (Nat.cast_nonneg _)
      linarith
    · change ¬ (F pt).card = 0 at hemp
      have hne : (F pt).Nonempty := card_pos.mp (by omega)
      have h1 : gameVal R p F (fun f => min 1 (Φ f)) ≤ gameVal R p F Φ :=
        gameVal_mono R p F _ _ (fun _ => min_le_right 1 _)
      have h2 : gameVal R p F Φ ≤ (∑ v₀ ∈ F pt, Φ (fun _ => v₀)) / ((F pt).card : ℝ) :=
        gameVal_zero_le_avg R p F Φ (F pt) Subset.rfl hne
      linarith
  | succ k ih =>
    intro p F Φ hΦ
    dsimp [gameVal, emptyDefect, linAvg]
    have hstep1 : ∀ f₀ : (Fin k → Bool) → Fin M,
        gameVal R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ => min 1 (Φ (glueFun f₀ f₁))) ≤
          min 1 (emptyDefect R (p + 1) (nextCandidates1 R p F f₀) +
            linAvg R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ => Φ (glueFun f₀ f₁))) := by
      intro f₀
      apply le_min
      · exact gameVal_le_one R (p + 1) _ _ (fun _ => min_le_left 1 _)
      · exact ih (p + 1) (nextCandidates1 R p F f₀) (fun f₁ => Φ (glueFun f₀ f₁))
          (fun f₁ => hΦ (glueFun f₀ f₁))
    refine le_trans (gameVal_mono R p _ _ _ hstep1) ?_
    have hstep0 := ih p (fun w => F (Fin.cons false w))
      (fun f₀ => emptyDefect R (p + 1) (nextCandidates1 R p F f₀) +
        linAvg R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ => Φ (glueFun f₀ f₁)))
      (fun f₀ => add_nonneg (emptyDefect_nonneg R (p + 1) _)
        (linAvg_nonneg R (p + 1) _ _ (fun f₁ => hΦ (glueFun f₀ f₁))))
    rw [linAvg_add, ← add_assoc] at hstep0
    exact hstep0

/-- Unnormalized recursive rollout sum operator `rollSum R p F Ψ` over `hypercube k`.
Unlike `linAvg`, `rollSum` does not divide by `(F pt).card` at `k = 0`, so empty leaves
automatically contribute `0` with zero `emptyDefect` term. -/
noncomputable def rollSum {k M : ℕ} (R : Fin M → Fin M → Prop) :
    (p : ℕ) → (F : (Fin k → Bool) → Finset (Fin M)) →
    (((Fin k → Bool) → Fin M) → ℝ) → ℝ :=
  match k with
  | 0 => fun _ F Ψ =>
      ∑ v₀ ∈ F (fun i => i.elim0), Ψ (fun _ => v₀)
  | _ + 1 => fun p F Ψ =>
      rollSum R p (fun w => F (Fin.cons false w)) (fun f₀ =>
        rollSum R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ =>
          Ψ (glueFun f₀ f₁)))

/-- If `0 < rollSum R p F Ψ`, then there exists a valid bipartite embedding `f` of `hypercube k`
into `F` with `0 < Ψ f`. -/
lemma exists_bipartite_embedding_of_rollSum_pos {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F : (Fin k → Bool) → Finset (Fin M)) (Ψ : ((Fin k → Bool) → Fin M) → ℝ),
      0 < rollSum R p F Ψ →
      ∃ f : (Fin k → Bool) → Fin M, IsBipartiteEmbedding R p F f ∧ 0 < Ψ f := by
  induction k with
  | zero =>
    intro p F Ψ hpos
    dsimp [rollSum] at hpos
    let pt : Fin 0 → Bool := fun i => i.elim0
    have h_ex : ∃ v₀ ∈ F pt, 0 < Ψ (fun _ => v₀) := by
      by_contra h_all
      push Not at h_all
      have h_le : ∑ v₀ ∈ F pt, Ψ (fun _ => v₀) ≤ 0 :=
        sum_nonpos (fun v₀ hv₀ => h_all v₀ hv₀)
      linarith
    obtain ⟨v₀, hv₀, hΨ⟩ := h_ex
    refine ⟨fun _ => v₀, ?_, hΨ⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have hx : x = pt := Subsingleton.elim _ _
      rw [hx]
      exact hv₀
    · intro u v _ _
      exact Subsingleton.elim u v
    · intro u v hadj _
      exfalso
      exact (hypercube 0).ne_of_adj hadj (Subsingleton.elim u v)
  | succ k ih =>
    intro p F Ψ hpos
    dsimp [rollSum] at hpos
    obtain ⟨f₀, hf₀, hpos₁⟩ := ih p (fun w => F (Fin.cons false w)) _ hpos
    obtain ⟨f₁, hf₁, hΨ⟩ := ih (p + 1) (nextCandidates1 R p F f₀) _ hpos₁
    exact ⟨glueFun f₀ f₁,
      step_bipartite_embedding R p F (fun w => F (Fin.cons false w)) (fun _ => Subset.rfl) f₀ hf₀ f₁ hf₁,
      hΨ⟩

/-- Sorting-free above-half-mean filter: keeps elements `a ∈ A` whose weight `w a` is at least
half the arithmetic mean of `w` over `A`. -/
def aboveHalfMean {α : Type*} (A : Finset α) (w : α → ℕ) : Finset α :=
  A.filter (fun a => 2 * A.card * w a ≥ ∑ x ∈ A, w x)

lemma aboveHalfMean_subset {α : Type*} (A : Finset α) (w : α → ℕ) :
    aboveHalfMean A w ⊆ A :=
  filter_subset _ A

lemma mem_aboveHalfMean_ge {α : Type*} {A : Finset α} {w : α → ℕ} {a : α}
    (ha : a ∈ aboveHalfMean A w) :
    2 * A.card * w a ≥ ∑ x ∈ A, w x :=
  (mem_filter.mp ha).2

lemma two_mul_sum_aboveHalfMean_ge {α : Type*} (A : Finset α) (w : α → ℕ) :
    2 * ∑ a ∈ aboveHalfMean A w, w a ≥ ∑ x ∈ A, w x := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [aboveHalfMean]
  · have hA_pos : 0 < A.card := card_pos.mpr hne
    let p : α → Prop := fun a => 2 * A.card * w a ≥ ∑ x ∈ A, w x
    have hsplit : ∑ a ∈ A.filter p, w a + ∑ a ∈ A.filter (fun a => ¬ p a), w a = ∑ x ∈ A, w x :=
      sum_filter_add_sum_filter_not A p w
    have hlow : ∑ a ∈ A.filter (fun a => ¬ p a), (2 * A.card * w a) ≤
        ∑ _a ∈ A.filter (fun a => ¬ p a), ∑ x ∈ A, w x := by
      apply sum_le_sum
      intro a ha
      have hnot : ¬ (2 * A.card * w a ≥ ∑ x ∈ A, w x) := (mem_filter.mp ha).2
      omega
    rw [← mul_sum, sum_const, smul_eq_mul] at hlow
    have hcard_le : (A.filter (fun a => ¬ p a)).card ≤ A.card := card_filter_le _ _
    have hlow2 : 2 * A.card * ∑ a ∈ A.filter (fun a => ¬ p a), w a ≤ A.card * ∑ x ∈ A, w x :=
      le_trans hlow (Nat.mul_le_mul_right _ hcard_le)
    change 2 * ∑ a ∈ A.filter p, w a ≥ ∑ x ∈ A, w x
    nlinarith

lemma card_mul_sum_aboveHalfMean_ge {α : Type*} (A : Finset α) (w : α → ℕ) :
    A.card * ∑ a ∈ aboveHalfMean A w, w a ≥ (aboveHalfMean A w).card * ∑ x ∈ A, w x := by
  let p : α → Prop := fun a => 2 * A.card * w a ≥ ∑ x ∈ A, w x
  have hsplit : ∑ a ∈ A.filter p, w a + ∑ a ∈ A.filter (fun a => ¬ p a), w a = ∑ x ∈ A, w x :=
    sum_filter_add_sum_filter_not A p w
  have hcard_split : (A.filter p).card + (A.filter (fun a => ¬ p a)).card = A.card := by
    simpa using sum_filter_add_sum_filter_not A p (fun _ => (1 : ℕ))
  have hlow : ∑ a ∈ A.filter (fun a => ¬ p a), (A.card * w a) ≤
      ∑ _a ∈ A.filter (fun a => ¬ p a), ∑ x ∈ A, w x := by
    apply sum_le_sum
    intro a ha
    have hnot : ¬ (2 * A.card * w a ≥ ∑ x ∈ A, w x) := (mem_filter.mp ha).2
    have h2 : A.card * w a ≤ 2 * A.card * w a := by
      rw [two_mul, add_mul]
      exact Nat.le_add_left _ _
    omega
  rw [← mul_sum, sum_const, smul_eq_mul] at hlow
  have h1 : A.card * ∑ a ∈ A.filter p, w a + A.card * ∑ a ∈ A.filter (fun a => ¬ p a), w a =
      A.card * ∑ x ∈ A, w x := by
    rw [← mul_add, hsplit]
  have h2 : (A.filter p).card * ∑ x ∈ A, w x + (A.filter (fun a => ¬ p a)).card * ∑ x ∈ A, w x =
      A.card * ∑ x ∈ A, w x := by
    rw [← add_mul, hcard_split]
  change A.card * ∑ a ∈ A.filter p, w a ≥ (A.filter p).card * ∑ x ∈ A, w x
  omega

lemma aboveHalfMean_nonempty {α : Type*} {A : Finset α} (hne : A.Nonempty) (w : α → ℕ) :
    (aboveHalfMean A w).Nonempty := by
  by_cases hzero : ∑ x ∈ A, w x = 0
  · obtain ⟨a, ha⟩ := hne
    refine ⟨a, mem_filter.mpr ⟨ha, ?_⟩⟩
    omega
  · have hpos : 0 < 2 * ∑ a ∈ aboveHalfMean A w, w a := by
      have := two_mul_sum_aboveHalfMean_ge A w
      omega
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hpos

lemma two_mul_bound_mul_card_aboveHalfMean_ge {α : Type*} (A : Finset α) (w : α → ℕ) (B : ℕ)
    (hB : ∀ a ∈ aboveHalfMean A w, w a ≤ B) :
    2 * B * (aboveHalfMean A w).card ≥ ∑ x ∈ A, w x := by
  have h1 := two_mul_sum_aboveHalfMean_ge A w
  have h2 : ∑ a ∈ aboveHalfMean A w, w a ≤ ∑ _a ∈ aboveHalfMean A w, B :=
    sum_le_sum hB
  rw [sum_const, smul_eq_mul] at h2
  nlinarith

/-- Discrete Cauchy-Schwarz inequality in `ℕ`: `(∑ b ∈ B, f b) ^ 2 ≤ B.card * ∑ b ∈ B, (f b) ^ 2`. -/
lemma sq_sum_le_card_mul_sum_sq {β : Type*} (B : Finset β) (f : β → ℕ) :
    (∑ b ∈ B, f b) ^ 2 ≤ B.card * ∑ b ∈ B, (f b) ^ 2 := by
  induction' B using Finset.induction_on with a s ha ih
  · simp
  · rw [sum_insert ha, sum_insert ha, card_insert_of_notMem ha]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hs_pos : (0 : ℤ) < (s.card : ℤ) := by
        exact_mod_cast card_pos.mpr hne
      have hih_z : ((∑ b ∈ s, f b : ℕ) : ℤ) ^ 2 ≤ (s.card : ℤ) * ((∑ b ∈ s, (f b) ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast ih
      have hsq : (0 : ℤ) ≤ (((∑ b ∈ s, f b : ℕ) : ℤ) - (s.card : ℤ) * (f a : ℤ)) ^ 2 :=
        sq_nonneg _
      have hgoal_z : ((f a : ℤ) + ((∑ b ∈ s, f b : ℕ) : ℤ)) ^ 2 ≤
          ((s.card : ℤ) + 1) * ((f a : ℤ) ^ 2 + ((∑ b ∈ s, (f b) ^ 2 : ℕ) : ℤ)) := by
        nlinarith
      exact_mod_cast hgoal_z

/-- 1-step degree of `a` into `B` under a decidable relation `R`. -/
def bipDeg {α β : Type*} (R : α → β → Prop) [DecidableRel R] (B : Finset β) (a : α) : ℕ :=
  (B.filter (fun b => R a b)).card

/-- Number of edges between `A` and `B` under `R`. -/
def bipEdges {α β : Type*} (R : α → β → Prop) [DecidableRel R] (A : Finset α) (B : Finset β) : ℕ :=
  ∑ a ∈ A, bipDeg R B a

lemma bipEdges_eq_sum_right {α β : Type*} (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (B : Finset β) :
    bipEdges R A B = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  dsimp [bipEdges, bipDeg]
  simp only [card_filter]
  exact sum_comm

/-- 2-step degree of `a ∈ A` through `B` back into `A`: `e_R(A, B ∩ N_R(a))`. -/
def bipDeg2 {α β : Type*} (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (B : Finset β) (a : α) : ℕ :=
  bipEdges R A (B.filter (fun b => R a b))

lemma bipDeg2_le_card_mul_bipDeg {α β : Type*} (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (B : Finset β) (a : α) :
    bipDeg2 R A B a ≤ A.card * bipDeg R B a := by
  dsimp [bipDeg2]
  rw [bipEdges_eq_sum_right]
  have hle : ∑ b ∈ B.filter (fun b => R a b), (A.filter (fun a' => R a' b)).card ≤
      ∑ _b ∈ B.filter (fun b => R a b), A.card := by
    apply sum_le_sum
    intro b _
    exact card_filter_le A _
  rw [sum_const, smul_eq_mul, mul_comm] at hle
  exact hle

lemma sum_bipDeg2_eq_sum_sq {α β : Type*} (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (B : Finset β) :
    ∑ a ∈ A, bipDeg2 R A B a = ∑ b ∈ B, ((A.filter (fun a => R a b)).card) ^ 2 := by
  dsimp [bipDeg2]
  simp_rw [bipEdges_eq_sum_right]
  have h1 : ∀ a ∈ A, ∑ b ∈ B.filter (fun b => R a b), (A.filter (fun a' => R a' b)).card =
      ∑ b ∈ B, if R a b then (A.filter (fun a' => R a' b)).card else 0 := by
    intro a _
    rw [sum_filter]
  rw [sum_congr rfl h1, sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_filter, sum_const, smul_eq_mul, sq]

lemma card_mul_sum_bipDeg2_ge_sq {α β : Type*} (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (B : Finset β) :
    B.card * ∑ a ∈ A, bipDeg2 R A B a ≥ (bipEdges R A B) ^ 2 := by
  rw [sum_bipDeg2_eq_sum_sq, bipEdges_eq_sum_right]
  exact sq_sum_le_card_mul_sum_sq B (fun b => (A.filter (fun a => R a b)).card)

/-- Universal Fubini Degree-Cancellation Identity: summing `g b / deg_A(b)` over all edges
`(a, b) ∈ E_R(A, B)` is at most `∑ b ∈ B, g b`. -/
lemma sum_filter_div_deg_le {α β : Type*} (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (B : Finset β) (g : β → ℝ) (hg : ∀ b ∈ B, 0 ≤ g b) :
    ∑ a ∈ A, ∑ b ∈ B.filter (fun b => R a b),
      g b / ((A.filter (fun a' => R a' b)).card : ℝ) ≤ ∑ b ∈ B, g b := by
  have h1 : ∀ a ∈ A, ∑ b ∈ B.filter (fun b => R a b),
      g b / ((A.filter (fun a' => R a' b)).card : ℝ) =
      ∑ b ∈ B, if R a b then g b / ((A.filter (fun a' => R a' b)).card : ℝ) else 0 := by
    intro a _
    rw [sum_filter]
  rw [sum_congr rfl h1, sum_comm]
  apply sum_le_sum
  intro b hb
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases hzero : (A.filter (fun a => R a b)).card = 0
  · simp [hzero, hg b hb]
  · have hpos : ((A.filter (fun a => R a b)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hzero
    rw [mul_div_cancel₀ _ hpos]

/-- Exact 1-point lower bound for the weighted sum over `nextCandidates1 R p F f₀ w`:
separates the pure neighborhood intersection at `f₀ w` from the same-parity collision sum over `u`. -/
lemma sum_nextCandidates1_ge {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F : (Fin (k + 1) → Bool) → Finset (Fin M))
    (f₀ : (Fin k → Bool) → Fin M) (w : Fin k → Bool)
    (ω : Fin M → ℝ) (hω : ∀ y, 0 ≤ ω y) :
    ∑ y ∈ nextCandidates1 R p F f₀ w, ω y ≥
      ∑ y ∈ pureCandidates1 R p F f₀ w, ω y -
      ∑ u ∈ univ.filter (fun u : Fin k → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2),
        if f₀ u ∈ F (Fin.cons true w) then ω (f₀ u) else 0 := by
  classical
  let S := pureCandidates1 R p F f₀ w
  let A := F (Fin.cons true w)
  let P := univ.filter (fun u : Fin k → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2)
  change ∑ y ∈ S \ P.image f₀, ω y ≥
    ∑ y ∈ S, ω y - ∑ u ∈ P, if f₀ u ∈ A then ω (f₀ u) else 0
  have hS_split : ∑ y ∈ S \ P.image f₀, ω y + ∑ y ∈ S ∩ P.image f₀, ω y = ∑ y ∈ S, ω y := by
    rw [← sum_union (disjoint_sdiff_inter S (P.image f₀)), sdiff_union_inter]
  have h_sub : S ∩ P.image f₀ ⊆ (P.filter (fun u => f₀ u ∈ A)).image f₀ := by
    intro y hy
    rcases mem_inter.mp hy with ⟨hyS, hyI⟩
    rcases mem_image.mp hyI with ⟨u, huP, rfl⟩
    have huA : f₀ u ∈ A := (mem_filter.mp hyS).1
    exact mem_image.mpr ⟨u, mem_filter.mpr ⟨huP, huA⟩, rfl⟩
  have h_le1 : ∑ y ∈ S ∩ P.image f₀, ω y ≤ ∑ y ∈ (P.filter (fun u => f₀ u ∈ A)).image f₀, ω y :=
    sum_le_sum_of_subset_of_nonneg h_sub (fun y _ _ => hω y)
  have h_le2 : ∑ y ∈ (P.filter (fun u => f₀ u ∈ A)).image f₀, ω y ≤
      ∑ u ∈ P.filter (fun u => f₀ u ∈ A), ω (f₀ u) :=
    sum_image_le_of_nonneg (fun y _ => hω y)
  rw [sum_filter] at h_le2
  linarith

/-- Division-free weighted averaging lemma for `gameVal` at `k = 0`: if `π ≥ 0` on `F pt` has
strictly positive sum `0 < ∑ v₀ ∈ F pt, π v₀` and `∑ v₀ ∈ F pt, π v₀ * Φ (fun _ => v₀) ≤ B * ∑ v₀ ∈ F pt, π v₀`,
then `F pt` is automatically nonempty and `gameVal R p F Φ ≤ B`. -/
lemma gameVal_zero_le_of_weighted_sum {M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F : (Fin 0 → Bool) → Finset (Fin M)) (Φ : ((Fin 0 → Bool) → Fin M) → ℝ)
    (π : Fin M → ℝ) (B : ℝ)
    (hπ_nonneg : ∀ v₀ ∈ F (fun i => i.elim0), 0 ≤ π v₀)
    (hπ_pos : 0 < ∑ v₀ ∈ F (fun i => i.elim0), π v₀)
    (h_sum : ∑ v₀ ∈ F (fun i => i.elim0), π v₀ * Φ (fun _ => v₀) ≤
      B * ∑ v₀ ∈ F (fun i => i.elim0), π v₀) :
    gameVal R p F Φ ≤ B := by
  let pt : Fin 0 → Bool := fun i => i.elim0
  have hne : (F pt).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    simp [pt, hemp] at hπ_pos
  dsimp [gameVal]
  rw [dif_pos hne]
  have h_ge : (F pt).inf' hne (fun v₀ => Φ (fun _ => v₀)) * ∑ v₀ ∈ F pt, π v₀ ≤
      ∑ v₀ ∈ F pt, π v₀ * Φ (fun _ => v₀) := by
    rw [mul_sum]
    apply sum_le_sum
    intro v₀ hv₀
    have hinf : (F pt).inf' hne (fun v₀ => Φ (fun _ => v₀)) ≤ Φ (fun _ => v₀) := inf'_le _ hv₀
    have hπ := hπ_nonneg v₀ hv₀
    nlinarith
  nlinarith

/-- Antitonicity of `gameVal` in the candidate family `F`: shrinking `F` to any subset family
`F' ⊆ F` (for `Φ ≤ 1`) can only increase `gameVal`. -/
lemma gameVal_anti {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F F' : (Fin k → Bool) → Finset (Fin M))
      (_hsub : ∀ x, F' x ⊆ F x)
      (Φ : ((Fin k → Bool) → Fin M) → ℝ) (_hle1 : ∀ f, Φ f ≤ 1),
      gameVal R p F Φ ≤ gameVal R p F' Φ := by
  induction k with
  | zero =>
    intro p F F' hsub Φ hle1
    let pt : Fin 0 → Bool := fun i => i.elim0
    dsimp [gameVal]
    split_ifs with hne hne' hne''
    · exact le_inf' hne' _ (fun v₀ hv₀ => inf'_le _ (hsub pt hv₀))
    · obtain ⟨v₀, hv₀⟩ := hne
      exact le_trans (inf'_le _ hv₀) (hle1 (fun _ => v₀))
    · exfalso
      exact hne (hne''.mono (hsub pt))
    · exact le_rfl
  | succ k ih =>
    intro p F F' hsub Φ hle1
    dsimp [gameVal]
    have hstep1 : ∀ f₀ : (Fin k → Bool) → Fin M,
        gameVal R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ => Φ (glueFun f₀ f₁)) ≤
          gameVal R (p + 1) (nextCandidates1 R p F' f₀) (fun f₁ => Φ (glueFun f₀ f₁)) := by
      intro f₀
      apply ih (p + 1)
      · intro w
        exact sdiff_subset_sdiff (filter_subset_filter _ (hsub (Fin.cons true w))) Subset.rfl
      · exact fun f₁ => hle1 (glueFun f₀ f₁)
    refine le_trans (gameVal_mono R p _ _ _ hstep1) ?_
    apply ih p (fun w => F (Fin.cons false w)) (fun w => F' (Fin.cons false w))
    · exact fun w => hsub (Fin.cons false w)
    · exact fun f₀ => gameVal_le_one R (p + 1) _ _ (fun f₁ => hle1 (glueFun f₀ f₁))

/-- `gameVal R p F Φ` only depends on the values of `Φ f` for valid bipartite embeddings
`IsBipartiteEmbedding R p F f`. -/
lemma gameVal_mono_on_emb {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F : (Fin k → Bool) → Finset (Fin M)) (Φ Ψ : ((Fin k → Bool) → Fin M) → ℝ),
      (∀ f, IsBipartiteEmbedding R p F f → Φ f ≤ Ψ f) →
      gameVal R p F Φ ≤ gameVal R p F Ψ := by
  induction k with
  | zero =>
    intro p F Φ Ψ hle
    let pt : Fin 0 → Bool := fun i => i.elim0
    dsimp [gameVal]
    split_ifs with hne
    · apply le_inf' hne
      intro v₀ hv₀
      refine le_trans (inf'_le _ hv₀) (hle (fun _ => v₀) ⟨?_, ?_, ?_⟩)
      · intro x
        have hx : x = pt := Subsingleton.elim _ _
        rw [hx]
        exact hv₀
      · intro u v _ _
        exact Subsingleton.elim u v
      · intro u v hadj _
        exfalso
        exact (hypercube 0).ne_of_adj hadj (Subsingleton.elim u v)
    · exact le_rfl
  | succ k ih =>
    intro p F Φ Ψ hle
    dsimp [gameVal]
    apply ih p (fun w => F (Fin.cons false w))
    intro f₀ hf₀
    apply ih (p + 1) (nextCandidates1 R p F f₀)
    intro f₁ hf₁
    exact hle (glueFun f₀ f₁)
      (step_bipartite_embedding R p F (fun w => F (Fin.cons false w)) (fun _ => Subset.rfl) f₀ hf₀ f₁ hf₁)

/-- Universal Step Rule for `gameVal`: at dimension `k + 1`, we may restrict the `0`-subcube
candidate sets to any subset family `F₀ w ⊆ F (Fin.cons false w)` and assume `IsBipartiteEmbedding R p F₀ f₀`
when bounding the `1`-subcube `gameVal`. -/
lemma gameVal_succ_le_of_subset {k M : ℕ} (R : Fin M → Fin M → Prop)
    (p : ℕ) (F : (Fin (k + 1) → Bool) → Finset (Fin M))
    (F₀ : (Fin k → Bool) → Finset (Fin M))
    (hF₀_sub : ∀ w, F₀ w ⊆ F (Fin.cons false w))
    (Φ : ((Fin (k + 1) → Bool) → Fin M) → ℝ) (hle1 : ∀ f, Φ f ≤ 1)
    (Ψ₀ : ((Fin k → Bool) → Fin M) → ℝ)
    (hstep1 : ∀ f₀, IsBipartiteEmbedding R p F₀ f₀ →
      gameVal R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ => Φ (glueFun f₀ f₁)) ≤ Ψ₀ f₀) :
    gameVal R p F Φ ≤ gameVal R p F₀ Ψ₀ := by
  dsimp [gameVal]
  have h1 : gameVal R p (fun w => F (Fin.cons false w))
      (fun f₀ => gameVal R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ => Φ (glueFun f₀ f₁))) ≤
      gameVal R p F₀
      (fun f₀ => gameVal R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ => Φ (glueFun f₀ f₁))) := by
    apply gameVal_anti R p (fun w => F (Fin.cons false w)) F₀ hF₀_sub
    intro f₀
    exact gameVal_le_one R (p + 1) _ _ (fun f₁ => hle1 (glueFun f₀ f₁))
  exact le_trans h1 (gameVal_mono_on_emb R p F₀ _ _ hstep1)

/-- Threshold linearization inequality: if `0 < W ≤ S_pure`, `S ≥ S_pure - C_coll`, `0 ≤ C_coll`,
and `0 ≤ N ≤ N_pure`, then `(if S < W / 2 then 1 else N / S) ≤ 2 * C_coll / W + 2 * N_pure / W`.
This replaces the random denominator `S` by the deterministic lower bound `W / 2` and separates
the collision penalty `C_coll` from the pure numerator `N_pure`. -/
lemma ite_lt_half_div_le {S S_pure C_coll W N N_pure : ℝ}
    (hW_pos : 0 < W) (hW_le : W ≤ S_pure) (hS_ge : S ≥ S_pure - C_coll)
    (hC_nonneg : 0 ≤ C_coll) (hN_nonneg : 0 ≤ N) (hN_le : N ≤ N_pure) :
    (if S < W / 2 then (1 : ℝ) else N / S) ≤ 2 * C_coll / W + 2 * N_pure / W := by
  have hN_pure_nonneg : 0 ≤ N_pure := le_trans hN_nonneg hN_le
  have h2N_nonneg : 0 ≤ 2 * N_pure / W := div_nonneg (by linarith) (le_of_lt hW_pos)
  have h2C_nonneg : 0 ≤ 2 * C_coll / W := div_nonneg (by linarith) (le_of_lt hW_pos)
  split_ifs with hlt
  · have hC_gt : W / 2 < C_coll := by linarith
    have h1 : 1 ≤ 2 * C_coll / W := by
      rw [le_div_iff₀ hW_pos]
      linarith
    linarith
  · have hS_ge_half : W / 2 ≤ S := not_lt.mp hlt
    have hS_pos : 0 < S := by linarith
    have hdiv : N / S ≤ 2 * N_pure / W := by
      rw [div_le_div_iff₀ hS_pos hW_pos]
      nlinarith
    linarith


/-- The same-parity collision filter set `P_k(w)` in `nextCandidates1` never contains `w` itself,
so its cardinality is at most `2 ^ k - 1` (and `0` when `k = 0`). -/
lemma card_collision_filter_add_one_le {k : ℕ} (p : ℕ) (w : Fin k → Bool) :
    (univ.filter (fun u : Fin k → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2)).card + 1 ≤
      2 ^ k := by
  have hsub : univ.filter (fun u : Fin k → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2) ⊆
      univ.erase w := by
    intro u hu
    rw [mem_filter] at hu
    rw [mem_erase]
    refine ⟨?_, mem_univ u⟩
    intro heq
    subst heq
    omega
  have hcard1 := card_le_card hsub
  have hcard2 : (univ.erase w).card + 1 = (univ : Finset (Fin k → Bool)).card :=
    card_erase_add_one (mem_univ w)
  have hcard3 : (univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp
  omega

/-- At `k = 0`, `nextCandidates1` has zero collisions and equals `pureCandidates1` identically. -/
lemma nextCandidates1_zero_eq_pureCandidates1 {M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F : (Fin 1 → Bool) → Finset (Fin M)) (f₀ : (Fin 0 → Bool) → Fin M) (w : Fin 0 → Bool) :
    nextCandidates1 R p F f₀ w = pureCandidates1 R p F f₀ w := by
  classical
  have hcard := card_collision_filter_add_one_le p w
  have hemp : univ.filter (fun u : Fin 0 → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2) = ∅ := by
    rw [← card_eq_zero]
    omega
  dsimp [nextCandidates1, pureCandidates1]
  rw [hemp, image_empty, sdiff_empty]

/-- Deterministic 1-point lower bound for `nextCandidates1`: for any bounded weight `0 ≤ ω y ≤ B`
on `F (Fin.cons true w)`, removing `P_k(w).image f₀` reduces the `ω`-sum by at most `(2 ^ k - 1) * B`
regardless of the values of `f₀ u` for `u ≠ w`. -/
lemma sum_nextCandidates1_ge_of_le {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F : (Fin (k + 1) → Bool) → Finset (Fin M))
    (f₀ : (Fin k → Bool) → Fin M) (w : Fin k → Bool)
    (ω : Fin M → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hω_nonneg : ∀ y, 0 ≤ ω y)
    (hω_le : ∀ y ∈ F (Fin.cons true w), ω y ≤ B) :
    ∑ y ∈ nextCandidates1 R p F f₀ w, ω y ≥
      ∑ y ∈ pureCandidates1 R p F f₀ w, ω y - ((2 ^ k - 1 : ℕ) : ℝ) * B := by
  have h1 := sum_nextCandidates1_ge R p F f₀ w ω hω_nonneg
  let P := univ.filter (fun u : Fin k → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2)
  have hcoll_le : ∑ u ∈ P, (if f₀ u ∈ F (Fin.cons true w) then ω (f₀ u) else 0) ≤
      ((2 ^ k - 1 : ℕ) : ℝ) * B := by
    have hle_sum : ∑ u ∈ P, (if f₀ u ∈ F (Fin.cons true w) then ω (f₀ u) else 0) ≤
        ∑ _u ∈ P, B := by
      apply sum_le_sum
      intro u _
      split_ifs with hmem
      · exact hω_le (f₀ u) hmem
      · exact hB
    rw [sum_const, nsmul_eq_mul] at hle_sum
    have hcard : P.card ≤ 2 ^ k - 1 := by
      have h := card_collision_filter_add_one_le p w
      change P.card + 1 ≤ 2 ^ k at h
      omega
    have hcard_r : (P.card : ℝ) ≤ ((2 ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    exact le_trans hle_sum (mul_le_mul_of_nonneg_right hcard_r hB)
  linarith

/-- Cardinality lower bound for `nextCandidates1`: at dimension `k`, `nextCandidates1` removes at most
`2 ^ k - 1` vertices from `pureCandidates1`. -/
lemma card_nextCandidates1_add_two_pow_ge {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F : (Fin (k + 1) → Bool) → Finset (Fin M))
    (f₀ : (Fin k → Bool) → Fin M) (w : Fin k → Bool) :
    (nextCandidates1 R p F f₀ w).card + 2 ^ k ≥ (pureCandidates1 R p F f₀ w).card + 1 := by
  have h := sum_nextCandidates1_ge_of_le R p F f₀ w (fun _ => (1 : ℝ)) 1 zero_le_one
    (fun _ => zero_le_one) (fun _ _ => le_rfl)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hr : ((pureCandidates1 R p F f₀ w).card : ℝ) ≤
      ((nextCandidates1 R p F f₀ w).card : ℝ) + ((2 ^ k - 1 : ℕ) : ℝ) := by linarith
  have hnat : (pureCandidates1 R p F f₀ w).card ≤ (nextCandidates1 R p F f₀ w).card + (2 ^ k - 1) := by
    exact_mod_cast hr
  omega

/-- Division-free 1-step density preservation under `aboveHalfMean`: filtering `A` to
`A⁺ = aboveHalfMean A (bipDeg R B)` ensures that the sum of `bipDeg2 R A⁺ B a = e_R(A⁺, B ∩ N_R(a))`
over `a ∈ A⁺` satisfies `|A| * |B| * ∑ a ∈ A⁺, e_R(A⁺, B_a) ≥ e_R(A, B) * (|A⁺| * e_R(A⁺, B))`,
so the `|B_a|`-weighted average density `d_R(A⁺, B_a)` is at least `d_R(A, B)` (with exponent 1). -/
lemma card_mul_sum_bipDeg2_aboveHalfMean_ge {α β : Type*} (R : α → β → Prop) [DecidableRel R]
    (A : Finset α) (B : Finset β) :
    let Aplus := aboveHalfMean A (bipDeg R B)
    A.card * B.card * ∑ a ∈ Aplus, bipDeg2 R Aplus B a ≥
      bipEdges R A B * (Aplus.card * bipEdges R Aplus B) := by
  intro Aplus
  have hcs := card_mul_sum_bipDeg2_ge_sq R Aplus B
  have hahm : A.card * bipEdges R Aplus B ≥ Aplus.card * bipEdges R A B :=
    card_mul_sum_aboveHalfMean_ge A (bipDeg R B)
  calc A.card * B.card * ∑ a ∈ Aplus, bipDeg2 R Aplus B a
      = A.card * (B.card * ∑ a ∈ Aplus, bipDeg2 R Aplus B a) := by ring
    _ ≥ A.card * (bipEdges R Aplus B) ^ 2 := Nat.mul_le_mul_left A.card hcs
    _ = (A.card * bipEdges R Aplus B) * bipEdges R Aplus B := by ring
    _ ≥ (Aplus.card * bipEdges R A B) * bipEdges R Aplus B :=
        Nat.mul_le_mul_right (bipEdges R Aplus B) hahm
    _ = bipEdges R A B * (Aplus.card * bipEdges R Aplus B) := by ring

/-- Exact density-increment inequality for `aboveHalfMean`:
`2 * A.card * ∑ a ∈ aboveHalfMean A w, w a ≥ (A.card + (aboveHalfMean A w).card) * ∑ x ∈ A, w x`.
This simultaneously strengthens both `two_mul_sum_aboveHalfMean_ge` and `card_mul_sum_aboveHalfMean_ge`. -/
lemma two_mul_card_mul_sum_aboveHalfMean_ge {α : Type*} (A : Finset α) (w : α → ℕ) :
    2 * A.card * ∑ a ∈ aboveHalfMean A w, w a ≥
      (A.card + (aboveHalfMean A w).card) * ∑ x ∈ A, w x := by
  classical
  let p : α → Prop := fun a => 2 * A.card * w a ≥ ∑ x ∈ A, w x
  have hpart : ∑ a ∈ A.filter p, w a + ∑ a ∈ A.filter (fun a => ¬ p a), w a = ∑ x ∈ A, w x :=
    sum_filter_add_sum_filter_not A p w
  have hcard : (A.filter p).card + (A.filter (fun a => ¬ p a)).card = A.card :=
    card_filter_add_card_filter_not p
  have hlow : ∀ a ∈ A.filter (fun a => ¬ p a), 2 * A.card * w a ≤ ∑ x ∈ A, w x := by
    intro a ha
    have hna : ¬ (2 * A.card * w a ≥ ∑ x ∈ A, w x) := (mem_filter.mp ha).2
    omega
  have hsum_low : ∑ a ∈ A.filter (fun a => ¬ p a), 2 * A.card * w a ≤
      ∑ _a ∈ A.filter (fun a => ¬ p a), ∑ x ∈ A, w x :=
    sum_le_sum hlow
  rw [← mul_sum, sum_const, smul_eq_mul] at hsum_low
  have hpart_mul : 2 * A.card * ∑ a ∈ A.filter p, w a + 2 * A.card * ∑ a ∈ A.filter (fun a => ¬ p a), w a =
      2 * A.card * ∑ x ∈ A, w x := by
    rw [← mul_add, hpart]
  have hcard_mul : (A.filter p).card * ∑ x ∈ A, w x + (A.filter (fun a => ¬ p a)).card * ∑ x ∈ A, w x =
      A.card * ∑ x ∈ A, w x := by
    rw [← add_mul, hcard]
  change 2 * A.card * ∑ a ∈ A.filter p, w a ≥
    (A.card + (A.filter p).card) * ∑ x ∈ A, w x
  have hadd_mul : (A.card + (A.filter p).card) * ∑ x ∈ A, w x =
      A.card * ∑ x ∈ A, w x + (A.filter p).card * ∑ x ∈ A, w x := add_mul _ _ _
  have h2mul : 2 * A.card * ∑ x ∈ A, w x = A.card * ∑ x ∈ A, w x + A.card * ∑ x ∈ A, w x := by ring
  omega

/-- Quadratic proxy-cardinality invariance under `aboveHalfMean`:
`A.card * (∑ a ∈ aboveHalfMean A w, w a) ^ 2 ≥ (aboveHalfMean A w).card * (∑ x ∈ A, w x) ^ 2`.
In particular, `|A⁺| * d_R(A⁺, B)^2 ≥ |A| * d_R(A, B)^2` never decreases (factor `1`, zero shrinkage). -/
lemma card_mul_sq_sum_aboveHalfMean_ge {α : Type*} (A : Finset α) (w : α → ℕ) :
    A.card * (∑ a ∈ aboveHalfMean A w, w a) ^ 2 ≥
      (aboveHalfMean A w).card * (∑ x ∈ A, w x) ^ 2 := by
  let Aplus := aboveHalfMean A w
  have h1 := two_mul_card_mul_sum_aboveHalfMean_ge A w
  have hsq : (2 * A.card * ∑ a ∈ Aplus, w a) ^ 2 ≥
      ((A.card + Aplus.card) * ∑ x ∈ A, w x) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have hamgm_z : (4 : ℤ) * (A.card : ℤ) * (Aplus.card : ℤ) ≤
      ((A.card : ℤ) + (Aplus.card : ℤ)) ^ 2 := by
    have : (0 : ℤ) ≤ ((A.card : ℤ) - (Aplus.card : ℤ)) ^ 2 := sq_nonneg _
    linarith
  have hamgm : 4 * A.card * Aplus.card ≤ (A.card + Aplus.card) ^ 2 := by
    exact_mod_cast hamgm_z
  have h2 : (4 * A.card * Aplus.card) * (∑ x ∈ A, w x) ^ 2 ≤
      (A.card + Aplus.card) ^ 2 * (∑ x ∈ A, w x) ^ 2 :=
    Nat.mul_le_mul_right ((∑ x ∈ A, w x) ^ 2) hamgm
  have h3 : 4 * A.card * (A.card * (∑ a ∈ Aplus, w a) ^ 2) ≥
      4 * A.card * (Aplus.card * (∑ x ∈ A, w x) ^ 2) := by
    nlinarith
  rcases Nat.eq_zero_or_pos A.card with hzero | hpos
  · have hAplus_le : (aboveHalfMean A w).card ≤ A.card := card_filter_le A _
    have hAplus_zero : (aboveHalfMean A w).card = 0 := by omega
    rw [hzero, hAplus_zero, zero_mul, zero_mul]
  · exact Nat.le_of_mul_le_mul_left h3 (by omega)

/-- Unconditional division-free leaf inequality for `gameVal` at `k = 0`:
for any candidate set `F pt`, `((F pt).card : ℝ) * gameVal R p F Φ ≤ ∑ v₀ ∈ F pt, Φ (fun _ => v₀)`
holds unconditionally (even when `F pt = ∅`, where both sides are `0`). -/
lemma card_mul_gameVal_zero_le_sum {M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F : (Fin 0 → Bool) → Finset (Fin M)) (Φ : ((Fin 0 → Bool) → Fin M) → ℝ) :
    let pt : Fin 0 → Bool := fun i => i.elim0
    ((F pt).card : ℝ) * gameVal R p F Φ ≤ ∑ v₀ ∈ F pt, Φ (fun _ => v₀) := by
  intro pt
  dsimp [gameVal]
  split_ifs with hne
  · calc ((F pt).card : ℝ) * (F pt).inf' hne (fun v₀ => Φ (fun _ => v₀))
        = ∑ _v₀ ∈ F pt, (F pt).inf' hne (fun v₀ => Φ (fun _ => v₀)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v₀ ∈ F pt, Φ (fun _ => v₀) :=
          sum_le_sum (fun v₀ hv₀ => inf'_le _ hv₀)
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [pt, hne]

/-- Coefficient-1 leaf bound for `gameVal` at `k = 0` relative to a pure superset `A pt`:
for `A pt \ U pt ⊆ F pt` and `0 ≤ Ψ`, `gameVal R p F (fun f => min 1 (C + Ψ f))` is bounded by
`C` plus the empty-pure-set indicator, the collision fraction `|A pt ∩ U pt| / |A pt|`, and the
uniform average of `Ψ` over `A pt` (all with coefficient `1`, zero factor-of-2 amplification). -/
lemma gameVal_zero_le_pure_avg_coeff_one {M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F A U : (Fin 0 → Bool) → Finset (Fin M))
    (hAU : ∀ x, A x \ U x ⊆ F x)
    (C : ℝ) (hC : 0 ≤ C) (Ψ : ((Fin 0 → Bool) → Fin M) → ℝ) (hΨ : ∀ f, 0 ≤ Ψ f) :
    let pt : Fin 0 → Bool := fun i => i.elim0
    gameVal R p F (fun f => min 1 (C + Ψ f)) ≤
      C + (if (A pt).card = 0 then (1 : ℝ) else ((A pt ∩ U pt).card : ℝ) / ((A pt).card : ℝ)) +
        (∑ v₀ ∈ A pt, Ψ (fun _ => v₀)) / ((A pt).card : ℝ) := by
  intro pt
  have havg_nonneg : 0 ≤ (∑ v₀ ∈ A pt, Ψ (fun _ => v₀)) / ((A pt).card : ℝ) :=
    div_nonneg (sum_nonneg (fun v₀ _ => hΨ (fun _ => v₀))) (Nat.cast_nonneg _)
  split_ifs with hzero
  · have hle1 : gameVal R p F (fun f => min 1 (C + Ψ f)) ≤ 1 :=
      gameVal_le_one R p F _ (fun _ => min_le_left 1 _)
    linarith
  · have hA_pos_nat : 0 < (A pt).card := Nat.pos_of_ne_zero hzero
    have hA_pos : (0 : ℝ) < (A pt).card := Nat.cast_pos.mpr hA_pos_nat
    let L : (Fin 0 → Bool) → Finset (Fin M) := fun x => A x \ U x
    have h1 : gameVal R p F (fun f => min 1 (C + Ψ f)) ≤
        gameVal R p L (fun f => min 1 (C + Ψ f)) :=
      gameVal_anti R p F L hAU _ (fun _ => min_le_left 1 _)
    have h2 : gameVal R p L (fun f => min 1 (C + Ψ f)) ≤
        gameVal R p L (fun f => C + min 1 (Ψ f)) := by
      apply gameVal_mono R p L
      intro f
      simp only [min_def]
      split_ifs <;> linarith
    have h3 : gameVal R p L (fun f => C + min 1 (Ψ f)) ≤
        C + gameVal R p L (fun f => min 1 (Ψ f)) :=
      gameVal_add_const_le R p L C hC (fun f => min 1 (Ψ f))
    let g := gameVal R p L (fun f => min 1 (Ψ f))
    have hg_le1 : g ≤ 1 := gameVal_le_one R p L _ (fun _ => min_le_left 1 _)
    have hL_mul : ((L pt).card : ℝ) * g ≤ ∑ v₀ ∈ A pt, Ψ (fun _ => v₀) := by
      have hsum1 := card_mul_gameVal_zero_le_sum R p L (fun f => min 1 (Ψ f))
      have hsum2 : ∑ v₀ ∈ L pt, min 1 (Ψ (fun _ => v₀)) ≤ ∑ v₀ ∈ L pt, Ψ (fun _ => v₀) :=
        sum_le_sum (fun v₀ _ => min_le_right 1 _)
      have hsum3 : ∑ v₀ ∈ L pt, Ψ (fun _ => v₀) ≤ ∑ v₀ ∈ A pt, Ψ (fun _ => v₀) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun v₀ _ _ => hΨ (fun _ => v₀))
      linarith
    have hcard_split : (L pt).card + (A pt ∩ U pt).card = (A pt).card :=
      card_sdiff_add_card_inter (A pt) (U pt)
    have hcard_split_r : ((L pt).card : ℝ) + ((A pt ∩ U pt).card : ℝ) = ((A pt).card : ℝ) := by
      exact_mod_cast hcard_split
    have hU_mul : ((A pt ∩ U pt).card : ℝ) * g ≤ ((A pt ∩ U pt).card : ℝ) := by
      have h_nonneg : (0 : ℝ) ≤ (A pt ∩ U pt).card := Nat.cast_nonneg _
      nlinarith
    have hA_mul : ((A pt).card : ℝ) * g ≤
        ((A pt ∩ U pt).card : ℝ) + ∑ v₀ ∈ A pt, Ψ (fun _ => v₀) := by
      nlinarith
    have hg_div : g ≤ ((A pt ∩ U pt).card : ℝ) / ((A pt).card : ℝ) +
        (∑ v₀ ∈ A pt, Ψ (fun _ => v₀)) / ((A pt).card : ℝ) := by
      rw [← add_div, le_div_iff₀ hA_pos]
      linarith
    linarith

/-- Tightened collision-set recurrence: since `nextCandidates1` filters by `R (f₀ w) y`,
previously accumulated collisions `U (Fin.cons true w)` are also intersected with `N_R(f₀ w)`
via `pureCandidates1 R p U f₀ w`. -/
lemma pureCandidates1_sdiff_pureCandidates1_subset {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (F A U : (Fin (k + 1) → Bool) → Finset (Fin M))
    (hAU : ∀ x, A x \ U x ⊆ F x)
    (f₀ : (Fin k → Bool) → Fin M) (w : Fin k → Bool) :
    pureCandidates1 R p A f₀ w \
      (pureCandidates1 R p U f₀ w ∪
        (univ.filter (fun u : Fin k → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2)).image f₀) ⊆
      nextCandidates1 R p F f₀ w := by
  intro y hy
  simp only [pureCandidates1, nextCandidates1, mem_sdiff, mem_union, mem_filter,
    mem_image, mem_univ, true_and] at hy ⊢
  refine ⟨⟨?_, hy.1.2⟩, ?_⟩
  · apply hAU (Fin.cons true w)
    rw [mem_sdiff]
    exact ⟨hy.1.1, fun hU => hy.2 (Or.inl ⟨hU, hy.1.2⟩)⟩
  · rintro ⟨u, hpar, rfl⟩
    exact hy.2 (Or.inr ⟨u, hpar, rfl⟩)

/-- Exact linear rollout expectation operator `pureAvg R p A Φ` over pure neighborhood
intersections `pureCandidates1` (with zero collision removal). -/
noncomputable def pureAvg {k M : ℕ} (R : Fin M → Fin M → Prop) :
    (p : ℕ) → (A : (Fin k → Bool) → Finset (Fin M)) →
    (((Fin k → Bool) → Fin M) → ℝ) → ℝ :=
  match k with
  | 0 => fun _ A Φ =>
      (∑ v₀ ∈ A (fun i => i.elim0), Φ (fun _ => v₀)) / ((A (fun i => i.elim0)).card : ℝ)
  | _ + 1 => fun p A Φ =>
      pureAvg R p (fun w => A (Fin.cons false w)) (fun f₀ =>
        pureAvg R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ =>
          Φ (glueFun f₀ f₁)))

/-- Total expected empty-pure-leaf + intersected-collision defect `pureDefect R p A U` under `pureAvg`. -/
noncomputable def pureDefect {k M : ℕ} (R : Fin M → Fin M → Prop) :
    (p : ℕ) → (A U : (Fin k → Bool) → Finset (Fin M)) → ℝ :=
  match k with
  | 0 => fun _ A U =>
      let pt : Fin 0 → Bool := fun i => i.elim0
      if (A pt).card = 0 then 1
      else ((A pt ∩ U pt).card : ℝ) / ((A pt).card : ℝ)
  | k + 1 => fun p A U =>
      pureDefect R p (fun w => A (Fin.cons false w)) (fun w => U (Fin.cons false w)) +
      pureAvg R p (fun w => A (Fin.cons false w)) (fun f₀ =>
        pureDefect R (p + 1) (pureCandidates1 R p A f₀)
          (fun w => pureCandidates1 R p U f₀ w ∪
            (univ.filter (fun u : Fin k → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2)).image f₀))

lemma pureAvg_nonneg {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M)) (Φ : ((Fin k → Bool) → Fin M) → ℝ),
      (∀ f, 0 ≤ Φ f) → 0 ≤ pureAvg R p A Φ := by
  induction k with
  | zero =>
    intro p A Φ hΦ
    dsimp [pureAvg]
    exact div_nonneg (sum_nonneg (fun v₀ _ => hΦ (fun _ => v₀))) (Nat.cast_nonneg _)
  | succ k ih =>
    intro p A Φ hΦ
    dsimp [pureAvg]
    exact ih p _ _ (fun f₀ => ih (p + 1) _ _ (fun f₁ => hΦ (glueFun f₀ f₁)))

lemma pureDefect_nonneg {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A U : (Fin k → Bool) → Finset (Fin M)), 0 ≤ pureDefect R p A U := by
  induction k with
  | zero =>
    intro p A U
    dsimp [pureDefect]
    split_ifs <;> positivity
  | succ k ih =>
    intro p A U
    dsimp [pureDefect]
    exact add_nonneg (ih p _ _) (pureAvg_nonneg R p _ _ (fun f₀ => ih (p + 1) _ _))

lemma pureAvg_mono {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M)) (Φ Ψ : ((Fin k → Bool) → Fin M) → ℝ),
      (∀ f, Φ f ≤ Ψ f) → pureAvg R p A Φ ≤ pureAvg R p A Ψ := by
  induction k with
  | zero =>
    intro p A Φ Ψ hle
    dsimp [pureAvg]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun v₀ _ => hle (fun _ => v₀))) (Nat.cast_nonneg _)
  | succ k ih =>
    intro p A Φ Ψ hle
    dsimp [pureAvg]
    exact ih p _ _ _ (fun f₀ => ih (p + 1) _ _ _ (fun f₁ => hle (glueFun f₀ f₁)))

lemma pureAvg_add {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M)) (Φ Ψ : ((Fin k → Bool) → Fin M) → ℝ),
      pureAvg R p A (fun f => Φ f + Ψ f) = pureAvg R p A Φ + pureAvg R p A Ψ := by
  induction k with
  | zero =>
    intro p A Φ Ψ
    dsimp [pureAvg]
    rw [sum_add_distrib, add_div]
  | succ k ih =>
    intro p A Φ Ψ
    dsimp [pureAvg]
    have h1 : (fun f₀ => pureAvg R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ =>
        Φ (glueFun f₀ f₁) + Ψ (glueFun f₀ f₁))) =
      (fun f₀ => pureAvg R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ => Φ (glueFun f₀ f₁)) +
        pureAvg R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ => Ψ (glueFun f₀ f₁))) := by
      funext f₀
      exact ih (p + 1) _ _ _
    rw [h1]
    exact ih p _ _ _

/-- Coefficient-1 Master De-Collision Theorem connecting `gameVal` to `pureDefect + pureAvg`. -/
lemma gameVal_le_pureDefect_add_pureAvg {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (F A U : (Fin k → Bool) → Finset (Fin M))
      (_hAU : ∀ x, A x \ U x ⊆ F x)
      (Φ : ((Fin k → Bool) → Fin M) → ℝ) (_hΦ : ∀ f, 0 ≤ Φ f),
      gameVal R p F (fun f => min 1 (Φ f)) ≤ pureDefect R p A U + pureAvg R p A Φ := by
  induction k with
  | zero =>
    intro p F A U hAU Φ hΦ
    have h0 := gameVal_zero_le_pure_avg_coeff_one R p F A U hAU 0 le_rfl Φ hΦ
    simpa [pureDefect, pureAvg] using h0
  | succ k ih =>
    intro p F A U hAU Φ hΦ
    dsimp [gameVal, pureDefect, pureAvg]
    have hstep1 : ∀ f₀ : (Fin k → Bool) → Fin M,
        gameVal R (p + 1) (nextCandidates1 R p F f₀) (fun f₁ => min 1 (Φ (glueFun f₀ f₁))) ≤
          min 1 (pureDefect R (p + 1) (pureCandidates1 R p A f₀)
            (fun w => pureCandidates1 R p U f₀ w ∪
              (univ.filter (fun u : Fin k → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2)).image f₀) +
            pureAvg R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ => Φ (glueFun f₀ f₁))) := by
      intro f₀
      apply le_min
      · exact gameVal_le_one R (p + 1) _ _ (fun _ => min_le_left 1 _)
      · exact ih (p + 1) (nextCandidates1 R p F f₀) (pureCandidates1 R p A f₀) _
          (pureCandidates1_sdiff_pureCandidates1_subset R p F A U hAU f₀)
          (fun f₁ => Φ (glueFun f₀ f₁)) (fun f₁ => hΦ (glueFun f₀ f₁))
    refine le_trans (gameVal_mono R p _ _ _ hstep1) ?_
    have hstep0 := ih p (fun w => F (Fin.cons false w)) (fun w => A (Fin.cons false w))
      (fun w => U (Fin.cons false w)) (fun w => hAU (Fin.cons false w))
      (fun f₀ => pureDefect R (p + 1) (pureCandidates1 R p A f₀)
        (fun w => pureCandidates1 R p U f₀ w ∪
          (univ.filter (fun u : Fin k → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2)).image f₀) +
        pureAvg R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ => Φ (glueFun f₀ f₁)))
      (fun f₀ => add_nonneg (pureDefect_nonneg R (p + 1) _ _)
        (pureAvg_nonneg R (p + 1) _ _ (fun f₁ => hΦ (glueFun f₀ f₁))))
    rw [pureAvg_add] at hstep0
    linarith

/-- Edge-anchored invariant: for an edge `R a₀ b₀`, every even-parity set `A x` contains `a₀` and
is contained in `N_{R^T}(b₀)`, and every odd-parity set `A x` contains `b₀` and is contained in `N_R(a₀)`. -/
def HasAnchor {k M : ℕ} (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) (p : ℕ)
    (A : (Fin k → Bool) → Finset (Fin M)) : Prop :=
  (∀ x, (weight x + p) % 2 = 0 → a₀ ∈ A x ∧ ∀ a ∈ A x, R a b₀) ∧
  (∀ x, (weight x + p) % 2 ≠ 0 → b₀ ∈ A x ∧ ∀ b ∈ A x, R a₀ b)

/-- `HasAnchor` is preserved along the `0`-subcube and `1`-subcube for any `f₀` chosen in `A (0, ·)`. -/
lemma hasAnchor_pureCandidates1 {k M : ℕ} (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) (p : ℕ)
    (A : (Fin (k + 1) → Bool) → Finset (Fin M))
    (hA : HasAnchor R a₀ b₀ p A)
    (f₀ : (Fin k → Bool) → Fin M) (hf₀ : ∀ w, f₀ w ∈ A (Fin.cons false w)) :
    HasAnchor R a₀ b₀ (p + 1) (pureCandidates1 R p A f₀) := by
  refine ⟨?_, ?_⟩
  · intro w hw
    have hw_odd : (weight w + p) % 2 ≠ 0 := by omega
    have hw0_eq : weight (Fin.cons false w) = weight w := by
      have h := weight_succ (Fin.cons false w)
      simp at h
      exact h
    have hw1_eq : weight (Fin.cons true w) = 1 + weight w := by
      have h := weight_succ (Fin.cons true w)
      simp at h
      exact h
    have hw0_odd : (weight (Fin.cons false w) + p) % 2 ≠ 0 := by omega
    have hw1_even : (weight (Fin.cons true w) + p) % 2 = 0 := by omega
    have hf₀_prop := (hA.2 (Fin.cons false w) hw0_odd).2 (f₀ w) (hf₀ w)
    have hA1 := hA.1 (Fin.cons true w) hw1_even
    refine ⟨?_, ?_⟩
    · simp only [pureCandidates1, mem_filter, hw_odd, ↓reduceIte]
      exact ⟨hA1.1, hf₀_prop⟩
    · intro a ha
      simp only [pureCandidates1, mem_filter] at ha
      exact hA1.2 a ha.1
  · intro w hw
    have hw_even : (weight w + p) % 2 = 0 := by omega
    have hw0_eq : weight (Fin.cons false w) = weight w := by
      have h := weight_succ (Fin.cons false w)
      simp at h
      exact h
    have hw1_eq : weight (Fin.cons true w) = 1 + weight w := by
      have h := weight_succ (Fin.cons true w)
      simp at h
      exact h
    have hw0_even : (weight (Fin.cons false w) + p) % 2 = 0 := by omega
    have hw1_odd : (weight (Fin.cons true w) + p) % 2 ≠ 0 := by omega
    have hf₀_prop := (hA.1 (Fin.cons false w) hw0_even).2 (f₀ w) (hf₀ w)
    have hA2 := hA.2 (Fin.cons true w) hw1_odd
    refine ⟨?_, ?_⟩
    · simp only [pureCandidates1, mem_filter, hw_even, ↓reduceIte]
      exact ⟨hA2.1, hf₀_prop⟩
    · intro b hb
      simp only [pureCandidates1, mem_filter] at hb
      exact hA2.2 b hb.1

/-- Under `HasAnchor`, every candidate set `A x` is nonempty (`1 ≤ (A x).card`). -/
lemma hasAnchor_card_pos {k M : ℕ} (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) (p : ℕ)
    (A : (Fin k → Bool) → Finset (Fin M)) (hA : HasAnchor R a₀ b₀ p A) (x : Fin k → Bool) :
    1 ≤ (A x).card := by
  by_cases hpar : (weight x + p) % 2 = 0
  · exact card_pos.mpr ⟨a₀, (hA.1 x hpar).1⟩
  · exact card_pos.mpr ⟨b₀, (hA.2 x hpar).1⟩

/-- `pureAvg R p A Φ` only depends on the values of `Φ f` for maps `f` satisfying `∀ x, f x ∈ A x`. -/
lemma pureAvg_mono_on_mem {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M)) (Φ Ψ : ((Fin k → Bool) → Fin M) → ℝ),
      (∀ f, (∀ x, f x ∈ A x) → Φ f ≤ Ψ f) →
      pureAvg R p A Φ ≤ pureAvg R p A Ψ := by
  induction k with
  | zero =>
    intro p A Φ Ψ hle
    let pt : Fin 0 → Bool := fun i => i.elim0
    dsimp [pureAvg]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro v₀ hv₀
    apply hle (fun _ => v₀)
    intro x
    have hx : x = pt := Subsingleton.elim _ _
    rw [hx]
    exact hv₀
  | succ k ih =>
    intro p A Φ Ψ hle
    dsimp [pureAvg]
    apply ih p (fun w => A (Fin.cons false w))
    intro f₀ hf₀
    apply ih (p + 1) (pureCandidates1 R p A f₀)
    intro f₁ hf₁
    apply hle (glueFun f₀ f₁)
    intro x
    dsimp [glueFun]
    have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hcons, hx0]
      exact hf₀ (Fin.tail x)
    · simp only [↓reduceIte]
      rw [← hcons, hx0]
      exact (mem_filter.mp (hf₁ (Fin.tail x))).1

/-- `HasAnchor` is inherited by the `0`-subcube `fun w => A (Fin.cons false w)`. -/
lemma hasAnchor_cons_false {k M : ℕ} (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) (p : ℕ)
    (A : (Fin (k + 1) → Bool) → Finset (Fin M)) (hA : HasAnchor R a₀ b₀ p A) :
    HasAnchor R a₀ b₀ p (fun w => A (Fin.cons false w)) := by
  refine ⟨?_, ?_⟩
  · intro w hw
    have hw0_eq : weight (Fin.cons false w) = weight w := by
      have h := weight_succ (Fin.cons false w)
      simp at h
      exact h
    exact hA.1 (Fin.cons false w) (by omega)
  · intro w hw
    have hw0_eq : weight (Fin.cons false w) = weight w := by
      have h := weight_succ (Fin.cons false w)
      simp at h
      exact h
    exact hA.2 (Fin.cons false w) (by omega)

/-- Under `HasAnchor`, `pureAvg R p A` is a true probability expectation (`pureAvg R p A (fun _ => c) = c`). -/
lemma pureAvg_const_of_hasAnchor {k M : ℕ} (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M)),
      HasAnchor R a₀ b₀ p A → ∀ (c : ℝ), pureAvg R p A (fun _ => c) = c := by
  induction k with
  | zero =>
    intro p A hA c
    let pt : Fin 0 → Bool := fun i => i.elim0
    have hpos : 0 < ((A pt).card : ℝ) := by
      exact_mod_cast hasAnchor_card_pos R a₀ b₀ p A hA pt
    dsimp [pureAvg]
    rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c (ne_of_gt hpos)]
  | succ k ih =>
    intro p A hA c
    dsimp [pureAvg]
    have hle1 : pureAvg R p (fun w => A (Fin.cons false w))
        (fun f₀ => pureAvg R (p + 1) (pureCandidates1 R p A f₀) (fun _ => c)) ≤
        pureAvg R p (fun w => A (Fin.cons false w)) (fun _ => c) := by
      apply pureAvg_mono_on_mem R p (fun w => A (Fin.cons false w))
      intro f₀ hf₀
      rw [ih (p + 1) (pureCandidates1 R p A f₀) (hasAnchor_pureCandidates1 R a₀ b₀ p A hA f₀ hf₀) c]
    have hle2 : pureAvg R p (fun w => A (Fin.cons false w)) (fun _ => c) ≤
        pureAvg R p (fun w => A (Fin.cons false w))
          (fun f₀ => pureAvg R (p + 1) (pureCandidates1 R p A f₀) (fun _ => c)) := by
      apply pureAvg_mono_on_mem R p (fun w => A (Fin.cons false w))
      intro f₀ hf₀
      rw [ih (p + 1) (pureCandidates1 R p A f₀) (hasAnchor_pureCandidates1 R a₀ b₀ p A hA f₀ hf₀) c]
    have heq := le_antisymm hle1 hle2
    rw [heq, ih p (fun w => A (Fin.cons false w)) (hasAnchor_cons_false R a₀ b₀ p A hA) c]

/-- Recursive pure leaf candidate set `pureLeaf R p A f x` reached by vertex `x` under trajectory `f`. -/
noncomputable def pureLeaf {k M : ℕ} (R : Fin M → Fin M → Prop) :
    (p : ℕ) → (A : (Fin k → Bool) → Finset (Fin M)) →
    (f : (Fin k → Bool) → Fin M) → (x : Fin k → Bool) → Finset (Fin M) :=
  match k with
  | 0 => fun _ A _ x => A x
  | _ + 1 => fun p A f x =>
      if x 0 = false then
        pureLeaf R p (fun w => A (Fin.cons false w))
          (fun w => f (Fin.cons false w)) (Fin.tail x)
      else
        pureLeaf R (p + 1) (pureCandidates1 R p A (fun w => f (Fin.cons false w)))
          (fun w => f (Fin.cons true w)) (Fin.tail x)

lemma glueFun_cons_false {k M : ℕ} (f₀ f₁ : (Fin k → Bool) → Fin M) :
    (fun w => glueFun f₀ f₁ (Fin.cons false w)) = f₀ := by
  funext w
  simp [glueFun]

lemma glueFun_cons_true {k M : ℕ} (f₀ f₁ : (Fin k → Bool) → Fin M) :
    (fun w => glueFun f₀ f₁ (Fin.cons true w)) = f₁ := by
  funext w
  simp [glueFun]

lemma pureLeaf_glueFun_false {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (A : (Fin (k + 1) → Bool) → Finset (Fin M))
    (f₀ f₁ : (Fin k → Bool) → Fin M) (w : Fin k → Bool) :
    pureLeaf R p A (glueFun f₀ f₁) (Fin.cons false w) =
      pureLeaf R p (fun u => A (Fin.cons false u)) f₀ w := by
  dsimp [pureLeaf]
  rw [glueFun_cons_false]
  simp

lemma pureLeaf_glueFun_true {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (A : (Fin (k + 1) → Bool) → Finset (Fin M))
    (f₀ f₁ : (Fin k → Bool) → Fin M) (w : Fin k → Bool) :
    pureLeaf R p A (glueFun f₀ f₁) (Fin.cons true w) =
      pureLeaf R (p + 1) (pureCandidates1 R p A f₀) f₁ w := by
  dsimp [pureLeaf]
  rw [glueFun_cons_false, glueFun_cons_true]
  simp

/-- Splitting a sum over `x : Fin (k + 1) → Bool` into the `0`-subcube and `1`-subcube. -/
lemma sum_bool_succ {k : ℕ} {β : Type*} [AddCommMonoid β] (g : (Fin (k + 1) → Bool) → β) :
    ∑ x : Fin (k + 1) → Bool, g x =
      (∑ w : Fin k → Bool, g (Fin.cons false w)) + (∑ w : Fin k → Bool, g (Fin.cons true w)) := by
  let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun ⟨b, w⟩ => by simp
      right_inv := fun x => Fin.cons_self_tail x }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-- Under `HasAnchor`, `pureDefect R p A U` (when `∀ x, (U x).card + 2 ^ k ≤ θ`) is bounded by
`pureAvg` of the sum over all vertices `x : Fin k → Bool` of `θ / (pureLeaf R p A f x).card`. -/
lemma pureDefect_le_pureAvg_sum_inv_pureLeaf {k M : ℕ} (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) (θ : ℕ) :
    ∀ (p : ℕ) (A U : (Fin k → Bool) → Finset (Fin M)),
      HasAnchor R a₀ b₀ p A →
      (∀ x, (U x).card + 2 ^ k ≤ θ) →
      pureDefect R p A U ≤
        pureAvg R p A (fun f => ∑ x : Fin k → Bool, (θ : ℝ) / ((pureLeaf R p A f x).card : ℝ)) := by
  induction k with
  | zero =>
    intro p A U hA hU
    let pt : Fin 0 → Bool := fun i => i.elim0
    have hcard_pos : 1 ≤ (A pt).card := hasAnchor_card_pos R a₀ b₀ p A hA pt
    have hne_zero : (A pt).card ≠ 0 := by omega
    have hpos_r : (0 : ℝ) < (A pt).card := by exact_mod_cast hcard_pos
    have hU_le : (A pt ∩ U pt).card ≤ θ := by
      have h1 : (A pt ∩ U pt).card ≤ (U pt).card := card_le_card inter_subset_right
      have h2 := hU pt
      omega
    have h_univ : (univ : Finset (Fin 0 → Bool)) = {pt} := by
      ext x
      rw [mem_singleton]
      exact iff_of_true (mem_univ x) (Subsingleton.elim x pt)
    dsimp [pureDefect, pureLeaf]
    rw [if_neg hne_zero]
    simp only [h_univ, sum_singleton]
    rw [pureAvg_const_of_hasAnchor R a₀ b₀ p A hA]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hU_le) (le_of_lt hpos_r)
  | succ k ih =>
    intro p A U hA hU
    dsimp [pureDefect, pureAvg]
    have hU0 : ∀ w : Fin k → Bool, (U (Fin.cons false w)).card + 2 ^ k ≤ θ := by
      intro w
      have hw := hU (Fin.cons false w)
      have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h0 := ih p (fun w => A (Fin.cons false w)) (fun w => U (Fin.cons false w))
      (hasAnchor_cons_false R a₀ b₀ p A hA) hU0
    have h1 : pureAvg R p (fun w => A (Fin.cons false w))
        (fun f₀ => pureDefect R (p + 1) (pureCandidates1 R p A f₀)
          (fun w => pureCandidates1 R p U f₀ w ∪
            (univ.filter (fun u : Fin k → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2)).image f₀)) ≤
        pureAvg R p (fun w => A (Fin.cons false w))
          (fun f₀ => pureAvg R (p + 1) (pureCandidates1 R p A f₀)
            (fun f₁ => ∑ w : Fin k → Bool, (θ : ℝ) /
              ((pureLeaf R (p + 1) (pureCandidates1 R p A f₀) f₁ w).card : ℝ))) := by
      apply pureAvg_mono_on_mem R p (fun w => A (Fin.cons false w))
      intro f₀ hf₀
      apply ih (p + 1) (pureCandidates1 R p A f₀) _ (hasAnchor_pureCandidates1 R a₀ b₀ p A hA f₀ hf₀)
      intro w
      have hsub1 : pureCandidates1 R p U f₀ w ⊆ U (Fin.cons true w) := filter_subset _ _
      have hsub2 : (univ.filter (fun u : Fin k → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2)).image f₀ ⊆
          univ.image f₀ := image_subset_image (filter_subset _ _)
      have hcard_union : (pureCandidates1 R p U f₀ w ∪
          (univ.filter (fun u : Fin k → Bool => (weight u + p) % 2 = (weight w + p + 1) % 2)).image f₀).card ≤
          (U (Fin.cons true w) ∪ univ.image f₀).card :=
        card_le_card (union_subset_union hsub1 hsub2)
      have hcard_bound := card_union_image_le (U (Fin.cons true w)) f₀ θ (hU (Fin.cons true w))
      omega
    have hsplit : pureAvg R p (fun w => A (Fin.cons false w))
        (fun f₀ => pureAvg R (p + 1) (pureCandidates1 R p A f₀)
          (fun f₁ => ∑ x : Fin (k + 1) → Bool, (θ : ℝ) / ((pureLeaf R p A (glueFun f₀ f₁) x).card : ℝ))) =
        pureAvg R p (fun w => A (Fin.cons false w))
          (fun f₀ => ∑ w : Fin k → Bool, (θ : ℝ) / ((pureLeaf R p (fun u => A (Fin.cons false u)) f₀ w).card : ℝ)) +
        pureAvg R p (fun w => A (Fin.cons false w))
          (fun f₀ => pureAvg R (p + 1) (pureCandidates1 R p A f₀)
            (fun f₁ => ∑ w : Fin k → Bool, (θ : ℝ) /
              ((pureLeaf R (p + 1) (pureCandidates1 R p A f₀) f₁ w).card : ℝ))) := by
      rw [← pureAvg_add]
      apply le_antisymm
      · apply pureAvg_mono_on_mem R p (fun w => A (Fin.cons false w))
        intro f₀ hf₀
        have hA1 := hasAnchor_pureCandidates1 R a₀ b₀ p A hA f₀ hf₀
        have heq_f1 : (fun f₁ => ∑ x : Fin (k + 1) → Bool, (θ : ℝ) / ((pureLeaf R p A (glueFun f₀ f₁) x).card : ℝ)) =
            (fun f₁ => (∑ w : Fin k → Bool, (θ : ℝ) / ((pureLeaf R p (fun u => A (Fin.cons false u)) f₀ w).card : ℝ)) +
              (∑ w : Fin k → Bool, (θ : ℝ) / ((pureLeaf R (p + 1) (pureCandidates1 R p A f₀) f₁ w).card : ℝ))) := by
          funext f₁
          rw [sum_bool_succ]
          have h_f : (∑ w : Fin k → Bool, (θ : ℝ) / ((pureLeaf R p A (glueFun f₀ f₁) (Fin.cons false w)).card : ℝ)) =
              ∑ w : Fin k → Bool, (θ : ℝ) / ((pureLeaf R p (fun u => A (Fin.cons false u)) f₀ w).card : ℝ) :=
            sum_congr rfl (fun w _ => by rw [pureLeaf_glueFun_false])
          have h_t : (∑ w : Fin k → Bool, (θ : ℝ) / ((pureLeaf R p A (glueFun f₀ f₁) (Fin.cons true w)).card : ℝ)) =
              ∑ w : Fin k → Bool, (θ : ℝ) / ((pureLeaf R (p + 1) (pureCandidates1 R p A f₀) f₁ w).card : ℝ) :=
            sum_congr rfl (fun w _ => by rw [pureLeaf_glueFun_true])
          rw [h_f, h_t]
        rw [heq_f1, pureAvg_add, pureAvg_const_of_hasAnchor R a₀ b₀ (p + 1) _ hA1]
      · apply pureAvg_mono_on_mem R p (fun w => A (Fin.cons false w))
        intro f₀ hf₀
        have hA1 := hasAnchor_pureCandidates1 R a₀ b₀ p A hA f₀ hf₀
        have heq_f1 : (fun f₁ => ∑ x : Fin (k + 1) → Bool, (θ : ℝ) / ((pureLeaf R p A (glueFun f₀ f₁) x).card : ℝ)) =
            (fun f₁ => (∑ w : Fin k → Bool, (θ : ℝ) / ((pureLeaf R p (fun u => A (Fin.cons false u)) f₀ w).card : ℝ)) +
              (∑ w : Fin k → Bool, (θ : ℝ) / ((pureLeaf R (p + 1) (pureCandidates1 R p A f₀) f₁ w).card : ℝ))) := by
          funext f₁
          rw [sum_bool_succ]
          have h_f : (∑ w : Fin k → Bool, (θ : ℝ) / ((pureLeaf R p A (glueFun f₀ f₁) (Fin.cons false w)).card : ℝ)) =
              ∑ w : Fin k → Bool, (θ : ℝ) / ((pureLeaf R p (fun u => A (Fin.cons false u)) f₀ w).card : ℝ) :=
            sum_congr rfl (fun w _ => by rw [pureLeaf_glueFun_false])
          have h_t : (∑ w : Fin k → Bool, (θ : ℝ) / ((pureLeaf R p A (glueFun f₀ f₁) (Fin.cons true w)).card : ℝ)) =
              ∑ w : Fin k → Bool, (θ : ℝ) / ((pureLeaf R (p + 1) (pureCandidates1 R p A f₀) f₁ w).card : ℝ) :=
            sum_congr rfl (fun w _ => by rw [pureLeaf_glueFun_true])
          rw [h_f, h_t]
        rw [heq_f1, pureAvg_add, pureAvg_const_of_hasAnchor R a₀ b₀ (p + 1) _ hA1]
    linarith

lemma pureAvg_zero {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M)),
      pureAvg R p A (fun _ => 0) = 0 := by
  induction k with
  | zero =>
    intro p A
    dsimp [pureAvg]
    simp
  | succ k ih =>
    intro p A
    dsimp [pureAvg]
    have h1 : (fun f₀ => pureAvg R (p + 1) (pureCandidates1 R p A f₀) (fun _ => 0)) = (fun _ => 0) := by
      funext f₀
      exact ih (p + 1) _
    rw [h1]
    exact ih p _

lemma pureAvg_sum {k M : ℕ} {ι : Type*} (R : Fin M → Fin M → Prop) (p : ℕ)
    (A : (Fin k → Bool) → Finset (Fin M)) (S : Finset ι)
    (g : ι → ((Fin k → Bool) → Fin M) → ℝ) :
    pureAvg R p A (fun f => ∑ i ∈ S, g i f) = ∑ i ∈ S, pureAvg R p A (fun f => g i f) := by
  classical
  induction' S using Finset.induction_on with a s ha ih
  · simp [pureAvg_zero]
  · simp_rw [sum_insert ha]
    rw [pureAvg_add, ih]

/-- Reduction of `IsBipartiteEmbedding R 0 (fun _ => univ)` to the pure inverse-cardinality expectation
`∑ x, pureAvg R 0 A (fun f => 2^n / (pureLeaf R 0 A f x).card) < 1` under `HasAnchor R a₀ b₀ 0 A`. -/
lemma exists_bipartite_embedding_of_pureAvg_sum_inv_pureLeaf_lt_one {n M : ℕ}
    (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M)
    (A : (Fin n → Bool) → Finset (Fin M))
    (hA : HasAnchor R a₀ b₀ 0 A)
    (hlt : ∑ x : Fin n → Bool,
      pureAvg R 0 A (fun f => ((2 ^ n : ℕ) : ℝ) / ((pureLeaf R 0 A f x).card : ℝ)) < 1) :
    ∃ f : (Fin n → Bool) → Fin M, IsBipartiteEmbedding R 0 (fun _ => univ) f := by
  have h1 := gameVal_le_pureDefect_add_pureAvg R 0 (fun _ => univ) A (fun _ => ∅)
    (fun x => le_trans sdiff_subset (subset_univ _)) (fun _ => 0) (fun _ => le_rfl)
  have hmin : (fun _ : (Fin n → Bool) → Fin M => min (1 : ℝ) 0) = (fun _ => 0) := by
    funext _; exact min_eq_right zero_le_one
  rw [hmin, pureAvg_zero, add_zero] at h1
  have h2 := pureDefect_le_pureAvg_sum_inv_pureLeaf R a₀ b₀ (2 ^ n) 0 A (fun _ => ∅) hA (fun _ => by simp)
  rw [pureAvg_sum] at h2
  have hgame_lt : gameVal R 0 (fun _ => univ) (fun _ => 0) < 1 :=
    lt_of_le_of_lt (le_trans h1 h2) hlt
  obtain ⟨f, hf, _⟩ := exists_bipartite_embedding_of_gameVal_lt_one R 0 (fun _ => univ) (fun _ => 0) hgame_lt
  exact ⟨f, hf⟩

/-- When `x = Fin.cons false w`, `pureLeaf` depends only on the `0`-subcube, so the `1`-subcube
expectation in `pureAvg` collapses identically to `1` under `HasAnchor`. -/
lemma pureAvg_pureLeaf_cons_false {k M : ℕ} (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) (p : ℕ)
    (A : (Fin (k + 1) → Bool) → Finset (Fin M)) (hA : HasAnchor R a₀ b₀ p A)
    (w : Fin k → Bool) (g : Finset (Fin M) → ℝ) :
    pureAvg R p A (fun f => g (pureLeaf R p A f (Fin.cons false w))) =
      pureAvg R p (fun u => A (Fin.cons false u))
        (fun f₀ => g (pureLeaf R p (fun u => A (Fin.cons false u)) f₀ w)) := by
  dsimp [pureAvg]
  apply le_antisymm
  · apply pureAvg_mono_on_mem R p (fun u => A (Fin.cons false u))
    intro f₀ hf₀
    have hA1 := hasAnchor_pureCandidates1 R a₀ b₀ p A hA f₀ hf₀
    have heq : (fun f₁ => g (pureLeaf R p A (glueFun f₀ f₁) (Fin.cons false w))) =
        (fun _ => g (pureLeaf R p (fun u => A (Fin.cons false u)) f₀ w)) := by
      funext f₁
      rw [pureLeaf_glueFun_false]
    rw [heq, pureAvg_const_of_hasAnchor R a₀ b₀ (p + 1) _ hA1]
  · apply pureAvg_mono_on_mem R p (fun u => A (Fin.cons false u))
    intro f₀ hf₀
    have hA1 := hasAnchor_pureCandidates1 R a₀ b₀ p A hA f₀ hf₀
    have heq : (fun f₁ => g (pureLeaf R p A (glueFun f₀ f₁) (Fin.cons false w))) =
        (fun _ => g (pureLeaf R p (fun u => A (Fin.cons false u)) f₀ w)) := by
      funext f₁
      rw [pureLeaf_glueFun_false]
    rw [heq, pureAvg_const_of_hasAnchor R a₀ b₀ (p + 1) _ hA1]

/-- When `x = Fin.cons true w`, `pureAvg` of `g (pureLeaf ...)` unfolds to the `0`-subcube expectation
of the `1`-subcube expectation on `pureCandidates1 R p A f₀`. -/
lemma pureAvg_pureLeaf_cons_true {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (A : (Fin (k + 1) → Bool) → Finset (Fin M))
    (w : Fin k → Bool) (g : Finset (Fin M) → ℝ) :
    pureAvg R p A (fun f => g (pureLeaf R p A f (Fin.cons true w))) =
      pureAvg R p (fun u => A (Fin.cons false u))
        (fun f₀ => pureAvg R (p + 1) (pureCandidates1 R p A f₀)
          (fun f₁ => g (pureLeaf R (p + 1) (pureCandidates1 R p A f₀) f₁ w))) := by
  rfl

/-- For the all-false vertex `fun _ => false`, `pureLeaf` is identically `A (fun _ => false)`
for every trajectory `f`. -/
lemma pureLeaf_all_false {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M)) (f : (Fin k → Bool) → Fin M),
      pureLeaf R p A f (fun _ => false) = A (fun _ => false) := by
  induction k with
  | zero =>
    intro p A f
    rfl
  | succ k ih =>
    intro p A f
    dsimp [pureLeaf]
    have htail : Fin.tail (fun _ : Fin (k + 1) => false) = (fun _ : Fin k => false) := rfl
    have hcons : Fin.cons false (fun _ : Fin k => false) = (fun _ : Fin (k + 1) => false) := by
      ext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [htail, ih p (fun w => A (Fin.cons false w)) (fun w => f (Fin.cons false w)), hcons]

/-- Under `HasAnchor`, the marginal distribution of `f (fun _ => false)` under `pureAvg R p A`
is the exact uniform distribution on `A (fun _ => false)`. -/
lemma pureAvg_eval_all_false {k M : ℕ} (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M)),
      HasAnchor R a₀ b₀ p A →
      ∀ (h : Fin M → ℝ),
        pureAvg R p A (fun f => h (f (fun _ => false))) =
          (∑ v₀ ∈ A (fun _ => false), h v₀) / ((A (fun _ => false)).card : ℝ) := by
  induction k with
  | zero =>
    intro p A _ h
    let pt : Fin 0 → Bool := fun i => i.elim0
    have heq : (fun _ : Fin 0 => false) = pt := Subsingleton.elim _ _
    dsimp [pureAvg]
    rw [heq]
  | succ k ih =>
    intro p A hA h
    dsimp [pureAvg]
    have hcons : Fin.cons false (fun _ : Fin k => false) = (fun _ : Fin (k + 1) => false) := by
      ext i
      exact Fin.cases rfl (fun _ => rfl) i
    have h1 : pureAvg R p (fun w => A (Fin.cons false w))
        (fun f₀ => pureAvg R (p + 1) (pureCandidates1 R p A f₀)
          (fun f₁ => h (glueFun f₀ f₁ (fun _ => false)))) =
        pureAvg R p (fun w => A (Fin.cons false w)) (fun f₀ => h (f₀ (fun _ => false))) := by
      apply le_antisymm
      · apply pureAvg_mono_on_mem R p (fun w => A (Fin.cons false w))
        intro f₀ hf₀
        have hA1 := hasAnchor_pureCandidates1 R a₀ b₀ p A hA f₀ hf₀
        have heq_f1 : (fun f₁ => h (glueFun f₀ f₁ (fun _ => false))) =
            (fun _ => h (f₀ (fun _ => false))) := by
          funext f₁
          rfl
        rw [heq_f1, pureAvg_const_of_hasAnchor R a₀ b₀ (p + 1) _ hA1]
      · apply pureAvg_mono_on_mem R p (fun w => A (Fin.cons false w))
        intro f₀ hf₀
        have hA1 := hasAnchor_pureCandidates1 R a₀ b₀ p A hA f₀ hf₀
        have heq_f1 : (fun f₁ => h (glueFun f₀ f₁ (fun _ => false))) =
            (fun _ => h (f₀ (fun _ => false))) := by
          funext f₁
          rfl
        rw [heq_f1, pureAvg_const_of_hasAnchor R a₀ b₀ (p + 1) _ hA1]
    rw [h1, ih p (fun w => A (Fin.cons false w)) (hasAnchor_cons_false R a₀ b₀ p A hA) h, hcons]

/-- Under `HasAnchor`, `pureAvg` of any function of `pureLeaf R p A f (fun _ => false)`
is simply `g (A (fun _ => false))`. -/
lemma pureAvg_pureLeaf_all_false {k M : ℕ} (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) (p : ℕ)
    (A : (Fin k → Bool) → Finset (Fin M)) (hA : HasAnchor R a₀ b₀ p A)
    (g : Finset (Fin M) → ℝ) :
    pureAvg R p A (fun f => g (pureLeaf R p A f (fun _ => false))) = g (A (fun _ => false)) := by
  have heq : (fun f => g (pureLeaf R p A f (fun _ => false))) = (fun _ => g (A (fun _ => false))) := by
    funext f
    rw [pureLeaf_all_false]
  rw [heq, pureAvg_const_of_hasAnchor R a₀ b₀ p A hA]

/-- At the all-false vertex `fun _ => false`, `pureCandidates1` filters `A (Fin.cons true (fun _ => false))`
solely by adjacency in `R` to `f₀ (fun _ => false)`. -/
lemma pureCandidates1_all_false {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (A : (Fin (k + 1) → Bool) → Finset (Fin M)) (f₀ : (Fin k → Bool) → Fin M) :
    pureCandidates1 R p A f₀ (fun _ => false) =
      (A (Fin.cons true (fun _ => false))).filter
        (fun y => if p % 2 = 0 then R (f₀ (fun _ => false)) y else R y (f₀ (fun _ => false))) := by
  dsimp [pureCandidates1]
  have hw : weight (fun _ : Fin k => false) = 0 := by simp [weight]
  rw [hw, zero_add]

/-- `pureLeaf` commutes with pointwise filtering of the candidate sets `A`. -/
lemma pureLeaf_filter {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M))
      (Q : (Fin k → Bool) → Fin M → Prop) [∀ u, DecidablePred (Q u)]
      (f : (Fin k → Bool) → Fin M) (x : Fin k → Bool),
      pureLeaf R p (fun u => (A u).filter (Q u)) f x = (pureLeaf R p A f x).filter (Q x) := by
  induction k with
  | zero =>
    intro p A Q _ f x
    rfl
  | succ k ih =>
    intro p A Q _ f x
    dsimp [pureLeaf]
    split_ifs with hx0
    · rw [ih p (fun w => A (Fin.cons false w)) (fun w => Q (Fin.cons false w))]
      have hcons : Fin.cons false (Fin.tail x) = x := by
        ext i
        refine Fin.cases ?_ (fun j => rfl) i
        simp [hx0]
      rw [hcons]
    · have hcand : pureCandidates1 R p (fun u => (A u).filter (Q u)) (fun w => f (Fin.cons false w)) =
          fun w => (pureCandidates1 R p A (fun w => f (Fin.cons false w)) w).filter (Q (Fin.cons true w)) := by
        funext w
        ext y
        simp only [pureCandidates1, mem_filter]
        tauto
      rw [hcand, ih (p + 1) (pureCandidates1 R p A (fun w => f (Fin.cons false w)))
        (fun w => Q (Fin.cons true w))]
      have hx0_true : x 0 = true := Bool.eq_true_of_not_eq_false hx0
      have hcons : Fin.cons true (Fin.tail x) = x := by
        ext i
        refine Fin.cases ?_ (fun j => rfl) i
        simp [hx0_true]
      rw [hcons]

/-- Decomposition of `pureLeaf` on `pureCandidates1`: it filters the `1`-subcube `pureLeaf`
by adjacency in `R` to `f₀ w`. -/
lemma pureLeaf_pureCandidates1 {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (A : (Fin (k + 1) → Bool) → Finset (Fin M)) (f₀ f₁ : (Fin k → Bool) → Fin M)
    (w : Fin k → Bool) :
    pureLeaf R (p + 1) (pureCandidates1 R p A f₀) f₁ w =
      (pureLeaf R (p + 1) (fun u => A (Fin.cons true u)) f₁ w).filter
        (fun y => if (weight w + p) % 2 = 0 then R (f₀ w) y else R y (f₀ w)) := by
  classical
  exact pureLeaf_filter R (p + 1) (fun u => A (Fin.cons true u))
    (fun u y => if (weight u + p) % 2 = 0 then R (f₀ u) y else R y (f₀ u)) f₁ w

/-- Under `HasAnchor`, `pureAvg` of `g (pureLeaf R p A f (Fin.cons true (fun _ => false)))`
is the exact uniform average over `v₀ ∈ A (fun _ => false)` of `g` applied to the `R`-neighborhood
of `v₀` in `A (Fin.cons true (fun _ => false))`. -/
lemma pureAvg_pureLeaf_cons_true_all_false {k M : ℕ} (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) (p : ℕ)
    (A : (Fin (k + 1) → Bool) → Finset (Fin M)) (hA : HasAnchor R a₀ b₀ p A)
    (g : Finset (Fin M) → ℝ) :
    pureAvg R p A (fun f => g (pureLeaf R p A f (Fin.cons true (fun _ => false)))) =
      (∑ v₀ ∈ A (fun _ => false),
        g ((A (Fin.cons true (fun _ => false))).filter
          (fun y => if p % 2 = 0 then R v₀ y else R y v₀))) /
        ((A (fun _ => false)).card : ℝ) := by
  rw [pureAvg_pureLeaf_cons_true]
  have hcons : Fin.cons false (fun _ : Fin k => false) = (fun _ : Fin (k + 1) => false) := by
    ext i
    exact Fin.cases rfl (fun _ => rfl) i
  have h1 : pureAvg R p (fun u => A (Fin.cons false u))
      (fun f₀ => pureAvg R (p + 1) (pureCandidates1 R p A f₀)
        (fun f₁ => g (pureLeaf R (p + 1) (pureCandidates1 R p A f₀) f₁ (fun _ => false)))) =
      pureAvg R p (fun u => A (Fin.cons false u))
        (fun f₀ => g ((A (Fin.cons true (fun _ => false))).filter
          (fun y => if p % 2 = 0 then R (f₀ (fun _ => false)) y else R y (f₀ (fun _ => false))))) := by
    apply le_antisymm
    · apply pureAvg_mono_on_mem R p (fun u => A (Fin.cons false u))
      intro f₀ hf₀
      have hA1 := hasAnchor_pureCandidates1 R a₀ b₀ p A hA f₀ hf₀
      rw [pureAvg_pureLeaf_all_false R a₀ b₀ (p + 1) (pureCandidates1 R p A f₀) hA1,
        pureCandidates1_all_false]
    · apply pureAvg_mono_on_mem R p (fun u => A (Fin.cons false u))
      intro f₀ hf₀
      have hA1 := hasAnchor_pureCandidates1 R a₀ b₀ p A hA f₀ hf₀
      rw [pureAvg_pureLeaf_all_false R a₀ b₀ (p + 1) (pureCandidates1 R p A f₀) hA1,
        pureCandidates1_all_false]
  rw [h1, pureAvg_eval_all_false R a₀ b₀ p (fun u => A (Fin.cons false u))
    (hasAnchor_cons_false R a₀ b₀ p A hA)
    (fun v₀ => g ((A (Fin.cons true (fun _ => false))).filter
      (fun y => if p % 2 = 0 then R v₀ y else R y v₀))), hcons]

lemma update_cons_zero {k : ℕ} (a b : Bool) (w : Fin k → Bool) :
    Function.update (@Fin.cons k (fun _ => Bool) a w) 0 b = Fin.cons b w := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

lemma update_cons_succ {k : ℕ} (a b : Bool) (w : Fin k → Bool) (j : Fin k) :
    Function.update (@Fin.cons k (fun _ => Bool) a w) j.succ b =
      Fin.cons a (Function.update w j b) := by
  ext i
  refine Fin.cases ?_ (fun l => ?_) i
  · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero, Fin.cons_zero]
  · by_cases h : l = j
    · subst h; simp
    · simp [h, Fin.succ_inj]

/-- Exact closed-form formula for `pureLeaf R p A f x`: it is the subset of `y ∈ A x`
adjacent in `R` (with parity-determined direction) to `f (Function.update x i false)`
for every back-neighbor coordinate `i` with `x i = true`. -/
lemma pureLeaf_eq_filter {k M : ℕ} (R : Fin M → Fin M → Prop) [DecidableRel R] :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M))
      (f : (Fin k → Bool) → Fin M) (x : Fin k → Bool),
      pureLeaf R p A f x =
        (A x).filter (fun y => ∀ i : Fin k, x i = true →
          if (weight x + p) % 2 = 1 then
            R (f (Function.update x i false)) y
          else
            R y (f (Function.update x i false))) := by
  induction k with
  | zero =>
    intro p A f x
    ext y
    simp [pureLeaf]
  | succ k ih =>
    intro p A f x
    have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    rw [← hcons]
    generalize Fin.tail x = w
    cases hx0 : x 0
    · dsimp [pureLeaf]
      rw [Fin.tail_cons, ih p (fun u => A (Fin.cons false u)) (fun u => f (Fin.cons false u)) w]
      have hw : weight (Fin.cons false w) = weight w := by
        have h := weight_succ (Fin.cons false w)
        simpa using h
      ext y
      simp only [mem_filter, hw, Fin.forall_fin_succ, Fin.cons_zero, Bool.false_eq_true,
        IsEmpty.forall_iff, true_and, Fin.cons_succ, update_cons_succ]
    · dsimp [pureLeaf]
      rw [Fin.tail_cons, pureLeaf_pureCandidates1,
        ih (p + 1) (fun u => A (Fin.cons true u)) (fun u => f (Fin.cons true u)) w]
      have hw : weight (Fin.cons true w) + p = weight w + (p + 1) := by
        have h := weight_succ (Fin.cons true w)
        simp at h
        omega
      have hpar : ((weight w + p) % 2 = 0) ↔ ((weight w + (p + 1)) % 2 = 1) := by
        omega
      ext y
      simp only [mem_filter, hw, Fin.forall_fin_succ, Fin.cons_zero, true_imp_iff,
        Fin.cons_succ, update_cons_zero, update_cons_succ, hpar]
      tauto

/-- Sum of expected inverse `pureLeaf` cardinalities across all `x : Fin k → Bool`. -/
noncomputable def pureInvLeafSum {k M : ℕ} (R : Fin M → Fin M → Prop) (p : ℕ)
    (A : (Fin k → Bool) → Finset (Fin M)) : ℝ :=
  ∑ x : Fin k → Bool,
    pureAvg R p A (fun f => 1 / ((pureLeaf R p A f x).card : ℝ))

lemma pureInvLeafSum_zero {M : ℕ} (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) (p : ℕ)
    (A : (Fin 0 → Bool) → Finset (Fin M)) (hA : HasAnchor R a₀ b₀ p A) :
    pureInvLeafSum R p A = 1 / ((A (fun _ => false)).card : ℝ) := by
  dsimp [pureInvLeafSum]
  have huniv : (univ : Finset (Fin 0 → Bool)) = {fun _ => false} := by
    ext x
    simp only [mem_univ, mem_singleton]
    exact iff_of_true trivial (Subsingleton.elim x _)
  rw [huniv, sum_singleton]
  exact pureAvg_pureLeaf_all_false R a₀ b₀ p A hA (fun S => 1 / (S.card : ℝ))

lemma pureInvLeafSum_succ {k M : ℕ} (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) (p : ℕ)
    (A : (Fin (k + 1) → Bool) → Finset (Fin M)) (hA : HasAnchor R a₀ b₀ p A) :
    pureInvLeafSum R p A =
      pureInvLeafSum R p (fun u => A (Fin.cons false u)) +
        pureAvg R p (fun u => A (Fin.cons false u))
          (fun f₀ => pureInvLeafSum R (p + 1) (pureCandidates1 R p A f₀)) := by
  dsimp [pureInvLeafSum]
  rw [sum_bool_succ]
  have h0 : ∑ w : Fin k → Bool,
      pureAvg R p A (fun f => 1 / ((pureLeaf R p A f (Fin.cons false w)).card : ℝ)) =
      ∑ w : Fin k → Bool,
        pureAvg R p (fun u => A (Fin.cons false u))
          (fun f₀ => 1 / ((pureLeaf R p (fun u => A (Fin.cons false u)) f₀ w).card : ℝ)) := by
    apply sum_congr rfl
    intro w _
    exact pureAvg_pureLeaf_cons_false R a₀ b₀ p A hA w (fun S => 1 / (S.card : ℝ))
  have h1 : ∑ w : Fin k → Bool,
      pureAvg R p A (fun f => 1 / ((pureLeaf R p A f (Fin.cons true w)).card : ℝ)) =
      pureAvg R p (fun u => A (Fin.cons false u))
        (fun f₀ => ∑ w : Fin k → Bool,
          pureAvg R (p + 1) (pureCandidates1 R p A f₀)
            (fun f₁ => 1 / ((pureLeaf R (p + 1) (pureCandidates1 R p A f₀) f₁ w).card : ℝ))) := by
    rw [pureAvg_sum]
    apply sum_congr rfl
    intro w _
    exact pureAvg_pureLeaf_cons_true R p A w (fun S => 1 / (S.card : ℝ))
  rw [h0, h1]

lemma pureAvg_const_mul {k M : ℕ} (R : Fin M → Fin M → Prop) :
    ∀ (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M)) (c : ℝ)
      (Φ : ((Fin k → Bool) → Fin M) → ℝ),
      pureAvg R p A (fun f => c * Φ f) = c * pureAvg R p A Φ := by
  induction k with
  | zero =>
    intro p A c Φ
    dsimp [pureAvg]
    rw [← mul_sum, mul_div_assoc]
  | succ k ih =>
    intro p A c Φ
    dsimp [pureAvg]
    have h1 : (fun f₀ => pureAvg R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ => c * Φ (glueFun f₀ f₁))) =
        (fun f₀ => c * pureAvg R (p + 1) (pureCandidates1 R p A f₀) (fun f₁ => Φ (glueFun f₀ f₁))) := by
      funext f₀
      exact ih (p + 1) _ c _
    rw [h1]
    exact ih p _ c _

/-- Reduction of `IsBipartiteEmbedding R 0 (fun _ => univ)` to
`((2 ^ n : ℕ) : ℝ) * pureInvLeafSum R 0 A < 1` under `HasAnchor R a₀ b₀ 0 A`. -/
lemma exists_bipartite_embedding_of_pureInvLeafSum_lt {n M : ℕ}
    (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M)
    (A : (Fin n → Bool) → Finset (Fin M))
    (hA : HasAnchor R a₀ b₀ 0 A)
    (hlt : ((2 ^ n : ℕ) : ℝ) * pureInvLeafSum R 0 A < 1) :
    ∃ f : (Fin n → Bool) → Fin M, IsBipartiteEmbedding R 0 (fun _ => univ) f := by
  apply exists_bipartite_embedding_of_pureAvg_sum_inv_pureLeaf_lt_one R a₀ b₀ A hA
  dsimp [pureInvLeafSum] at hlt
  rw [mul_sum] at hlt
  have heq : ∑ x : Fin n → Bool,
      pureAvg R 0 A (fun f => ((2 ^ n : ℕ) : ℝ) / ((pureLeaf R 0 A f x).card : ℝ)) =
      ∑ x : Fin n → Bool,
        ((2 ^ n : ℕ) : ℝ) * pureAvg R 0 A (fun f => 1 / ((pureLeaf R 0 A f x).card : ℝ)) := by
    apply sum_congr rfl
    intro x _
    have hdiv : (fun f => ((2 ^ n : ℕ) : ℝ) / ((pureLeaf R 0 A f x).card : ℝ)) =
        (fun f => ((2 ^ n : ℕ) : ℝ) * (1 / ((pureLeaf R 0 A f x).card : ℝ))) := by
      funext f
      ring
    rw [hdiv, pureAvg_const_mul]
  rw [heq]
  exact hlt

/-- Exact formula for `pureInvLeafSum` at `k = 1` under `HasAnchor`. -/
lemma pureInvLeafSum_one {M : ℕ} (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) (p : ℕ)
    (A : (Fin 1 → Bool) → Finset (Fin M)) (hA : HasAnchor R a₀ b₀ p A) :
    pureInvLeafSum R p A =
      1 / ((A (fun _ => false)).card : ℝ) +
        (∑ v₀ ∈ A (fun _ => false),
          (1 : ℝ) / (((A (Fin.cons true (fun _ => false))).filter
            (fun y => if p % 2 = 0 then R v₀ y else R y v₀)).card : ℝ)) /
          ((A (fun _ => false)).card : ℝ) := by
  rw [pureInvLeafSum_succ R a₀ b₀ p A hA]
  have hcons0 : Fin.cons false (fun _ : Fin 0 => false) = (fun _ : Fin 1 => false) := by
    ext i
    exact Fin.cases rfl (fun j => j.elim0) i
  have h0 : pureInvLeafSum R p (fun u => A (Fin.cons false u)) =
      1 / ((A (fun _ => false)).card : ℝ) := by
    rw [pureInvLeafSum_zero R a₀ b₀ p (fun u => A (Fin.cons false u))
      (hasAnchor_cons_false R a₀ b₀ p A hA), hcons0]
  have h1 : pureAvg R p (fun u => A (Fin.cons false u))
      (fun f₀ => pureInvLeafSum R (p + 1) (pureCandidates1 R p A f₀)) =
      (∑ v₀ ∈ A (fun _ => false),
        (1 : ℝ) / (((A (Fin.cons true (fun _ => false))).filter
          (fun y => if p % 2 = 0 then R v₀ y else R y v₀)).card : ℝ)) /
        ((A (fun _ => false)).card : ℝ) := by
    have heq : pureAvg R p (fun u => A (Fin.cons false u))
        (fun f₀ => pureInvLeafSum R (p + 1) (pureCandidates1 R p A f₀)) =
        pureAvg R p (fun u => A (Fin.cons false u))
          (fun f₀ => (1 : ℝ) / (((A (Fin.cons true (fun _ => false))).filter
            (fun y => if p % 2 = 0 then R (f₀ (fun _ => false)) y else R y (f₀ (fun _ => false)))).card : ℝ)) := by
      apply le_antisymm
      · apply pureAvg_mono_on_mem R p (fun u => A (Fin.cons false u))
        intro f₀ hf₀
        have hA1 := hasAnchor_pureCandidates1 R a₀ b₀ p A hA f₀ hf₀
        rw [pureInvLeafSum_zero R a₀ b₀ (p + 1) (pureCandidates1 R p A f₀) hA1,
          pureCandidates1_all_false]
      · apply pureAvg_mono_on_mem R p (fun u => A (Fin.cons false u))
        intro f₀ hf₀
        have hA1 := hasAnchor_pureCandidates1 R a₀ b₀ p A hA f₀ hf₀
        rw [pureInvLeafSum_zero R a₀ b₀ (p + 1) (pureCandidates1 R p A f₀) hA1,
          pureCandidates1_all_false]
    rw [heq, pureAvg_eval_all_false R a₀ b₀ p (fun u => A (Fin.cons false u))
      (hasAnchor_cons_false R a₀ b₀ p A hA)
      (fun v₀ => (1 : ℝ) / (((A (Fin.cons true (fun _ => false))).filter
        (fun y => if p % 2 = 0 then R v₀ y else R y v₀)).card : ℝ)), hcons0]
  rw [h0, h1]

/-- Multi-neighbor ($r$-tuple) degree-cancellation identity: applying `sum_filter_div_deg_le`
to the product relation `∀ i : ι, x i = true → R a (Q i)` on `X` and `Fintype.piFinset (fun _ => Y)`
bounds the sum of inverse common-neighborhood sizes `1 / |{y ∈ X : ∀ i, x i = true → R y (Q i)}|`
over `a ∈ X` and `Q ∈ (Y ∩ N_R(a))^ι` by `|Y|^|ι|`. -/
lemma sum_tuple_filter_div_deg_le {k : ℕ} {α β : Type*} [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R]
    (X : Finset α) (Y : Finset β) (x : Fin k → Bool) :
    ∑ a ∈ X,
      ∑ Q ∈ (Fintype.piFinset (fun _ : Fin k => Y)).filter
        (fun Q : Fin k → β => ∀ i : Fin k, x i = true → R a (Q i)),
        (1 : ℝ) / ((X.filter (fun y => ∀ i : Fin k, x i = true → R y (Q i))).card : ℝ) ≤
      ((Y.card : ℝ) ^ k) := by
  let B := Fintype.piFinset (fun _ : Fin k => Y)
  have h1 := sum_filter_div_deg_le
    (fun (a : α) (Q : Fin k → β) => ∀ i : Fin k, x i = true → R a (Q i))
    X B (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
  have hB : ∑ _Q ∈ B, (1 : ℝ) = ((Y.card : ℝ) ^ k) := by
    simp [B, Fintype.card_piFinset]
  linarith

/-- Exact weight-$w(x)$ multi-neighbor degree-cancellation identity: indexing tuples by
`{i : Fin k // x i = true}` gives the sharp upper bound `(Y.card : ℝ) ^ (weight x)`. -/
lemma sum_subtype_tuple_filter_div_deg_le {k : ℕ} {α β : Type*} [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R]
    (X : Finset α) (Y : Finset β) (x : Fin k → Bool) :
    ∑ a ∈ X,
      ∑ Q ∈ (Fintype.piFinset (fun _ : {i : Fin k // x i = true} => Y)).filter
        (fun Q : {i : Fin k // x i = true} → β => ∀ i, R a (Q i)),
        (1 : ℝ) / ((X.filter (fun y => ∀ i, R y (Q i))).card : ℝ) ≤
      ((Y.card : ℝ) ^ (weight x)) := by
  let B := Fintype.piFinset (fun _ : {i : Fin k // x i = true} => Y)
  have h1 := sum_filter_div_deg_le
    (fun (a : α) (Q : {i : Fin k // x i = true} → β) => ∀ i, R a (Q i))
    X B (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
  have hcard : Fintype.card {i : Fin k // x i = true} = weight x := by
    dsimp [weight]
    exact Fintype.card_of_subtype (univ.filter (fun i : Fin k => x i = true)) (by simp)
  have hB : ∑ _Q ∈ B, (1 : ℝ) = ((Y.card : ℝ) ^ (weight x)) := by
    simp [B, Fintype.card_piFinset, hcard]
  linarith

lemma filter_forall_true_eq_filter_subtype {k : ℕ} {α : Type*}
    (X : Finset α) (x : Fin k → Bool) (P : Fin k → α → Prop) [∀ i, DecidablePred (P i)] :
    X.filter (fun y => ∀ i : Fin k, x i = true → P i y) =
      X.filter (fun y => ∀ i : {i : Fin k // x i = true}, P i.1 y) := by
  ext y
  simp only [mem_filter, Subtype.forall]

lemma pureLeaf_eq_filter_subtype {k M : ℕ} (R : Fin M → Fin M → Prop) [DecidableRel R]
    (p : ℕ) (A : (Fin k → Bool) → Finset (Fin M))
    (f : (Fin k → Bool) → Fin M) (x : Fin k → Bool) :
    pureLeaf R p A f x =
      (A x).filter (fun y => ∀ i : {i : Fin k // x i = true},
        if (weight x + p) % 2 = 1 then
          R (f (Function.update x i.1 false)) y
        else
          R y (f (Function.update x i.1 false))) := by
  rw [pureLeaf_eq_filter, filter_forall_true_eq_filter_subtype]

/-- Direct corollary of `sum_subtype_tuple_filter_div_deg_le` for the exact `pureLeaf` filter
at vertex `x : Fin k → Bool` with parity `p`. -/
lemma sum_inv_pureLeaf_subtype_tuple_le {k M : ℕ} (R : Fin M → Fin M → Prop) [DecidableRel R]
    (p : ℕ) (X Y : Finset (Fin M)) (x : Fin k → Bool) :
    ∑ a ∈ X,
      ∑ Q ∈ (Fintype.piFinset (fun _ : {i : Fin k // x i = true} => Y)).filter
        (fun Q : {i : Fin k // x i = true} → Fin M => ∀ i,
          if (weight x + p) % 2 = 1 then R (Q i) a else R a (Q i)),
        (1 : ℝ) / ((X.filter (fun y => ∀ i : {i : Fin k // x i = true},
          if (weight x + p) % 2 = 1 then R (Q i) y else R y (Q i))).card : ℝ) ≤
      ((Y.card : ℝ) ^ (weight x)) := by
  exact sum_subtype_tuple_filter_div_deg_le
    (fun a b => if (weight x + p) % 2 = 1 then R b a else R a b) X Y x

/-- Master reduction of `diagonalGraphRamsey (hypercube n) ≤ M + M` to the existence of
an edge-anchored family `A` with `((2 ^ n : ℕ) : ℝ) * pureInvLeafSum R 0 A < 1` for every
bipartite graph `R` on `Fin M` of density at least `1 / 2`. -/
lemma diagonalGraphRamsey_hypercube_le_of_pureInvLeafSum {n M : ℕ}
    (h_pure : ∀ (R : Fin M → Fin M → Prop),
      2 * (univ.filter (fun p : Fin M × Fin M => R p.1 p.2)).card ≥ M ^ 2 →
      ∃ (a₀ b₀ : Fin M) (A : (Fin n → Bool) → Finset (Fin M)),
        HasAnchor R a₀ b₀ 0 A ∧ ((2 ^ n : ℕ) : ℝ) * pureInvLeafSum R 0 A < 1) :
    diagonalGraphRamsey (hypercube n) ≤ M + M := by
  apply diagonalGraphRamsey_hypercube_le_of_bipartite
  intro R hR
  obtain ⟨a₀, b₀, A, hA, hlt⟩ := h_pure R hR
  obtain ⟨f, hf⟩ := exists_bipartite_embedding_of_pureInvLeafSum_lt R a₀ b₀ A hA hlt
  refine ⟨f, ?_, ?_⟩
  · intro u v hpar hfeq
    apply hf.2.1 u v
    · simpa using hpar
    · exact hfeq
  · intro u v hadj hpar
    apply hf.2.2 u v hadj
    simpa using hpar

/-- Parity-bipartite candidate family `bipFamily k p X Y` assigning `X` to even-parity vertices
and `Y` to odd-parity vertices. -/
noncomputable def bipFamily {M : ℕ} (k p : ℕ) (X Y : Finset (Fin M)) (x : Fin k → Bool) : Finset (Fin M) :=
  if (weight x + p) % 2 = 0 then X else Y

lemma hasAnchor_bipFamily {M : ℕ} (k : ℕ) (R : Fin M → Fin M → Prop) (a₀ b₀ : Fin M) (p : ℕ)
    (X Y : Finset (Fin M))
    (ha₀ : a₀ ∈ X) (hX : ∀ a ∈ X, R a b₀)
    (hb₀ : b₀ ∈ Y) (hY : ∀ b ∈ Y, R a₀ b) :
    HasAnchor R a₀ b₀ p (bipFamily k p X Y) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [bipFamily, hx, ↓reduceIte]
    exact ⟨ha₀, hX⟩
  · intro x hx
    simp only [bipFamily, hx, ↓reduceIte]
    exact ⟨hb₀, hY⟩

/-- Canonical edge-anchored candidate family `anchorFamily k R a₀ b₀ p` associated to an edge `R a₀ b₀`. -/
noncomputable def anchorFamily {M : ℕ} (k : ℕ) (R : Fin M → Fin M → Prop) [DecidableRel R]
    (a₀ b₀ : Fin M) (p : ℕ) (x : Fin k → Bool) : Finset (Fin M) :=
  bipFamily k p (univ.filter (fun a => R a b₀)) (univ.filter (fun b => R a₀ b)) x

lemma hasAnchor_anchorFamily {M : ℕ} (k : ℕ) (R : Fin M → Fin M → Prop) [DecidableRel R]
    (a₀ b₀ : Fin M) (p : ℕ) (h_edge : R a₀ b₀) :
    HasAnchor R a₀ b₀ p (anchorFamily k R a₀ b₀ p) := by
  apply hasAnchor_bipFamily k R a₀ b₀ p
  · simp [h_edge]
  · intro a ha; exact (mem_filter.mp ha).2
  · simp [h_edge]
  · intro b hb; exact (mem_filter.mp hb).2

end Erdos181
