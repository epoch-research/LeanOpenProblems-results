import Submission.Lovasz

/-!
# Endpoint Multiplicity, Maximizer Expansion, and Path-Closing Decomposition
-/

open SimpleGraph

namespace Erdos184

variable {V : Type*}

/-- The concrete endpoint vertex of a path-end `p : Fin t × Bool` in a path decomposition `L`. -/
def endVertex {G : SimpleGraph V} {t : ℕ} {L : Fin t → List V}
    (hL : IsPathDecomp G L) (p : Fin t × Bool) : V :=
  if p.2 then (L p.1).getLast (hL.ne_nil p.1) else (L p.1).head (hL.ne_nil p.1)

lemma endVert_eq_some_endVertex {G : SimpleGraph V} {t : ℕ} {L : Fin t → List V}
    (hL : IsPathDecomp G L) (p : Fin t × Bool) :
    endVert L p = some (endVertex hL p) := by
  unfold endVert endVertex
  cases p.2
  · simp [List.head?_eq_some_head (hL.ne_nil p.1)]
  · simp [List.getLast?_eq_some_getLast (hL.ne_nil p.1)]

lemma endVert_eq_some_iff {G : SimpleGraph V} {t : ℕ} {L : Fin t → List V}
    (hL : IsPathDecomp G L) (p : Fin t × Bool) (w : V) :
    endVert L p = some w ↔ endVertex hL p = w := by
  rw [endVert_eq_some_endVertex hL p, Option.some.injEq]

lemma mem_list_of_endVert_eq_some {G : SimpleGraph V} {t : ℕ} {L : Fin t → List V}
    (hL : IsPathDecomp G L) {p : Fin t × Bool} {w : V} (hp : endVert L p = some w) :
    w ∈ L p.1 := by
  rw [endVert_eq_some_iff hL] at hp
  subst hp
  unfold endVertex
  cases p.2
  · simp [List.head_mem (hL.ne_nil p.1)]
  · simp [List.getLast_mem (hL.ne_nil p.1)]

open scoped Classical in
lemma degree_pos_of_mem_path {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {t : ℕ} {L : Fin t → List V}
    (hL : IsPathDecomp G L) {k : Fin t} {w : V} (hw : w ∈ L k) :
    0 < G.degree w := by
  rw [degree_pos_iff_exists_adj]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hlen := hL.hlen k
  have hchain := List.isChain_iff_getElem.mp (hL.isChain k)
  by_cases hi1 : i + 1 < (L k).length
  · exact ⟨(L k)[i + 1], hchain i hi1⟩
  · have h1 : i - 1 + 1 = i := by omega
    have hadj := (hchain (i - 1) (by omega)).symm
    simp only [h1] at hadj
    exact ⟨(L k)[i - 1], hadj⟩

open scoped Classical in
lemma endWeight_le_card_filter_endVert [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} {L : Fin t → List V} (hvalid : HasValidEnds G L) (w : V) :
    endWeight (G.degree w) ≤
      (Finset.univ.filter (fun p : Fin t × Bool ↦ endVert L p = some w)).card := by
  unfold endWeight
  split_ifs with h0 hodd
  · exact Nat.zero_le _
  · obtain ⟨p, hp⟩ := hvalid.1 w hodd
    have hp_mem : p ∈ Finset.univ.filter (fun p : Fin t × Bool ↦ endVert L p = some w) := by
      simp [hp]
    exact Finset.card_pos.mpr ⟨p, hp_mem⟩
  · have hpos : 0 < G.degree w := Nat.pos_of_ne_zero h0
    have heven : G.degree w % 2 = 0 := by omega
    obtain ⟨p₁, p₂, hne, hp₁, hp₂⟩ := hvalid.2 w heven hpos
    have hsub : ({p₁, p₂} : Finset (Fin t × Bool)) ⊆
        Finset.univ.filter (fun p : Fin t × Bool ↦ endVert L p = some w) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [hp₁, hp₂]
    have hcard2 : ({p₁, p₂} : Finset (Fin t × Bool)).card = 2 := Finset.card_pair hne
    linarith [Finset.card_le_card hsub]

open scoped Classical in
lemma sum_card_filter_endVert [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : ℕ} {L : Fin t → List V} (hL : IsPathDecomp G L) :
    (∑ w : V, (Finset.univ.filter (fun p : Fin t × Bool ↦ endVert L p = some w)).card) =
      2 * t := by
  have hrew : ∀ w : V,
      Finset.univ.filter (fun p : Fin t × Bool ↦ endVert L p = some w) =
        Finset.univ.filter (fun p : Fin t × Bool ↦ endVertex hL p = w) := by
    intro w
    ext p
    simp [endVert_eq_some_iff hL]
  simp_rw [hrew]
  have hsum := Finset.card_eq_sum_card_image (f := endVertex hL)
    (s := (Finset.univ : Finset (Fin t × Bool)))
  have hsub : Finset.image (endVertex hL) Finset.univ ⊆ (Finset.univ : Finset V) :=
    Finset.subset_univ _
  have hsum_univ :
      (∑ w : V, (Finset.univ.filter (fun p : Fin t × Bool ↦ endVertex hL p = w)).card) =
        ∑ w ∈ Finset.image (endVertex hL) Finset.univ,
          (Finset.univ.filter (fun p : Fin t × Bool ↦ endVertex hL p = w)).card := by
    refine (Finset.sum_subset hsub ?_).symm
    intro w _ hw_not
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp rfl
    exact hw_not (Finset.mem_image_of_mem _ hp)
  rw [hsum_univ, ← hsum, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    mul_comm]

open scoped Classical in
lemma card_filter_endVert_eq_endWeight [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} {L : Fin t → List V}
    (hL : IsPathDecomp G L) (hvalid : HasValidEnds G L)
    (ht : 2 * t ≤ ∑ v : V, endWeight (G.degree v)) (w : V) :
    (Finset.univ.filter (fun p : Fin t × Bool ↦ endVert L p = some w)).card =
      endWeight (G.degree w) := by
  have hsum_eq :
      ∑ v : V, endWeight (G.degree v) =
        ∑ v : V, (Finset.univ.filter (fun p : Fin t × Bool ↦ endVert L p = some v)).card := by
    have hle : ∑ v : V, endWeight (G.degree v) ≤
        ∑ v : V, (Finset.univ.filter (fun p : Fin t × Bool ↦ endVert L p = some v)).card :=
      Finset.sum_le_sum (fun v _ ↦ endWeight_le_card_filter_endVert hvalid v)
    have hcard := sum_card_filter_endVert hL
    omega
  have heq := (Finset.sum_eq_sum_iff_of_le
    (fun v _ ↦ endWeight_le_card_filter_endVert hvalid v)).mp hsum_eq
  exact (heq w (Finset.mem_univ w)).symm

open scoped Classical in
/-- Strengthened path decomposition theorem for even graphs: every vertex `w` is the endpoint
of at most `2` path-ends (`endWeight (G.degree w) ≤ 2`), and isolated vertices are endpoints of `0`
paths. -/
theorem exists_isPathDecomp_and_card_endVert_le_two_of_even [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : ∀ v : V, Even (G.degree v))
    (S : Finset V) (hS : ∀ v : V, v ∉ S → G.degree v = 0) :
    ∃ (t : ℕ) (L : Fin t → List V),
      t ≤ S.card ∧
      IsPathDecomp G L ∧
      (∀ w : V, (Finset.univ.filter (fun p : Fin t × Bool ↦ endVert L p = some w)).card =
        endWeight (G.degree w)) ∧
      (∀ w : V, (Finset.univ.filter (fun p : Fin t × Bool ↦ endVert L p = some w)).card ≤ 2) := by
  by_cases hne : (Finset.univ : Finset V).Nonempty
  · obtain ⟨x₀, _⟩ := hne
    have hxy : ∀ v : V, G.degree v % 2 = 1 → v = x₀ ∨ v = x₀ := by
      intro v hv_odd
      obtain ⟨k, hk⟩ := heven v
      omega
    obtain ⟨t, L, hL, hvalid, ht⟩ :=
      exists_isPathDecomp_of_almost_even_aux G.edgeFinset.card G rfl x₀ x₀ hxy
    have hsum_le : ∑ v : V, endWeight (G.degree v) ≤ 2 * S.card := by
      have hsub : ∑ v : V, endWeight (G.degree v) = ∑ v ∈ S, endWeight (G.degree v) := by
        refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
        intro v _ hvS
        rw [hS v hvS, endWeight_zero]
      rw [hsub]
      calc ∑ v ∈ S, endWeight (G.degree v)
        _ ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum (fun v _ ↦ endWeight_le_two (G.degree v))
        _ = 2 * S.card := by simp [mul_comm]
    have hcard_eq : ∀ w : V,
        (Finset.univ.filter (fun p : Fin t × Bool ↦ endVert L p = some w)).card =
          endWeight (G.degree w) :=
      card_filter_endVert_eq_endWeight hL hvalid ht
    refine ⟨t, L, by omega, hL, hcard_eq, fun w ↦ ?_⟩
    rw [hcard_eq w]
    exact endWeight_le_two (G.degree w)
  · have huniv : (Finset.univ : Finset V) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨0, Fin.elim0, Nat.zero_le _, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro k; exact k.elim0
    · intro k; exact k.elim0
    · intro e
      induction e using Sym2.ind with
      | _ u _ =>
        have : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
        rw [huniv] at this
        exact absurd this (Finset.notMem_empty u)
    · intro k₁; exact k₁.elim0
    · intro w
      have : w ∈ (Finset.univ : Finset V) := Finset.mem_univ w
      rw [huniv] at this
      exact absurd this (Finset.notMem_empty w)
    · intro w
      have : w ∈ (Finset.univ : Finset V) := Finset.mem_univ w
      rw [huniv] at this
      exact absurd this (Finset.notMem_empty w)

open scoped Classical in
/-- Strengthened Lovász decomposition into an acyclic subgraph `F ≤ G` and at most `S.card`
edge-disjoint simple paths in `G \ F` such that every vertex is an endpoint of at most `2`
path-ends and every vertex of every path lies in `S`. -/
theorem exists_isAcyclic_and_isPathDecomp_sdiff_le_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (hS : ∀ v : V, v ∉ S → G.degree v = 0) :
    ∃ (F : SimpleGraph V) (t : ℕ) (L : Fin t → List V),
      F ≤ G ∧
      F.IsAcyclic ∧
      t ≤ S.card ∧
      IsPathDecomp (G \ F) L ∧
      (∀ k : Fin t, ∀ v ∈ L k, v ∈ S) ∧
      (∀ w : V, (Finset.univ.filter (fun p : Fin t × Bool ↦ endVert L p = some w)).card ≤ 2) := by
  obtain ⟨F, hFG, hF_acyc, heven⟩ := exists_isAcyclic_le_and_even_sdiff G
  have hS' : ∀ v : V, v ∉ S → (G \ F).degree v = 0 := by
    intro v hvS
    have hdeg := degree_sdiff_add_degree hFG v
    have hG0 := hS v hvS
    omega
  obtain ⟨t, L, ht, hL, _, hle2⟩ :=
    exists_isPathDecomp_and_card_endVert_le_two_of_even (G \ F) heven S hS'
  refine ⟨F, t, L, hFG, hF_acyc, ht, hL, ?_, hle2⟩
  intro k v hv
  by_contra hvS
  have hpos := degree_pos_of_mem_path hL hv
  have hzero := hS' v hvS
  omega

/- Pure-`ℕ` Polynomial Inequalities for Density Maximizers -/

lemma mul_pow_three_le_mul_pow_two_of_two_mul_le {x k : ℕ} (h : 2 * x ≤ k) :
    16 * x ^ 3 ≤ 9 * k * x ^ 2 := by
  nlinarith [sq_nonneg x]

lemma sub_pow_three_le_mul_sub_pow_two (x k : ℕ) :
    (k - x) ^ 3 ≤ k * (k - x) ^ 2 := by
  have h : k - x ≤ k := Nat.sub_le k x
  nlinarith [sq_nonneg (k - x)]

lemma mul_le_mul_of_pow_two_mul_pow_three_le {a m x k : ℕ} (hx : 2 * x ≤ k)
    (h : 4 * a ^ 2 * k ^ 3 ≤ 4 * m ^ 2 * x ^ 3) :
    4 * a * k ≤ 3 * m * x := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have h16 : 16 * a ^ 2 * k ^ 3 ≤ 9 * m ^ 2 * k * x ^ 2 := by
      calc 16 * a ^ 2 * k ^ 3
        _ = 4 * (4 * a ^ 2 * k ^ 3) := by ring
        _ ≤ 4 * (4 * m ^ 2 * x ^ 3) := Nat.mul_le_mul_left 4 h
        _ = m ^ 2 * (16 * x ^ 3) := by ring
        _ ≤ m ^ 2 * (9 * k * x ^ 2) := Nat.mul_le_mul_left (m ^ 2)
            (mul_pow_three_le_mul_pow_two_of_two_mul_le hx)
        _ = 9 * m ^ 2 * k * x ^ 2 := by ring
    have hsq : k * (4 * a * k) ^ 2 ≤ k * (3 * m * x) ^ 2 := by
      calc k * (4 * a * k) ^ 2
        _ = 16 * a ^ 2 * k ^ 3 := by ring
        _ ≤ 9 * m ^ 2 * k * x ^ 2 := h16
        _ = k * (3 * m * x) ^ 2 := by ring
    have hle_sq : (4 * a * k) ^ 2 ≤ (3 * m * x) ^ 2 :=
      Nat.le_of_mul_le_mul_left hsq (Nat.pos_of_ne_zero hk0)
    exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hle_sq

lemma mul_le_mul_sub_of_pow_two_mul_pow_three_le {b m x k : ℕ}
    (h : 4 * b ^ 2 * k ^ 3 ≤ 4 * m ^ 2 * (k - x) ^ 3) :
    b * k ≤ m * (k - x) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have h4 : 4 * k * (b * k) ^ 2 ≤ 4 * k * (m * (k - x)) ^ 2 := by
      calc 4 * k * (b * k) ^ 2
        _ = 4 * b ^ 2 * k ^ 3 := by ring
        _ ≤ 4 * m ^ 2 * (k - x) ^ 3 := h
        _ ≤ 4 * m ^ 2 * (k * (k - x) ^ 2) :=
          Nat.mul_le_mul_left (4 * m ^ 2) (sub_pow_three_le_mul_sub_pow_two x k)
        _ = 4 * k * (m * (k - x)) ^ 2 := by ring
    have hle_sq : (b * k) ^ 2 ≤ (m * (k - x)) ^ 2 :=
      Nat.le_of_mul_le_mul_left h4 (by positivity)
    exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hle_sq

/-Walk and Cycle Edge Characterization for Internally Disjoint Path Closing -/

lemma mem_edges_iff_isConsecPair_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (e : Sym2 V) :
    e ∈ p.edges ↔ IsConsecPair p.support e := by
  induction p with
  | nil =>
    simp only [Walk.edges_nil, List.not_mem_nil, Walk.support_nil, IsConsecPair,
      List.length_singleton, false_iff, not_exists]
    intro j hj
    omega
  | @cons u w v hab q ih =>
    have hq_pos : 0 < q.support.length := List.length_pos_iff.mpr (Walk.support_ne_nil q)
    have h0 : q.support[0]'hq_pos = w := by
      rw [← List.head_eq_getElem (Walk.support_ne_nil q), Walk.head_support]
    simp only [Walk.edges_cons, List.mem_cons, ih, Walk.support_cons]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by simp, by simp [h0]⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => exact Or.inl (by simp [h0])
      | succ j' =>
        simp only [List.length_cons] at hj
        exact Or.inr ⟨j', by omega, rfl⟩

lemma mem_edges_walkOfChain_iff {G : SimpleGraph V}
    (l : List V) (hl : l ≠ []) (hchain : l.IsChain (fun a b ↦ G.Adj a b)) (e : Sym2 V) :
    e ∈ (walkOfChain l hl hchain).1.edges ↔ IsConsecPair l e := by
  rw [mem_edges_iff_isConsecPair_support, (walkOfChain l hl hchain).2]

lemma isConsecPair_append_iff {l₁ l₂ : List V} (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) (e : Sym2 V) :
    IsConsecPair (l₁ ++ l₂) e ↔
      IsConsecPair l₁ e ∨ IsConsecPair l₂ e ∨ e = s(l₁.getLast hl₁, l₂.head hl₂) := by
  have hl₁_pos : 0 < l₁.length := List.length_pos_iff.mpr hl₁
  have hl₂_pos : 0 < l₂.length := List.length_pos_iff.mpr hl₂
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.length_append] at hj
    rcases lt_trichotomy (j + 1) l₁.length with hlt | heq | hgt
    · left
      refine ⟨j, hlt, ?_⟩
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    · right; right
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hlast : l₁[j]'(by omega) = l₁.getLast hl₁ := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      have hhead : l₂[j + 1 - l₁.length]'(by omega) = l₂.head hl₂ := by
        rw [List.head_eq_getElem]
        congr 1
        omega
      rw [hlast, hhead]
    · right; left
      refine ⟨j - l₁.length, by omega, ?_⟩
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have h1 : j + 1 - l₁.length = j - l₁.length + 1 := by omega
      simp only [h1]
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl)
    · refine ⟨j, by rw [List.length_append]; omega, ?_⟩
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    · refine ⟨l₁.length + j, by rw [List.length_append]; omega, ?_⟩
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have h1 : l₁.length + j - l₁.length = j := by omega
      have h2 : l₁.length + j + 1 - l₁.length = j + 1 := by omega
      simp only [h1, h2]
    · refine ⟨l₁.length - 1, by rw [List.length_append]; omega, ?_⟩
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hlast : l₁[l₁.length - 1]'(by omega) = l₁.getLast hl₁ := by
        rw [List.getLast_eq_getElem]
      have h1 : l₁.length - 1 + 1 - l₁.length = 0 := by omega
      simp only [hlast, h1, List.head_eq_getElem]

lemma exists_isCycle_of_append_disjoint {G : SimpleGraph V} {l₁ l₂ : List V}
    (hlen₁ : 2 ≤ l₁.length) (hlen₂ : 1 ≤ l₂.length)
    (hch₁ : l₁.IsChain (fun a b ↦ G.Adj a b)) (hch₂ : l₂.IsChain (fun a b ↦ G.Adj a b))
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hdisj : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y)
    (hadj₁ : G.Adj (l₁.getLast (List.ne_nil_of_length_pos (by omega)))
      (l₂.head (List.ne_nil_of_length_pos (by omega))))
    (hadj₂ : G.Adj (l₁.head (List.ne_nil_of_length_pos (by omega)))
      (l₂.getLast (List.ne_nil_of_length_pos (by omega)))) :
    let hl₁ := List.ne_nil_of_length_pos (by omega : 0 < l₁.length)
    let hl₂ := List.ne_nil_of_length_pos (by omega : 0 < l₂.length)
    ∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧
      ∀ e : Sym2 V, e ∈ c.toSubgraph.spanningCoe.edgeSet ↔
        IsConsecPair l₁ e ∨ IsConsecPair l₂ e ∨
          e = s(l₁.getLast hl₁, l₂.head hl₂) ∨ e = s(l₁.head hl₁, l₂.getLast hl₂) := by
  intro hl₁ hl₂
  let l := l₁ ++ l₂
  have hl : l ≠ [] := List.append_ne_nil_of_left_ne_nil hl₁ l₂
  have hchain : l.IsChain (fun a b ↦ G.Adj a b) := by
    refine List.IsChain.append hch₁ hch₂ (fun x hx y hy ↦ ?_)
    rw [Option.mem_def, List.getLast?_eq_some_getLast hl₁, Option.some.injEq] at hx
    rw [Option.mem_def, List.head?_eq_some_head hl₂, Option.some.injEq] at hy
    subst hx hy
    exact hadj₁
  have hnodup : l.Nodup := List.nodup_append.mpr ⟨hnd₁, hnd₂, hdisj⟩
  have hlen : 3 ≤ l.length := by rw [List.length_append]; omega
  have hhead : l.head hl = l₁.head hl₁ := List.head_append_of_ne_nil hl₁
  have hlast : l.getLast hl = l₂.getLast hl₂ := by
    simp only [l, List.getLast_eq_getElem, List.length_append]
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega
  have hadj : G.Adj (l.head hl) (l.getLast hl) := by rwa [hhead, hlast]
  let p := (walkOfChain l hl hchain).1
  have hp_path : p.IsPath := isPath_walkOfChain hl hchain hnodup
  have hplen : p.length + 1 = l.length := length_walkOfChain hl hchain
  let c : G.Walk (l.head hl) (l.head hl) := Walk.cons hadj p.reverse
  have hc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨by simp [c, hp_path.reverse], ?_⟩
    simp only [c, Walk.length_cons, Walk.length_reverse]
    omega
  refine ⟨l.head hl, c, hc, fun e ↦ ?_⟩
  rw [Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph]
  simp only [c, Walk.edges_cons, Walk.edges_reverse, List.mem_cons, List.mem_reverse]
  rw [mem_edges_walkOfChain_iff l hl hchain e, isConsecPair_append_iff hl₁ hl₂ e, hhead, hlast]
  tauto

/- Acyclic Support Bound and Residual BFS Path-Finding -/

open scoped Classical in
lemma IsAcyclic.card_edgeFinset_le_card_support [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (S : Finset V)
    (hS : ∀ v : V, v ∉ S → G.degree v = 0) :
    G.edgeFinset.card ≤ S.card := by
  suffices ∀ n (G : SimpleGraph V) (S : Finset V), S.card = n →
      G.IsAcyclic → (∀ v : V, v ∉ S → G.degree v = 0) → G.edgeFinset.card ≤ n from
    this S.card G S rfl hG hS
  intro n
  induction n with
  | zero =>
    intro G S hcard _ hS
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp hcard
    have hbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro hadj
      have hpos : 0 < G.degree u := by
        rw [degree_pos_iff_exists_adj]
        exact ⟨v, hadj⟩
      have hzero : G.degree u = 0 := hS u (by simp [hS_empty])
      omega
    subst hbot
    simp
  | succ n ih =>
    intro G S hcard hG hS
    by_cases hbot : G = ⊥
    · have h0 : G.edgeFinset = ∅ := by ext e; simp [hbot]
      rw [h0]
      simp
    · obtain ⟨u, hu_deg⟩ := IsAcyclic.exists_degree_eq_one_of_ne_bot hG hbot
      have huS : u ∈ S := by
        by_contra huS
        have := hS u huS
        omega
      have hpos : 0 < G.degree u := by omega
      obtain ⟨v₀, hadj⟩ := (degree_pos_iff_exists_adj (G := G) (v := u)).mp hpos
      have hcard_edge := card_edgeFinset_sdiff_singleton hadj
      have hdeg_u := degree_sdiff_singleton_left hadj
      have hG'_acyc : (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).IsAcyclic :=
        hG.anti sdiff_le
      have hS' : ∀ v : V, v ∉ S.erase u →
          (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v = 0 := by
        intro v hv
        by_cases hvu : v = u
        · subst hvu; omega
        · have hvS : v ∉ S := fun hmem ↦ hv (Finset.mem_erase.mpr ⟨hvu, hmem⟩)
          have h0 := hS v hvS
          have hdeg_le : (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v ≤ G.degree v :=
            SimpleGraph.degree_le_of_le sdiff_le
          omega
      have hcard_erase : (S.erase u).card = n := by
        rw [Finset.card_erase_of_mem huS, hcard]
        rfl
      have hle : (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).edgeFinset.card ≤ n := by
        convert ih (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}) (S.erase u) hcard_erase hG'_acyc
          (fun v hv ↦ by convert hS' v hv)
      omega

open scoped Classical in
lemma exists_decomposition_isAcyclic_of_support [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (S : Finset V)
    (hS : ∀ v : V, v ∉ S → G.degree v = 0) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition G D ∧
      D.card ≤ S.card := by
  obtain ⟨D, hc, hd, hcard⟩ := exists_decomposition_edges G
  exact ⟨D, hc, hd, hcard.trans (IsAcyclic.card_edgeFinset_le_card_support hG S hS)⟩

open scoped Classical in
/-- The `i`-step BFS ball in `H` restricted to `U'` starting from `x`. -/
noncomputable def bfsBall [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (U' : Finset V) (x : V) : ℕ → Finset V
  | 0 => if x ∈ U' then {x} else ∅
  | i + 1 => bfsBall H U' x i ∪ U'.filter (fun y ↦ ∃ z ∈ bfsBall H U' x i, H.Adj z y)

open scoped Classical in
lemma bfsBall_subset [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (U' : Finset V) (x : V) (i : ℕ) :
    bfsBall H U' x i ⊆ U' := by
  induction i with
  | zero =>
    unfold bfsBall
    split_ifs with hx
    · exact Finset.singleton_subset_iff.mpr hx
    · exact Finset.empty_subset U'
  | succ i ih =>
    unfold bfsBall
    exact Finset.union_subset ih (Finset.filter_subset _ _)

open scoped Classical in
lemma bfsBall_mono [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (U' : Finset V) (x : V) (i : ℕ) :
    bfsBall H U' x i ⊆ bfsBall H U' x (i + 1) := by
  intro y hy
  unfold bfsBall
  exact Finset.mem_union_left _ hy

open scoped Classical in
lemma mem_bfsBall_self [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {U' : Finset V} {x : V} (hx : x ∈ U') (i : ℕ) :
    x ∈ bfsBall H U' x i := by
  induction i with
  | zero => simp [bfsBall, hx]
  | succ i ih => exact bfsBall_mono H U' x i ih

lemma mem_support_append_iff {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) (x : V) :
    x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  rw [Walk.mem_support_append_iff]

open scoped Classical in
lemma exists_walk_of_mem_bfsBall [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (U' : Finset V) (x : V) :
    ∀ (i : ℕ) {y : V}, y ∈ bfsBall H U' x i →
      ∃ p : H.Walk x y, p.length ≤ i ∧ ∀ w ∈ p.support, w ∈ U'
  | 0, y, hy => by
    unfold bfsBall at hy
    split_ifs at hy with hx
    · rw [Finset.mem_singleton] at hy
      subst hy
      refine ⟨Walk.nil, le_rfl, ?_⟩
      simp [hx]
    · simp at hy
  | i + 1, y, hy => by
    unfold bfsBall at hy
    rcases Finset.mem_union.mp hy with hy_old | hy_new
    · obtain ⟨p, hlen, hsupp⟩ := exists_walk_of_mem_bfsBall H U' x i hy_old
      exact ⟨p, by omega, hsupp⟩
    · rw [Finset.mem_filter] at hy_new
      obtain ⟨hyU', z, hz, hadj⟩ := hy_new
      obtain ⟨p, hlen, hsupp⟩ := exists_walk_of_mem_bfsBall H U' x i hz
      refine ⟨p.append (Walk.cons hadj Walk.nil), ?_, ?_⟩
      · simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
        omega
      · intro w hw
        rw [Walk.mem_support_append_iff] at hw
        rcases hw with hwp | hwq
        · exact hsupp w hwp
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hwq
          rcases hwq with rfl | rfl
          · exact bfsBall_subset H U' x i hz
          · exact hyU'

open scoped Classical in
lemma bfsBall_step_card [Fintype V] [DecidableEq V] (F_U H : SimpleGraph V)
    (U D : Finset V) (x : V) (B s i : ℕ)
    (hD : ∀ z ∈ U \ D, (F_U.neighborFinset z ∩ D).card + (F_U \ H).degree z ≤ B)
    (hx : x ∈ U \ D)
    (hexp : s * (bfsBall H (U \ D) x i).card ≤
      ∑ z ∈ bfsBall H (U \ D) x i,
        (F_U.neighborFinset z ∩ (U \ bfsBall H (U \ D) x i)).card) :
    (bfsBall H (U \ D) x i).card + s ≤
      (bfsBall H (U \ D) x (i + 1)).card + B := by
  set N := bfsBall H (U \ D) x i
  set M := (U \ D).filter (fun y ↦ ∃ z ∈ N, H.Adj z y) \ N
  have hnext : bfsBall H (U \ D) x (i + 1) = N ∪ M := by
    change N ∪ (U \ D).filter (fun y ↦ ∃ z ∈ N, H.Adj z y) = N ∪ M
    simp [M]
  have hdisj : Disjoint N M := disjoint_sdiff_self_right
  have hcard_next : (bfsBall H (U \ D) x (i + 1)).card = N.card + M.card := by
    rw [hnext, Finset.card_union_of_disjoint hdisj]
  have hbound_z : ∀ z ∈ N,
      (F_U.neighborFinset z ∩ (U \ N)).card ≤ B + M.card := by
    intro z hz
    have hzUD : z ∈ U \ D := bfsBall_subset H (U \ D) x i hz
    have hsub : F_U.neighborFinset z ∩ (U \ N) ⊆
        (F_U.neighborFinset z ∩ D) ∪ (F_U \ H).neighborFinset z ∪ M := by
      intro y hy
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_sdiff] at hy
      obtain ⟨hadjF, hyU, hyN⟩ := hy
      simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, sdiff_adj]
      by_cases hyD : y ∈ D
      · exact Or.inl (Or.inl ⟨hadjF, hyD⟩)
      · by_cases hadjH : H.Adj z y
        · right
          simp only [M, Finset.mem_sdiff, Finset.mem_filter]
          exact ⟨⟨⟨hyU, hyD⟩, z, hz, hadjH⟩, hyN⟩
        · exact Or.inl (Or.inr ⟨hadjF, hadjH⟩)
    calc (F_U.neighborFinset z ∩ (U \ N)).card
      _ ≤ ((F_U.neighborFinset z ∩ D) ∪ (F_U \ H).neighborFinset z ∪ M).card :=
        Finset.card_le_card hsub
      _ ≤ ((F_U.neighborFinset z ∩ D) ∪ (F_U \ H).neighborFinset z).card + M.card :=
        Finset.card_union_le _ _
      _ ≤ (F_U.neighborFinset z ∩ D).card + ((F_U \ H).neighborFinset z).card + M.card := by
        have := Finset.card_union_le (F_U.neighborFinset z ∩ D) ((F_U \ H).neighborFinset z)
        omega
      _ = (F_U.neighborFinset z ∩ D).card + (F_U \ H).degree z + M.card := by
        rw [card_neighborFinset_eq_degree]
      _ ≤ B + M.card := by
        have := hD z hzUD
        omega
  have hsum_le : ∑ z ∈ N, (F_U.neighborFinset z ∩ (U \ N)).card ≤
      N.card * (B + M.card) := by
    calc ∑ z ∈ N, (F_U.neighborFinset z ∩ (U \ N)).card
      _ ≤ ∑ _z ∈ N, (B + M.card) := Finset.sum_le_sum hbound_z
      _ = N.card * (B + M.card) := by simp
  have hN_pos : 0 < N.card := Finset.card_pos.mpr ⟨x, mem_bfsBall_self H hx i⟩
  have hmul : N.card * s ≤ N.card * (B + M.card) := by
    calc N.card * s = s * N.card := mul_comm _ _
      _ ≤ ∑ z ∈ N, (F_U.neighborFinset z ∩ (U \ N)).card := hexp
      _ ≤ N.card * (B + M.card) := hsum_le
  have hs_le : s ≤ B + M.card := Nat.le_of_mul_le_mul_left hmul hN_pos
  omega

open scoped Classical in
lemma bfsBall_card_bound [Fintype V] [DecidableEq V] (F_U H : SimpleGraph V)
    (U D : Finset V) (x : V) (B s δ : ℕ)
    (hD : ∀ z ∈ U \ D, (F_U.neighborFinset z ∩ D).card + (F_U \ H).degree z ≤ B)
    (hx : x ∈ U \ D)
    (hexp : ∀ X ⊆ U, 2 * X.card ≤ U.card →
      s * X.card ≤ ∑ z ∈ X, (F_U.neighborFinset z ∩ (U \ X)).card)
    (hδ : B + δ ≤ s) (i : ℕ) :
    U.card < 2 * (bfsBall H (U \ D) x i).card ∨
      i * δ + 1 ≤ (bfsBall H (U \ D) x i).card := by
  induction i with
  | zero =>
    right
    simp [bfsBall, hx]
  | succ i ih =>
    have hmono : (bfsBall H (U \ D) x i).card ≤ (bfsBall H (U \ D) x (i + 1)).card :=
      Finset.card_le_card (bfsBall_mono H (U \ D) x i)
    rcases ih with hgt | hle
    · left; omega
    · by_cases hhalf : 2 * (bfsBall H (U \ D) x i).card ≤ U.card
      · right
        have hsub : bfsBall H (U \ D) x i ⊆ U :=
          (bfsBall_subset H (U \ D) x i).trans Finset.sdiff_subset
        have hstep := bfsBall_step_card F_U H U D x B s i hD hx (hexp _ hsub hhalf)
        calc (i + 1) * δ + 1 = i * δ + 1 + δ := by ring
          _ ≤ (bfsBall H (U \ D) x (i + 1)).card := by omega
      · left; omega

open scoped Classical in
lemma exists_isPath_of_cut_expansion [Fintype V] [DecidableEq V] (F_U H : SimpleGraph V)
    (U D : Finset V) (u₀ v₀ : V) (B s δ r : ℕ)
    (hD : ∀ z ∈ U \ D, (F_U.neighborFinset z ∩ D).card + (F_U \ H).degree z ≤ B)
    (hu₀ : u₀ ∈ U \ D) (hv₀ : v₀ ∈ U \ D)
    (hexp : ∀ X ⊆ U, 2 * X.card ≤ U.card →
      s * X.card ≤ ∑ z ∈ X, (F_U.neighborFinset z ∩ (U \ X)).card)
    (hδ : B + δ ≤ s)
    (hr : U.card < 2 * (r * δ + 1)) :
    ∃ p : H.Walk u₀ v₀,
      p.IsPath ∧ p.length ≤ 2 * r ∧ ∀ w ∈ p.support, w ∈ U \ D := by
  have h₁ : U.card < 2 * (bfsBall H (U \ D) u₀ r).card := by
    rcases bfsBall_card_bound F_U H U D u₀ B s δ hD hu₀ hexp hδ r with h | h <;> omega
  have h₂ : U.card < 2 * (bfsBall H (U \ D) v₀ r).card := by
    rcases bfsBall_card_bound F_U H U D v₀ B s δ hD hv₀ hexp hδ r with h | h <;> omega
  have hsub : bfsBall H (U \ D) u₀ r ∪ bfsBall H (U \ D) v₀ r ⊆ U := by
    refine Finset.union_subset ?_ ?_
    · exact (bfsBall_subset H (U \ D) u₀ r).trans Finset.sdiff_subset
    · exact (bfsBall_subset H (U \ D) v₀ r).trans Finset.sdiff_subset
  have hunion_le : (bfsBall H (U \ D) u₀ r ∪ bfsBall H (U \ D) v₀ r).card ≤ U.card :=
    Finset.card_le_card hsub
  have hinter := Finset.card_union_add_card_inter (bfsBall H (U \ D) u₀ r) (bfsBall H (U \ D) v₀ r)
  have hinter_pos : 0 < (bfsBall H (U \ D) u₀ r ∩ bfsBall H (U \ D) v₀ r).card := by omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter] at hz
  obtain ⟨p₁, hlen₁, hsupp₁⟩ := exists_walk_of_mem_bfsBall H (U \ D) u₀ r hz.1
  obtain ⟨p₂, hlen₂, hsupp₂⟩ := exists_walk_of_mem_bfsBall H (U \ D) v₀ r hz.2
  refine ⟨(p₁.append p₂.reverse).bypass, (p₁.append p₂.reverse).bypass_isPath, ?_, ?_⟩
  · have hsubl := (p₁.append p₂.reverse).support_bypass_sublist_support.length_le
    simp only [Walk.length_support, Walk.length_append, Walk.length_reverse] at hsubl
    omega
  · intro w hw
    have hw_q := (p₁.append p₂.reverse).support_bypass_subset_support hw
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw_q
    rcases hw_q with hw₁ | hw₂
    · exact hsupp₁ w hw₁
    · exact hsupp₂ w hw₂

/- Dangerous Vertex Closure and Path-End Counting for Iterative Path Closing -/

open scoped Classical in
lemma sum_neighborFinset_inter_insert [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (D : Finset V) {z : V} (hz : z ∉ D) :
    ∑ w ∈ insert z D, (F.neighborFinset w ∩ insert z D).card =
      ∑ w ∈ D, (F.neighborFinset w ∩ D).card + 2 * (F.neighborFinset z ∩ D).card := by
  rw [Finset.sum_insert hz]
  have hz_self : F.neighborFinset z ∩ insert z D = F.neighborFinset z ∩ D := by
    ext y
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert]
    refine ⟨?_, fun h ↦ ⟨h.1, Or.inr h.2⟩⟩
    rintro ⟨hadj, rfl | hyD⟩
    · exact absurd rfl hadj.ne
    · exact ⟨hadj, hyD⟩
  have hterm : ∀ w ∈ D, (F.neighborFinset w ∩ insert z D).card =
      (F.neighborFinset w ∩ D).card + if w ∈ F.neighborFinset z ∩ D then 1 else 0 := by
    intro w hwD
    by_cases hadj : F.Adj z w
    · have hw_in : w ∈ F.neighborFinset z ∩ D := by
        rw [Finset.mem_inter, mem_neighborFinset]
        exact ⟨hadj, hwD⟩
      have heq : F.neighborFinset w ∩ insert z D = insert z (F.neighborFinset w ∩ D) := by
        ext y
        simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert]
        refine ⟨?_, ?_⟩
        · rintro ⟨hwy, rfl | hyD⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hwy, hyD⟩
        · rintro (rfl | ⟨hwy, hyD⟩)
          · exact ⟨hadj.symm, Or.inl rfl⟩
          · exact ⟨hwy, Or.inr hyD⟩
      have hz_not : z ∉ F.neighborFinset w ∩ D := fun h ↦ hz (Finset.mem_inter.mp h).2
      rw [if_pos hw_in, heq, Finset.card_insert_of_notMem hz_not]
    · have hw_not : w ∉ F.neighborFinset z ∩ D := by
        simp [mem_neighborFinset, hadj]
      have heq : F.neighborFinset w ∩ insert z D = F.neighborFinset w ∩ D := by
        ext y
        simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert]
        refine ⟨?_, fun h ↦ ⟨h.1, Or.inr h.2⟩⟩
        rintro ⟨hwy, rfl | hyD⟩
        · exact absurd hwy.symm hadj
        · exact ⟨hwy, hyD⟩
      rw [if_neg hw_not, heq, add_zero]
  rw [hz_self, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsum_ite : (∑ x ∈ D, if x ∈ F.neighborFinset z ∩ D then 1 else 0) =
      (F.neighborFinset z ∩ D).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset]
    tauto
  rw [hsum_ite]
  ring

open scoped Classical in
/-- Greedy Dangerous-Set Closure Lemma: if `4 * M_edges < (B_D + 1) * (B + 2)` and any subset
`D ⊆ U` of size `B_D + 1` has `∑ w ∈ D, (F_U.neighborFinset w ∩ D).card ≤ D.card * B`, then there
exists `D ⊆ U` with `D.card ≤ B_D` such that every `z ∈ U \ D` satisfies
`(F_U.neighborFinset z ∩ D).card + (F_U \ G).degree z ≤ B`. -/
lemma exists_dangerous_closure [Fintype V] [DecidableEq V]
    (F_U G : SimpleGraph V) (U : Finset V) (B B_D M_edges : ℕ)
    (hK : (F_U \ G).edgeFinset.card ≤ M_edges)
    (hsparse_D : ∀ D ⊆ U, D.card = B_D + 1 →
      ∑ w ∈ D, (F_U.neighborFinset w ∩ D).card ≤ D.card * B)
    (hM : 4 * M_edges < (B_D + 1) * (B + 2)) :
    ∃ D ⊆ U, D.card ≤ B_D ∧
      ∀ z ∈ U \ D, (F_U.neighborFinset z ∩ D).card + (F_U \ G).degree z ≤ B := by
  by_contra! hno
  have hstep : ∀ k ≤ B_D + 1, ∃ D ⊆ U, D.card = k ∧
      2 * k * (B + 1) ≤
        ∑ w ∈ D, (F_U.neighborFinset w ∩ D).card + 2 * ∑ w ∈ D, (F_U \ G).degree w := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, Finset.empty_subset U, rfl, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨D, hDU, hDcard, hDsum⟩ := ih (by omega)
      obtain ⟨z, hzUD, hz_gt⟩ := hno D hDU (by omega)
      have hzU : z ∈ U := (Finset.mem_sdiff.mp hzUD).1
      have hzD : z ∉ D := (Finset.mem_sdiff.mp hzUD).2
      refine ⟨insert z D, Finset.insert_subset_iff.mpr ⟨hzU, hDU⟩,
        by rw [Finset.card_insert_of_notMem hzD, hDcard], ?_⟩
      rw [sum_neighborFinset_inter_insert F_U D hzD, Finset.sum_insert hzD]
      calc 2 * (k + 1) * (B + 1)
        _ = 2 * k * (B + 1) + 2 * (B + 1) := by ring
        _ ≤ ∑ w ∈ D, (F_U.neighborFinset w ∩ D).card +
              2 * (F_U.neighborFinset z ∩ D).card +
              2 * ((F_U \ G).degree z + ∑ x ∈ D, (F_U \ G).degree x) := by omega
  obtain ⟨D, hDU, hDcard, hDsum⟩ := hstep (B_D + 1) le_rfl
  have hsp := hsparse_D D hDU hDcard
  rw [hDcard] at hsp
  have hdeg_sum : ∑ w ∈ D, (F_U \ G).degree w ≤ 2 * (F_U \ G).edgeFinset.card :=
    (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)).trans
      (by convert (SimpleGraph.sum_degrees_eq_twice_card_edges (F_U \ G)).le)
  have hcalc : 2 * (B_D + 1) * (B + 1) ≤ (B_D + 1) * B + 4 * M_edges := by omega
  have hcontra : (B_D + 1) * (B + 2) ≤ 4 * M_edges := by
    calc (B_D + 1) * (B + 2)
      _ = 2 * (B_D + 1) * (B + 1) - (B_D + 1) * B := by
        have : 2 * (B_D + 1) * (B + 1) = (B_D + 1) * (B + 2) + (B_D + 1) * B := by ring
        omega
      _ ≤ 4 * M_edges := by omega
  omega

open scoped Classical in
/-- Number of path-ends of `L : Fin m → List V` equal to `w`. -/
noncomputable def endCount [Fintype V] [DecidableEq V] {m : ℕ} (L : Fin m → List V) (w : V) : ℕ :=
  (Finset.univ.filter (fun q : Fin m × Bool ↦ endVert L q = some w)).card

def succProdEmb (m : ℕ) : Fin m × Bool ↪ Fin (m + 1) × Bool where
  toFun q := (q.1.succ, q.2)
  inj' _ _ h :=
    Prod.ext (Fin.succ_injective m (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2

open scoped Classical in
lemma map_succProdEmb_filter_endVert_subset [Fintype V] [DecidableEq V]
    {m : ℕ} (L : Fin (m + 1) → List V) (w : V) :
    (Finset.univ.filter (fun q : Fin m × Bool ↦ endVert (fun i ↦ L i.succ) q = some w)).map
      (succProdEmb m) ⊆
      Finset.univ.filter (fun q : Fin (m + 1) × Bool ↦ endVert L q = some w) := by
  intro q hq
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  rcases hq with ⟨q₀, hq₀, rfl⟩
  exact hq₀

lemma zero_notMem_map_succProdEmb
    {m : ℕ} (s : Finset (Fin m × Bool)) (b : Bool) :
    ((0 : Fin (m + 1)), b) ∉ s.map (succProdEmb m) := by
  intro h
  simp only [Finset.mem_map, succProdEmb] at h
  rcases h with ⟨q, _, h1⟩
  exact Fin.succ_ne_zero q.1 (Prod.ext_iff.mp h1).1

open scoped Classical in
lemma endCount_succ_le [Fintype V] [DecidableEq V]
    {m : ℕ} (L : Fin (m + 1) → List V) (w : V) :
    endCount (fun i : Fin m ↦ L i.succ) w ≤ endCount L w := by
  unfold endCount
  rw [← Finset.card_map (succProdEmb m)]
  exact Finset.card_le_card (map_succProdEmb_filter_endVert_subset L w)

open scoped Classical in
lemma endCount_succ_add_one_le_head [Fintype V] [DecidableEq V]
    {m : ℕ} (L : Fin (m + 1) → List V) (hl₀ : L 0 ≠ []) :
    endCount (fun i : Fin m ↦ L i.succ) ((L 0).head hl₀) + 1 ≤ endCount L ((L 0).head hl₀) := by
  unfold endCount
  set s := (Finset.univ.filter (fun q : Fin m × Bool ↦
    endVert (fun i ↦ L i.succ) q = some ((L 0).head hl₀))).map (succProdEmb m)
  have hnot : ((0 : Fin (m + 1)), false) ∉ s := zero_notMem_map_succProdEmb _ false
  have hsub : insert ((0 : Fin (m + 1)), false) s ⊆
      Finset.univ.filter (fun q : Fin (m + 1) × Bool ↦ endVert L q = some ((L 0).head hl₀)) := by
    refine Finset.insert_subset_iff.mpr ⟨?_, map_succProdEmb_filter_endVert_subset L _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [endVert, List.head?_eq_some_head hl₀]⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hcard
  omega

open scoped Classical in
lemma endCount_succ_add_one_le_getLast [Fintype V] [DecidableEq V]
    {m : ℕ} (L : Fin (m + 1) → List V) (hl₀ : L 0 ≠ []) :
    endCount (fun i : Fin m ↦ L i.succ) ((L 0).getLast hl₀) + 1 ≤
      endCount L ((L 0).getLast hl₀) := by
  unfold endCount
  set s := (Finset.univ.filter (fun q : Fin m × Bool ↦
    endVert (fun i ↦ L i.succ) q = some ((L 0).getLast hl₀))).map (succProdEmb m)
  have hnot : ((0 : Fin (m + 1)), true) ∉ s := zero_notMem_map_succProdEmb _ true
  have hsub : insert ((0 : Fin (m + 1)), true) s ⊆
      Finset.univ.filter (fun q : Fin (m + 1) × Bool ↦ endVert L q = some ((L 0).getLast hl₀)) := by
    refine Finset.insert_subset_iff.mpr ⟨?_, map_succProdEmb_filter_endVert_subset L _⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [endVert, List.getLast?_eq_some_getLast hl₀]⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hcard
  omega

lemma head_ne_getLast_of_nodup {l : List V} (hlen : 2 ≤ l.length) (hnd : l.Nodup)
    (hl : l ≠ []) :
    l.head hl ≠ l.getLast hl := by
  intro heq
  rw [List.head_eq_getElem, List.getLast_eq_getElem, hnd.getElem_inj_iff] at heq
  omega

lemma mem_of_isConsecPair {l : List V} {S : Finset V} (h : ∀ v ∈ l, v ∈ S)
    {a b : V} (hc : IsConsecPair l s(a, b)) :
    a ∈ S ∧ b ∈ S := by
  rcases hc with ⟨j, hj, heq⟩
  rw [Sym2.eq_iff] at heq
  have hj1 : l[j] ∈ S := h _ (List.getElem_mem _)
  have hj2 : l[j + 1] ∈ S := h _ (List.getElem_mem _)
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hj1, hj2⟩
  · exact ⟨hj2, hj1⟩

lemma sym2_eq_of_mem_disjoint {S U : Finset V} (hSU : Disjoint S U)
    {w z x u : V} (hw : w ∈ S) (_hz : z ∈ U) (_hx : x ∈ S) (hu : u ∈ U)
    (heq : (s(w, z) : Sym2 V) = s(x, u)) :
    w = x ∧ z = u := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exfalso
    exact Finset.disjoint_left.mp hSU hw hu

lemma edge_of_mem_S_mem_S {S U : Finset V} (hSU : Disjoint S U)
    {l₁ l₂ : List V} (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ [])
    (_hsupp₁ : ∀ v ∈ l₁, v ∈ S) (hsupp₂ : ∀ v ∈ l₂, v ∈ U)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (h : IsConsecPair l₁ s(a, b) ∨ IsConsecPair l₂ s(a, b) ∨
      s(a, b) = s(l₁.getLast hl₁, l₂.head hl₂) ∨ s(a, b) = s(l₁.head hl₁, l₂.getLast hl₂)) :
    IsConsecPair l₁ s(a, b) := by
  rcases h with h1 | h2 | h3 | h4
  · exact h1
  · exfalso
    have ⟨haU, _⟩ := mem_of_isConsecPair hsupp₂ h2
    exact Finset.disjoint_left.mp hSU ha haU
  · exfalso
    have huU : l₂.head hl₂ ∈ U := hsupp₂ _ (List.head_mem hl₂)
    rw [Sym2.eq_iff] at h3
    rcases h3 with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp hSU hb huU
    · exact Finset.disjoint_left.mp hSU ha huU
  · exfalso
    have hvU : l₂.getLast hl₂ ∈ U := hsupp₂ _ (List.getLast_mem hl₂)
    rw [Sym2.eq_iff] at h4
    rcases h4 with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp hSU hb hvU
    · exact Finset.disjoint_left.mp hSU ha hvU

lemma edge_of_mem_U_mem_U {S U : Finset V} (hSU : Disjoint S U)
    {l₁ l₂ : List V} (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ [])
    (hsupp₁ : ∀ v ∈ l₁, v ∈ S) (_hsupp₂ : ∀ v ∈ l₂, v ∈ U)
    {a b : V} (ha : a ∈ U) (hb : b ∈ U)
    (h : IsConsecPair l₁ s(a, b) ∨ IsConsecPair l₂ s(a, b) ∨
      s(a, b) = s(l₁.getLast hl₁, l₂.head hl₂) ∨ s(a, b) = s(l₁.head hl₁, l₂.getLast hl₂)) :
    IsConsecPair l₂ s(a, b) := by
  rcases h with h1 | h2 | h3 | h4
  · exfalso
    have ⟨haS, _⟩ := mem_of_isConsecPair hsupp₁ h1
    exact Finset.disjoint_left.mp hSU haS ha
  · exact h2
  · exfalso
    have hyS : l₁.getLast hl₁ ∈ S := hsupp₁ _ (List.getLast_mem hl₁)
    rw [Sym2.eq_iff] at h3
    rcases h3 with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact Finset.disjoint_left.mp hSU hyS ha
    · exact Finset.disjoint_left.mp hSU hyS hb
  · exfalso
    have hxS : l₁.head hl₁ ∈ S := hsupp₁ _ (List.head_mem hl₁)
    rw [Sym2.eq_iff] at h4
    rcases h4 with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact Finset.disjoint_left.mp hSU hxS ha
    · exact Finset.disjoint_left.mp hSU hxS hb

lemma edge_of_mem_S_mem_U {S U : Finset V} (hSU : Disjoint S U)
    {l₁ l₂ : List V} (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ [])
    (hsupp₁ : ∀ v ∈ l₁, v ∈ S) (hsupp₂ : ∀ v ∈ l₂, v ∈ U)
    {w z : V} (hw : w ∈ S) (hz : z ∈ U)
    (h : IsConsecPair l₁ s(w, z) ∨ IsConsecPair l₂ s(w, z) ∨
      s(w, z) = s(l₁.getLast hl₁, l₂.head hl₂) ∨ s(w, z) = s(l₁.head hl₁, l₂.getLast hl₂)) :
    (w = l₁.getLast hl₁ ∧ z = l₂.head hl₂) ∨ (w = l₁.head hl₁ ∧ z = l₂.getLast hl₂) := by
  rcases h with h1 | h2 | h3 | h4
  · exfalso
    have ⟨_, hzS⟩ := mem_of_isConsecPair hsupp₁ h1
    exact Finset.disjoint_left.mp hSU hzS hz
  · exfalso
    have ⟨hwU, _⟩ := mem_of_isConsecPair hsupp₂ h2
    exact Finset.disjoint_left.mp hSU hw hwU
  · left
    exact sym2_eq_of_mem_disjoint hSU hw hz
      (hsupp₁ _ (List.getLast_mem hl₁)) (hsupp₂ _ (List.head_mem hl₂)) h3
  · right
    exact sym2_eq_of_mem_disjoint hSU hw hz
      (hsupp₁ _ (List.head_mem hl₁)) (hsupp₂ _ (List.getLast_mem hl₂)) h4

open scoped Classical in
lemma mem_S_of_endCount_pos [Fintype V] [DecidableEq V]
    {m : ℕ} {L : Fin m → List V} {S : Finset V}
    (hlen : ∀ k : Fin m, 2 ≤ (L k).length)
    (hsupp : ∀ k : Fin m, ∀ v ∈ L k, v ∈ S)
    {w : V} (hpos : 0 < endCount L w) :
    w ∈ S := by
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hq
  have hl : L q.1 ≠ [] := List.ne_nil_of_length_pos (by have := hlen q.1; omega)
  have hmem : w ∈ L q.1 := by
    rcases q with ⟨k, b⟩
    unfold endVert at hq
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, List.head?_eq_some_head hl,
        Option.some.injEq] at hq
      rw [← hq.2]
      exact List.head_mem hl
    · simp only [↓reduceIte, List.getLast?_eq_some_getLast hl, Option.some.injEq] at hq
      rw [← hq.2]
      exact List.getLast_mem hl
  exact hsupp q.1 w hmem

open scoped Classical in
/-- Iteratively closes `m` edge-disjoint paths `L : Fin m → List V` in `S` through a connector set
`U` with cut expansion `s`, extracting `m` simple cycles and leaving a residual graph
`G_final ≤ G_target`. -/
theorem exists_le_sdiff_and_decomposition_of_path_family [Fintype V] [DecidableEq V]
    (S U : Finset V) (hSU : Disjoint S U)
    (F_U : SimpleGraph V) (hF_U_supp : ∀ a b, F_U.Adj a b → a ∈ U ∧ b ∈ U)
    (B B_D s δ r d₀ M_edges : ℕ)
    (hexp : ∀ X ⊆ U, 2 * X.card ≤ U.card →
      s * X.card ≤ ∑ z ∈ X, (F_U.neighborFinset z ∩ (U \ X)).card)
    (hsparse_D : ∀ D ⊆ U, D.card = B_D + 1 →
      ∑ w ∈ D, (F_U.neighborFinset w ∩ D).card ≤ D.card * B)
    (hM_edges : 4 * M_edges < (B_D + 1) * (B + 2))
    (hδ : B + δ ≤ s)
    (hr : U.card < 2 * (r * δ + 1))
    (hd₀ : B_D + 2 ≤ d₀) :
    ∀ (m : ℕ) (G G_target : SimpleGraph V) (L : Fin m → List V),
      (∀ k : Fin m, 2 ≤ (L k).length) →
      (∀ k : Fin m, (L k).Nodup) →
      (∀ k : Fin m, ∀ v ∈ L k, v ∈ S) →
      (∀ k : Fin m, (L k).IsChain (fun a b ↦ G.Adj a b)) →
      (∀ k₁ k₂ : Fin m, ∀ e : Sym2 V, IsConsecPair (L k₁) e → IsConsecPair (L k₂) e → k₁ = k₂) →
      (∀ w : V, 0 < endCount L w →
        d₀ + endCount L w ≤ (U.filter (fun z ↦ G.Adj w z)).card + 2) →
      (F_U \ G).edgeFinset.card + m * (2 * r) ≤ M_edges →
      (∀ e ∈ G.edgeSet, e ∈ G_target.edgeSet ∨ ∃ k : Fin m, IsConsecPair (L k) e) →
      (∀ k : Fin m, ∀ e : Sym2 V, IsConsecPair (L k) e → e ∉ G_target.edgeSet) →
      ∃ G_final : SimpleGraph V,
        G_final ≤ G ∧
        G_final ≤ G_target ∧
        (F_U \ G_final).edgeFinset.card ≤ M_edges ∧
        (G_target \ G_final).edgeFinset.card ≤
          (G_target \ G).edgeFinset.card + m * (2 * r + 2) ∧
        (∀ (D' : Finset G_final.Subgraph),
          (∀ K ∈ D', IsCycleOrEdge K.coe) → IsDecomposition G_final D' →
          ∃ D : Finset G.Subgraph,
            (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧ D.card ≤ D'.card + m) := by
  intro m
  induction m with
  | zero =>
    intro G G_target _ _ _ _ _ _ _ hedges hrem _
    refine ⟨G, le_rfl, ?_, by omega, by omega, fun D' hc' hd' ↦ ⟨D', hc', hd', by omega⟩⟩
    intro a b hadj
    have he : s(a, b) ∈ G.edgeSet := hadj
    rcases hrem s(a, b) he with h | ⟨k, _⟩
    · exact h
    · exact k.elim0
  | succ m ih =>
    intro G G_target L hlen hnodup hsupp hchain hdisj hends hedges hrem hnot_target
    obtain ⟨D, _, hD_card, hD_deg⟩ :=
      exists_dangerous_closure F_U G U B B_D M_edges (by omega) hsparse_D hM_edges
    have hl₀ : L 0 ≠ [] := List.ne_nil_of_length_pos (by have := hlen 0; omega)
    have hx₀y₀ : (L 0).head hl₀ ≠ (L 0).getLast hl₀ :=
      head_ne_getLast_of_nodup (hlen 0) (hnodup 0) hl₀
    have hx₀_cnt := endCount_succ_add_one_le_head L hl₀
    have hy₀_cnt := endCount_succ_add_one_le_getLast L hl₀
    have hx₀_deg := hends ((L 0).head hl₀) (by omega)
    have hy₀_deg := hends ((L 0).getLast hl₀) (by omega)
    have hx₀_pos : 0 < (U.filter (fun z ↦ G.Adj ((L 0).head hl₀) z) \ D).card := by
      have h1 := Finset.card_sdiff_add_card_inter (U.filter (fun z ↦ G.Adj ((L 0).head hl₀) z)) D
      have h2 := Finset.card_le_card
        (Finset.inter_subset_right : U.filter (fun z ↦ G.Adj ((L 0).head hl₀) z) ∩ D ⊆ D)
      omega
    have hy₀_pos : 0 < (U.filter (fun z ↦ G.Adj ((L 0).getLast hl₀) z) \ D).card := by
      have h1 := Finset.card_sdiff_add_card_inter (U.filter (fun z ↦ G.Adj ((L 0).getLast hl₀) z)) D
      have h2 := Finset.card_le_card
        (Finset.inter_subset_right : U.filter (fun z ↦ G.Adj ((L 0).getLast hl₀) z) ∩ D ⊆ D)
      omega
    obtain ⟨v₀, hv₀_mem⟩ := Finset.card_pos.mp hx₀_pos
    obtain ⟨u₀, hu₀_mem⟩ := Finset.card_pos.mp hy₀_pos
    simp only [Finset.mem_sdiff, Finset.mem_filter] at hv₀_mem hu₀_mem
    have hu₀ : u₀ ∈ U \ D := Finset.mem_sdiff.mpr ⟨hu₀_mem.1.1, hu₀_mem.2⟩
    have hv₀ : v₀ ∈ U \ D := Finset.mem_sdiff.mpr ⟨hv₀_mem.1.1, hv₀_mem.2⟩
    obtain ⟨p, hp_path, hp_len, hp_supp⟩ :=
      exists_isPath_of_cut_expansion F_U G U D u₀ v₀ B s δ r hD_deg hu₀ hv₀ hexp hδ hr
    have hl₂_len : 1 ≤ p.support.length := by simp [Walk.length_support]
    have hl₂ : p.support ≠ [] := Walk.support_ne_nil p
    have hsupp₂ : ∀ w ∈ p.support, w ∈ U :=
      fun w hw ↦ (Finset.mem_sdiff.mp (hp_supp w hw)).1
    have hdisj_l₁l₂ : ∀ x ∈ L 0, ∀ y ∈ p.support, x ≠ y := by
      intro x hx y hy rfl
      exact Finset.disjoint_left.mp hSU (hsupp 0 x hx) (hsupp₂ x hy)
    have hadj₁ : G.Adj ((L 0).getLast hl₀) (p.support.head hl₂) := by
      rw [Walk.head_support]
      exact hu₀_mem.1.2
    have hadj₂ : G.Adj ((L 0).head hl₀) (p.support.getLast hl₂) := by
      rw [Walk.getLast_support]
      exact hv₀_mem.1.2
    obtain ⟨u_c, c, hc, hc_edges⟩ :=
      exists_isCycle_of_append_disjoint (hlen 0) hl₂_len (hchain 0) p.isChain_adj_support
        (hnodup 0) hp_path.support_nodup hdisj_l₁l₂ hadj₁ hadj₂
    let K := c.toSubgraph.spanningCoe
    have hlen' : ∀ i : Fin m, 2 ≤ (L i.succ).length := fun i ↦ hlen i.succ
    have hnodup' : ∀ i : Fin m, (L i.succ).Nodup := fun i ↦ hnodup i.succ
    have hsupp' : ∀ i : Fin m, ∀ v ∈ L i.succ, v ∈ S := fun i ↦ hsupp i.succ
    have hdisj' : ∀ i₁ i₂ : Fin m, ∀ e : Sym2 V,
        IsConsecPair (L i₁.succ) e → IsConsecPair (L i₂.succ) e → i₁ = i₂ :=
      fun i₁ i₂ e h₁ h₂ ↦ Fin.succ_injective m (hdisj i₁.succ i₂.succ e h₁ h₂)
    have hchain' : ∀ i : Fin m, (L i.succ).IsChain (fun a b ↦ (G \ K).Adj a b) := by
      intro i
      rw [List.isChain_iff_getElem]
      intro j hj
      have hj_lt : j < (L i.succ).length := by omega
      have hadjG : G.Adj ((L i.succ)[j]'hj_lt) ((L i.succ)[j + 1]'hj) :=
        (List.isChain_iff_getElem.mp (hchain i.succ)) j hj
      refine ⟨hadjG, ?_⟩
      intro hadjK
      have heK : s((L i.succ)[j]'hj_lt, (L i.succ)[j + 1]'hj) ∈ K.edgeSet := hadjK
      rw [hc_edges] at heK
      have hc0 := edge_of_mem_S_mem_S hSU hl₀ hl₂ (hsupp 0) hsupp₂
        (hsupp i.succ _ (List.getElem_mem hj_lt)) (hsupp i.succ _ (List.getElem_mem hj)) heK
      have hci : IsConsecPair (L i.succ) s((L i.succ)[j]'hj_lt, (L i.succ)[j + 1]'hj) :=
        ⟨j, hj, rfl⟩
      exact Fin.succ_ne_zero i (hdisj i.succ 0 _ hci hc0)
    have hends' : ∀ w : V, 0 < endCount (fun i : Fin m ↦ L i.succ) w →
        d₀ + endCount (fun i : Fin m ↦ L i.succ) w ≤
          (U.filter (fun z ↦ (G \ K).Adj w z)).card + 2 := by
      intro w hw_pos
      have hwS : w ∈ S := mem_S_of_endCount_pos hlen' hsupp' hw_pos
      have hw_cnt_le := endCount_succ_le L w
      have hw_deg := hends w (by omega)
      have hmem_diff : ∀ z ∈ U.filter (fun z ↦ G.Adj w z),
          z ∉ U.filter (fun z ↦ (G \ K).Adj w z) →
          (w = (L 0).getLast hl₀ ∧ z = u₀) ∨ (w = (L 0).head hl₀ ∧ z = v₀) := by
        intro z hz hz'
        simp only [Finset.mem_filter, sdiff_adj] at hz hz'
        have hadjK : K.Adj w z := by tauto
        have heK : s(w, z) ∈ K.edgeSet := hadjK
        rw [hc_edges] at heK
        have h := edge_of_mem_S_mem_U hSU hl₀ hl₂ (hsupp 0) hsupp₂ hwS hz.1 heK
        rwa [Walk.head_support, Walk.getLast_support] at h
      by_cases hwx : w = (L 0).head hl₀
      · subst hwx
        have hsub : U.filter (fun z ↦ G.Adj ((L 0).head hl₀) z) ⊆
            insert v₀ (U.filter (fun z ↦ (G \ K).Adj ((L 0).head hl₀) z)) := by
          intro z hz
          by_cases hz' : z ∈ U.filter (fun z ↦ (G \ K).Adj ((L 0).head hl₀) z)
          · exact Finset.mem_insert_of_mem hz'
          · rcases hmem_diff z hz hz' with ⟨heq, _⟩ | ⟨_, rfl⟩
            · exact absurd heq hx₀y₀
            · exact Finset.mem_insert_self _ _
        have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        omega
      · by_cases hwy : w = (L 0).getLast hl₀
        · subst hwy
          have hsub : U.filter (fun z ↦ G.Adj ((L 0).getLast hl₀) z) ⊆
              insert u₀ (U.filter (fun z ↦ (G \ K).Adj ((L 0).getLast hl₀) z)) := by
            intro z hz
            by_cases hz' : z ∈ U.filter (fun z ↦ (G \ K).Adj ((L 0).getLast hl₀) z)
            · exact Finset.mem_insert_of_mem hz'
            · rcases hmem_diff z hz hz' with ⟨_, rfl⟩ | ⟨heq, _⟩
              · exact Finset.mem_insert_self _ _
              · exact absurd heq.symm hx₀y₀
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          omega
        · have hsub : U.filter (fun z ↦ G.Adj w z) ⊆ U.filter (fun z ↦ (G \ K).Adj w z) := by
            intro z hz
            by_contra hz'
            rcases hmem_diff z hz hz' with ⟨heq, _⟩ | ⟨heq, _⟩
            · exact hwy heq
            · exact hwx heq
          have hcard := Finset.card_le_card hsub
          omega
    have hedges' : (F_U \ (G \ K)).edgeFinset.card + m * (2 * r) ≤ M_edges := by
      have hsub : (F_U \ (G \ K)).edgeFinset ⊆ (F_U \ G).edgeFinset ∪ p.edges.toFinset := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          simp only [mem_edgeFinset, mem_edgeSet, sdiff_adj] at he
          simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, sdiff_adj, List.mem_toFinset]
          by_cases hadjG : G.Adj a b
          · right
            have hadjK : K.Adj a b := by tauto
            have heK : s(a, b) ∈ K.edgeSet := hadjK
            rw [hc_edges] at heK
            have ⟨haU, hbU⟩ := hF_U_supp a b he.1
            have hconsec := edge_of_mem_U_mem_U hSU hl₀ hl₂ (hsupp 0) hsupp₂ haU hbU heK
            exact (mem_edges_iff_isConsecPair_support p s(a, b)).mpr hconsec
          · exact Or.inl ⟨he.1, hadjG⟩
      have hcard1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcard2 : p.edges.toFinset.card ≤ 2 * r := by
        calc p.edges.toFinset.card
          _ ≤ p.edges.length := List.toFinset_card_le p.edges
          _ = p.length := Walk.length_edges p
          _ ≤ 2 * r := hp_len
      have hm_eq : (m + 1) * (2 * r) = m * (2 * r) + 2 * r := Nat.succ_mul m (2 * r)
      omega
    have hrem' : ∀ e ∈ (G \ K).edgeSet,
        e ∈ G_target.edgeSet ∨ ∃ i : Fin m, IsConsecPair (L i.succ) e := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_edgeSet, sdiff_adj] at he
        rcases hrem s(a, b) he.1 with h | ⟨k, hk⟩
        · exact Or.inl h
        · refine Fin.cases ?_ (fun i hi ↦ Or.inr ⟨i, hi⟩) k hk
          intro h0
          exfalso
          have heK : s(a, b) ∈ K.edgeSet := (hc_edges s(a, b)).mpr (Or.inl h0)
          exact he.2 heK
    have hnot_target' : ∀ i : Fin m, ∀ e : Sym2 V,
        IsConsecPair (L i.succ) e → e ∉ G_target.edgeSet :=
      fun i e he ↦ hnot_target i.succ e he
    have htarget_step : (G_target \ (G \ K)).edgeFinset.card ≤
        (G_target \ G).edgeFinset.card + (2 * r + 2) := by
      have hsub : (G_target \ (G \ K)).edgeFinset ⊆
          insert s((L 0).getLast hl₀, p.support.head hl₂)
            (insert s((L 0).head hl₀, p.support.getLast hl₂)
              ((G_target \ G).edgeFinset ∪ p.edges.toFinset)) := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          simp only [mem_edgeFinset, mem_edgeSet, sdiff_adj] at he
          simp only [Finset.mem_insert, Finset.mem_union, mem_edgeFinset, mem_edgeSet,
            sdiff_adj, List.mem_toFinset]
          by_cases hadjG : G.Adj a b
          · have hadjK : K.Adj a b := by tauto
            have heK : s(a, b) ∈ K.edgeSet := hadjK
            rw [hc_edges] at heK
            rcases heK with h1 | h2 | h3 | h4
            · exact absurd he.1 (hnot_target 0 s(a, b) h1)
            · exact Or.inr (Or.inr (Or.inr
                ((mem_edges_iff_isConsecPair_support p s(a, b)).mpr h2)))
            · exact Or.inl h3
            · exact Or.inr (Or.inl h4)
          · exact Or.inr (Or.inr (Or.inl ⟨he.1, hadjG⟩))
      have hcard1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hcard2 := (Finset.card_insert_le s((L 0).head hl₀, p.support.getLast hl₂)
        ((G_target \ G).edgeFinset ∪ p.edges.toFinset)).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) 1)
      have hcard3 : p.edges.toFinset.card ≤ 2 * r := by
        calc p.edges.toFinset.card
          _ ≤ p.edges.length := List.toFinset_card_le p.edges
          _ = p.length := Walk.length_edges p
          _ ≤ 2 * r := hp_len
      omega
    obtain ⟨G_final, hle_G', hle_target, hfinal_edges, htarget_edges, hdecomp⟩ :=
      ih (G \ K) G_target (fun i ↦ L i.succ) hlen' hnodup' hsupp' hchain' hdisj'
        (fun w hw ↦ by convert hends' w hw) (by convert hedges') hrem' hnot_target'
    have htarget_edges' : (G_target \ G_final).edgeFinset.card ≤
        (G_target \ (G \ K)).edgeFinset.card + m * (2 * r + 2) := by
      convert htarget_edges
    have hm_eq2 : (m + 1) * (2 * r + 2) = m * (2 * r + 2) + (2 * r + 2) :=
      Nat.succ_mul m (2 * r + 2)
    refine ⟨G_final, hle_G'.trans sdiff_le, hle_target, hfinal_edges, by omega,
      fun D' hc' hd' ↦ ?_⟩
    obtain ⟨D₁, hc₁, hd₁, hcard₁⟩ := hdecomp D' hc' hd'
    obtain ⟨D_out, hc_out, hd_out, hcard_out⟩ :=
      exists_decomposition_insert_sdiff c.toSubgraph
        (isCycleOrEdge_toSubgraph_of_isCycle hc) hc₁ hd₁
    exact ⟨D_out, hc_out, hd_out, by omega⟩

open scoped Classical in
/-- Eliminates an entire subgraph `G₁ ≤ G` supported on `S` by decomposing `G₁` into an acyclic
forest `F` (`≤ S.card` single edges) and `t ≤ S.card` simple paths with `≤ 2` ends per vertex,
then closing all `t` paths through a connector set `U` (`Disjoint S U`), leaving a residual graph
`G_final ≤ G \ G₁` and using at most `2 * S.card` cycles and single edges. -/
theorem exists_le_sdiff_and_decomposition_of_subgraph_closing [Fintype V] [DecidableEq V]
    (G G₁ : SimpleGraph V) (hG₁ : G₁ ≤ G)
    (S U : Finset V) (hSU : Disjoint S U)
    (hS : ∀ v : V, v ∉ S → G₁.degree v = 0)
    (F_U : SimpleGraph V) (hF_U_supp : ∀ a b, F_U.Adj a b → a ∈ U ∧ b ∈ U)
    (B B_D s δ r d₀ M_edges : ℕ)
    (hexp : ∀ X ⊆ U, 2 * X.card ≤ U.card →
      s * X.card ≤ ∑ z ∈ X, (F_U.neighborFinset z ∩ (U \ X)).card)
    (hsparse_D : ∀ D ⊆ U, D.card = B_D + 1 →
      ∑ w ∈ D, (F_U.neighborFinset w ∩ D).card ≤ D.card * B)
    (hM_edges : 4 * M_edges < (B_D + 1) * (B + 2))
    (hδ : B + δ ≤ s)
    (hr : U.card < 2 * (r * δ + 1))
    (hd₀ : B_D + 2 ≤ d₀)
    (hedges : (F_U \ G).edgeFinset.card + S.card * (2 * r) ≤ M_edges)
    (hbridge : ∀ w ∈ S, 0 < G₁.degree w → d₀ ≤ (U.filter (fun z ↦ G.Adj w z)).card) :
    ∃ G_final : SimpleGraph V,
      G_final ≤ G ∧
      G_final ≤ G \ G₁ ∧
      (F_U \ G_final).edgeFinset.card ≤ M_edges ∧
      ((G \ G₁) \ G_final).edgeFinset.card ≤ S.card * (2 * r + 2) ∧
      (∀ (D' : Finset G_final.Subgraph),
        (∀ K ∈ D', IsCycleOrEdge K.coe) → IsDecomposition G_final D' →
        ∃ D : Finset G.Subgraph,
          (∀ K ∈ D, IsCycleOrEdge K.coe) ∧
          IsDecomposition G D ∧
          D.card ≤ D'.card + 2 * S.card) := by
  obtain ⟨F, t, L, hFG₁, hF_acyc, ht, hL, hsupp, hle2⟩ :=
    exists_isAcyclic_and_isPathDecomp_sdiff_le_two G₁ S hS
  have hFG : F ≤ G := hFG₁.trans hG₁
  have hF_supp : ∀ v : V, v ∉ S → F.degree v = 0 := by
    intro v hvS
    have hle := SimpleGraph.degree_le_of_le hFG₁ (v := v)
    have h0 := hS v hvS
    omega
  have hF_not_U : ∀ a b : V, b ∈ U → ¬ F.Adj a b := by
    intro a b hbU hadjF
    have hpos : 0 < F.degree b := by
      rw [degree_pos_iff_exists_adj]
      exact ⟨a, hadjF.symm⟩
    have hbS : b ∈ S := by
      by_contra hbS
      have := hF_supp b hbS
      omega
    exact Finset.disjoint_left.mp hSU hbS hbU
  have hchain : ∀ k : Fin t, (L k).IsChain (fun a b ↦ (G \ F).Adj a b) := by
    intro k
    refine (hL.isChain k).imp (fun a b hadj ↦ ?_)
    exact ⟨hG₁ hadj.1, hadj.2⟩
  have hends : ∀ w : V, 0 < endCount L w →
      d₀ + endCount L w ≤ (U.filter (fun z ↦ (G \ F).Adj w z)).card + 2 := by
    intro w hw_pos
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hw_pos
    rw [Finset.mem_filter] at hq
    have hw_mem : w ∈ L q.1 := mem_list_of_endVert_eq_some hL hq.2
    have hwS : w ∈ S := hsupp q.1 w hw_mem
    have hdeg_pos : 0 < (G₁ \ F).degree w := degree_pos_of_mem_path hL hw_mem
    have hG₁_pos : 0 < G₁.degree w := by
      have := SimpleGraph.degree_le_of_le (sdiff_le : G₁ \ F ≤ G₁) (v := w)
      omega
    have hbr := hbridge w hwS hG₁_pos
    have hfilt_eq : U.filter (fun z ↦ (G \ F).Adj w z) = U.filter (fun z ↦ G.Adj w z) := by
      ext z
      simp only [Finset.mem_filter, sdiff_adj]
      refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hF_not_U w z h.1⟩⟩
    rw [hfilt_eq]
    have hle_w : endCount L w ≤ 2 := hle2 w
    omega
  have hedges₀ : (F_U \ (G \ F)).edgeFinset.card + t * (2 * r) ≤ M_edges := by
    have heq : (F_U \ (G \ F)).edgeFinset = (F_U \ G).edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_edgeFinset, mem_edgeSet, sdiff_adj]
        refine ⟨fun h ↦ ⟨h.1, fun hadjG ↦ h.2 ⟨hadjG, hF_not_U a b (hF_U_supp a b h.1).2⟩⟩,
          fun h ↦ ⟨h.1, fun h' ↦ h.2 h'.1⟩⟩
    rw [heq]
    have hmul : t * (2 * r) ≤ S.card * (2 * r) := Nat.mul_le_mul_right (2 * r) ht
    omega
  have hrem : ∀ e ∈ (G \ F).edgeSet,
      e ∈ (G \ G₁).edgeSet ∨ ∃ k : Fin t, IsConsecPair (L k) e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeSet, sdiff_adj] at he ⊢
      by_cases hadj₁ : G₁.Adj a b
      · right
        exact (hL.hadj s(a, b)).mp ⟨hadj₁, he.2⟩
      · exact Or.inl ⟨he.1, hadj₁⟩
  have hnot_target : ∀ k : Fin t, ∀ e : Sym2 V,
      IsConsecPair (L k) e → e ∉ (G \ G₁).edgeSet := by
    intro k e he hmem
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : s(a, b) ∈ (G₁ \ F).edgeSet := (hL.hadj s(a, b)).mpr ⟨k, he⟩
      simp only [mem_edgeSet, sdiff_adj] at hadj hmem
      exact hmem.2 hadj.1
  have htarget_init : ((G \ G₁) \ (G \ F)).edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, sdiff_adj] at he
      exact he.2 ⟨he.1.1, fun hadjF ↦ he.1.2 (hFG₁ hadjF)⟩
  obtain ⟨G_final, hle_GF, hle_target, hfinal_edges, htarget_edges, hdecomp₀⟩ :=
    exists_le_sdiff_and_decomposition_of_path_family S U hSU F_U hF_U_supp
      B B_D s δ r d₀ M_edges hexp hsparse_D hM_edges hδ hr hd₀
      t (G \ F) (G \ G₁) L hL.hlen hL.hnodup hsupp hchain hL.hdisj
      (fun w hw ↦ by convert hends w hw) (by convert hedges₀) hrem hnot_target
  have htarget_edges' : ((G \ G₁) \ G_final).edgeFinset.card ≤
      ((G \ G₁) \ (G \ F)).edgeFinset.card + t * (2 * r + 2) := by
    convert htarget_edges
  have hmul2 : t * (2 * r + 2) ≤ S.card * (2 * r + 2) :=
    Nat.mul_le_mul_right (2 * r + 2) ht
  refine ⟨G_final, hle_GF.trans sdiff_le, hle_target, hfinal_edges, by omega,
    fun D' hc' hd' ↦ ?_⟩
  obtain ⟨D₀, hc₀, hd₀_decomp, hcard₀⟩ := hdecomp₀ D' hc' hd'
  obtain ⟨D_F, hc_F, hd_F, hcard_F⟩ :=
    exists_decomposition_isAcyclic_of_support hF_acyc S hF_supp
  obtain ⟨D_out, hc_out, hd_out, hcard_out⟩ :=
    exists_decomposition_le_sdiff hFG hc_F hd_F hc₀ hd₀_decomp
  exact ⟨D_out, hc_out, hd_out, by omega⟩

/- Universal `hsparse_D` Lemma and `endCount` Degree Bound -/

open scoped Classical in
/-- Whenever `B_D ≤ B`, every subset `D` of size `B_D + 1` in any simple graph `F_U` trivially has
at most `B_D ≤ B` neighbors inside `D` per vertex (`F_U.neighborFinset w ∩ D ⊆ D.erase w`), so the
upper-sparsity hypothesis `hsparse_D` holds unconditionally. -/
lemma sum_neighborFinset_inter_le_card_mul_of_le [Fintype V] [DecidableEq V]
    (F_U : SimpleGraph V) {B_D B : ℕ} (hBD : B_D ≤ B)
    (D : Finset V) (hD : D.card = B_D + 1) :
    ∑ w ∈ D, (F_U.neighborFinset w ∩ D).card ≤ D.card * B := by
  calc ∑ w ∈ D, (F_U.neighborFinset w ∩ D).card
    _ ≤ ∑ _w ∈ D, B := by
      refine Finset.sum_le_sum (fun w hw ↦ ?_)
      have hsub : F_U.neighborFinset w ∩ D ⊆ D.erase w := by
        intro z hz
        rw [Finset.mem_inter, mem_neighborFinset] at hz
        exact Finset.mem_erase.mpr ⟨hz.1.ne.symm, hz.2⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw, hD] at hcard
      omega
    _ = D.card * B := by simp

/-- Neighbor of `endVert L q` inside the chain `L q.1`. -/
def adjEndVert {m : ℕ} (L : Fin m → List V) (hlen : ∀ k : Fin m, 2 ≤ (L k).length)
    (q : Fin m × Bool) : V :=
  if q.2 then (L q.1)[(L q.1).length - 2]'(by have := hlen q.1; omega)
  else (L q.1)[1]'(by have := hlen q.1; omega)

lemma adjEndVert_mem_and_isConsecPair {G : SimpleGraph V} {m : ℕ}
    {L : Fin m → List V}
    (hlen : ∀ k : Fin m, 2 ≤ (L k).length)
    (hchain : ∀ k : Fin m, (L k).IsChain (fun a b ↦ G.Adj a b))
    {q : Fin m × Bool} {y : V} (hq : endVert L q = some y) :
    G.Adj y (adjEndVert L hlen q) ∧ IsConsecPair (L q.1) s(y, adjEndVert L hlen q) := by
  rcases q with ⟨k, b⟩
  have hk_len := hlen k
  have hlk : L k ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hch := List.isChain_iff_getElem.mp (hchain k)
  unfold endVert at hq
  unfold adjEndVert
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, List.head?_eq_some_head hlk,
      Option.some.injEq] at hq ⊢
    have h0 : (L k)[0]'(by omega) = y := by
      rw [← List.head_eq_getElem hlk, hq]
    have hadj := hch 0 (by omega)
    rw [h0] at hadj
    exact ⟨hadj, ⟨0, by omega, by rw [h0]⟩⟩
  · simp only [↓reduceIte, List.getLast?_eq_some_getLast hlk, Option.some.injEq] at hq ⊢
    have hlast : (L k)[(L k).length - 1]'(by omega) = y := by
      rw [← List.getLast_eq_getElem hlk, hq]
    have hidx : (L k).length - 2 + 1 = (L k).length - 1 := by omega
    have hadj := hch ((L k).length - 2) (by omega)
    simp only [hidx, hlast] at hadj
    refine ⟨hadj.symm, ⟨(L k).length - 2, by omega, ?_⟩⟩
    simp only [hidx, hlast, Sym2.eq_swap]

open scoped Classical in
/-- For any family of pairwise edge-disjoint simple chains `L` of length `≥ 2` in `G`, the number
of path-ends at any vertex `y` is at most `G.degree y`. -/
lemma endCount_le_degree [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {L : Fin m → List V}
    (hlen : ∀ k : Fin m, 2 ≤ (L k).length)
    (hnodup : ∀ k : Fin m, (L k).Nodup)
    (hchain : ∀ k : Fin m, (L k).IsChain (fun a b ↦ G.Adj a b))
    (hdisj : ∀ k₁ k₂ : Fin m, ∀ e : Sym2 V,
      IsConsecPair (L k₁) e → IsConsecPair (L k₂) e → k₁ = k₂)
    (y : V) :
    endCount L y ≤ G.degree y := by
  unfold endCount
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (adjEndVert L hlen)
    (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [Finset.mem_coe, mem_neighborFinset]
    exact (adjEndVert_mem_and_isConsecPair hlen hchain hq).1
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
    have hc₁ := (adjEndVert_mem_and_isConsecPair hlen hchain hq₁).2
    have hc₂ := (adjEndVert_mem_and_isConsecPair hlen hchain hq₂).2
    rw [← heq] at hc₂
    have hk : q₁.1 = q₂.1 := hdisj q₁.1 q₂.1 _ hc₁ hc₂
    rcases q₁ with ⟨k₁, b₁⟩
    rcases q₂ with ⟨k₂, b₂⟩
    dsimp at hk
    subst hk
    congr 1
    by_contra hne
    have hlk : L k₁ ≠ [] := List.ne_nil_of_length_pos (by have := hlen k₁; omega)
    have hdiff := head_ne_getLast_of_nodup (hlen k₁) (hnodup k₁) hlk
    unfold endVert at hq₁ hq₂
    cases b₁ <;> cases b₂
    · exact hne rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, List.head?_eq_some_head hlk,
        List.getLast?_eq_some_getLast hlk, Option.some.injEq] at hq₁ hq₂
      exact hdiff (hq₁.trans hq₂.symm)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.head?_eq_some_head hlk,
        List.getLast?_eq_some_getLast hlk, Option.some.injEq] at hq₁ hq₂
      exact hdiff (hq₂.trans hq₁.symm)
    · exact hne rfl

/- Pure-`ℕ` Inequalities for `(5/3)`-Density Maximizers -/

lemma mul_le_mul_of_pow_three_mul_pow_five_le {a m x k : ℕ} (hx : x ≤ k)
    (h : a ^ 3 * k ^ 5 ≤ m ^ 3 * x ^ 5) :
    k * a ≤ m * x := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hx2 : x ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hx 2
    have hcube : k ^ 2 * (k * a) ^ 3 ≤ k ^ 2 * (m * x) ^ 3 := by
      calc k ^ 2 * (k * a) ^ 3
        _ = a ^ 3 * k ^ 5 := by ring
        _ ≤ m ^ 3 * x ^ 5 := h
        _ = (m * x) ^ 3 * x ^ 2 := by ring
        _ ≤ (m * x) ^ 3 * k ^ 2 := Nat.mul_le_mul_left _ hx2
        _ = k ^ 2 * (m * x) ^ 3 := by ring
    have hle := Nat.le_of_mul_le_mul_left hcube (by positivity)
    exact (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp hle

lemma three_mul_le_two_mul_of_pow_three_mul_pow_five_le {a m x k : ℕ} (hx : 2 * x ≤ k)
    (h : a ^ 3 * k ^ 5 ≤ m ^ 3 * x ^ 5) :
    3 * k * a ≤ 2 * m * x := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hx2 : 27 * x ^ 2 ≤ 8 * k ^ 2 := by nlinarith [sq_nonneg x]
    have hcube : k ^ 2 * (3 * k * a) ^ 3 ≤ k ^ 2 * (2 * m * x) ^ 3 := by
      calc k ^ 2 * (3 * k * a) ^ 3
        _ = 27 * (a ^ 3 * k ^ 5) := by ring
        _ ≤ 27 * (m ^ 3 * x ^ 5) := Nat.mul_le_mul_left 27 h
        _ = m ^ 3 * x ^ 3 * (27 * x ^ 2) := by ring
        _ ≤ m ^ 3 * x ^ 3 * (8 * k ^ 2) := Nat.mul_le_mul_left _ hx2
        _ = k ^ 2 * (2 * m * x) ^ 3 := by ring
    have hle := Nat.le_of_mul_le_mul_left hcube (by positivity)
    exact (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp hle

lemma four_pow_mul_le_of_pow_three_mul_pow_five_le {a m x k r : ℕ}
    (hx : 8 ^ r * x ≤ k) (h : a ^ 3 * k ^ 5 ≤ m ^ 3 * x ^ 5) :
    4 ^ r * k * a ≤ m * x := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hpow : (4 ^ r) ^ 3 * x ^ 2 ≤ k ^ 2 := by
      have h1 : (4 ^ r) ^ 3 = (8 ^ r) ^ 2 := by
        calc (4 ^ r) ^ 3 = (4 ^ 3) ^ r := by rw [← pow_mul, mul_comm, pow_mul]
          _ = (8 ^ 2) ^ r := by norm_num
          _ = (8 ^ r) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      rw [h1, ← mul_pow]
      exact Nat.pow_le_pow_left hx 2
    have hcube : k ^ 2 * (4 ^ r * k * a) ^ 3 ≤ k ^ 2 * (m * x) ^ 3 := by
      calc k ^ 2 * (4 ^ r * k * a) ^ 3
        _ = (4 ^ r) ^ 3 * (a ^ 3 * k ^ 5) := by ring
        _ ≤ (4 ^ r) ^ 3 * (m ^ 3 * x ^ 5) := Nat.mul_le_mul_left _ h
        _ = m ^ 3 * x ^ 3 * ((4 ^ r) ^ 3 * x ^ 2) := by ring
        _ ≤ m ^ 3 * x ^ 3 * k ^ 2 := Nat.mul_le_mul_left _ hpow
        _ = k ^ 2 * (m * x) ^ 3 := by ring
    have hle := Nat.le_of_mul_le_mul_left hcube (by positivity)
    exact (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp hle

/- Graph-Level `(5/3)`-Maximizer Properties and Greedy `B`-Closure -/

open scoped Classical in
lemma sum_neighborFinset_inter_comm [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y : Finset V) :
    ∑ x ∈ X, (G.neighborFinset x ∩ Y).card = ∑ y ∈ Y, (G.neighborFinset y ∩ X).card := by
  have hrew : ∀ (A B : Finset V) (a : V),
      (G.neighborFinset a ∩ B).card = ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    intro A B a
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext b
    simp [Finset.mem_inter, mem_neighborFinset, and_comm]
  simp_rw [hrew X Y, hrew Y X]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl (fun x _ ↦ ?_))
  simp [G.adj_comm]

open scoped Classical in
lemma sum_neighborFinset_inter_union_disjoint [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {X Y : Finset V} (hXY : Disjoint X Y) :
    ∑ z ∈ X ∪ Y, (G.neighborFinset z ∩ (X ∪ Y)).card =
      ∑ x ∈ X, (G.neighborFinset x ∩ X).card +
      ∑ y ∈ Y, (G.neighborFinset y ∩ Y).card +
      2 * ∑ x ∈ X, (G.neighborFinset x ∩ Y).card := by
  have hsplit : ∀ z : V,
      (G.neighborFinset z ∩ (X ∪ Y)).card =
        (G.neighborFinset z ∩ X).card + (G.neighborFinset z ∩ Y).card := by
    intro z
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hXY
  simp_rw [hsplit]
  rw [Finset.sum_union hXY, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_neighborFinset_inter_comm G Y X]
  ring

open scoped Classical in
lemma min_degree_of_five_thirds_maximizer [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {W : Finset V}
    (hmax : ∀ A ⊆ W,
      (∑ x ∈ A, (G.neighborFinset x ∩ A).card) ^ 3 * W.card ^ 5 ≤
        (∑ w ∈ W, (G.neighborFinset w ∩ W).card) ^ 3 * A.card ^ 5)
    {v : V} (hv : v ∈ W) :
    ∑ w ∈ W, (G.neighborFinset w ∩ W).card ≤
      2 * W.card * (G.neighborFinset v ∩ W).card := by
  let A := W.erase v
  have hAW : A ⊆ W := Finset.erase_subset v W
  have hvA : v ∉ A := Finset.notMem_erase v W
  have hins : insert v A = W := Finset.insert_erase hv
  have hcardA : A.card = W.card - 1 := Finset.card_erase_of_mem hv
  have hleA : A.card ≤ W.card := Finset.card_le_card hAW
  have hmul := mul_le_mul_of_pow_three_mul_pow_five_le hleA (hmax A hAW)
  have hsum := sum_neighborFinset_inter_insert G A hvA
  rw [hins] at hsum
  have hsub : G.neighborFinset v ∩ A ⊆ G.neighborFinset v ∩ W :=
    Finset.inter_subset_inter_left hAW
  have hdeg_le : (G.neighborFinset v ∩ A).card ≤ (G.neighborFinset v ∩ W).card :=
    Finset.card_le_card hsub
  have hW_pos : 1 ≤ W.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hcard_mul : ( ∑ w ∈ W, (G.neighborFinset w ∩ W).card ) * A.card +
      ∑ w ∈ W, (G.neighborFinset w ∩ W).card =
      ( ∑ w ∈ W, (G.neighborFinset w ∩ W).card ) * W.card := by
    rw [← Nat.mul_add_one, hcardA, Nat.sub_add_cancel hW_pos]
  nlinarith

open scoped Classical in
lemma cut_expansion_of_five_thirds_maximizer [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {W : Finset V}
    (hmax : ∀ A ⊆ W,
      (∑ x ∈ A, (G.neighborFinset x ∩ A).card) ^ 3 * W.card ^ 5 ≤
        (∑ w ∈ W, (G.neighborFinset w ∩ W).card) ^ 3 * A.card ^ 5)
    {X : Finset V} (hXW : X ⊆ W) (hX_card : 2 * X.card ≤ W.card) :
    (∑ w ∈ W, (G.neighborFinset w ∩ W).card) * X.card ≤
      6 * W.card * ∑ x ∈ X, (G.neighborFinset x ∩ (W \ X)).card := by
  have hYW : W \ X ⊆ W := Finset.sdiff_subset
  have hXY : Disjoint X (W \ X) := disjoint_sdiff_self_right
  have hunion : X ∪ (W \ X) = W := Finset.union_sdiff_of_subset hXW
  have hsplit := sum_neighborFinset_inter_union_disjoint G hXY
  rw [hunion] at hsplit
  have h1 := three_mul_le_two_mul_of_pow_three_mul_pow_five_le hX_card (hmax X hXW)
  have h2 := mul_le_mul_of_pow_three_mul_pow_five_le (Finset.card_le_card hYW) (hmax (W \ X) hYW)
  have hsum_card : X.card + (W \ X).card = W.card := by
    rw [← Finset.card_union_of_disjoint hXY, hunion]
  have hmul_card : (∑ w ∈ W, (G.neighborFinset w ∩ W).card) * X.card +
      (∑ w ∈ W, (G.neighborFinset w ∩ W).card) * (W \ X).card =
      (∑ w ∈ W, (G.neighborFinset w ∩ W).card) * W.card := by
    rw [← Nat.mul_add, hsum_card]
  have hmul_split := congrArg (3 * W.card * ·) hsplit
  linarith

open scoped Classical in
/-- 5-Line Global Independent-Set Halving Lemma for `(5/3)`-Maximizers:
If `I` is an independent set in `G` and `W` is a `(5/3)`-maximizer with positive internal weight,
then `W.card ≤ 16 * (W \ I).card`. -/
lemma card_le_sixteen_mul_sdiff_of_indep [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {I W : Finset V}
    (hindep : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b)
    (hm_pos : 0 < ∑ w ∈ W, (G.neighborFinset w ∩ W).card)
    (hmax : ∀ A ⊆ W,
      (∑ x ∈ A, (G.neighborFinset x ∩ A).card) ^ 3 * W.card ^ 5 ≤
        (∑ w ∈ W, (G.neighborFinset w ∩ W).card) ^ 3 * A.card ^ 5) :
    W.card ≤ 16 * (W \ I).card := by
  let X := W ∩ I
  let Y := W \ I
  have hXY_union : X ∪ Y = W := by
    ext w
    simp only [X, Y, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro w hwX hwY
    exact (Finset.mem_sdiff.mp hwY).2 (Finset.mem_inter.mp hwX).2
  have hW_card : W.card = X.card + Y.card := by
    rw [← hXY_union, Finset.card_union_of_disjoint hXY_disj]
  change W.card ≤ 16 * Y.card
  by_cases hle : X.card ≤ Y.card
  · omega
  · obtain ⟨X', hX'X, hX'_card⟩ := Finset.exists_subset_card_eq (by omega : Y.card ≤ X.card)
    let A := X' ∪ Y
    have hAW : A ⊆ W := by
      rw [← hXY_union]
      exact Finset.union_subset_union hX'X Finset.Subset.rfl
    have hX'Y : Disjoint X' Y := Disjoint.mono_left hX'X hXY_disj
    have hA_card : A.card = 2 * Y.card := by
      rw [Finset.card_union_of_disjoint hX'Y, hX'_card]
      ring
    set m := ∑ w ∈ W, (G.neighborFinset w ∩ W).card
    have hdeg_X' : ∀ x ∈ X', m ≤ 2 * W.card * (G.neighborFinset x ∩ A).card := by
      intro x hx
      have hxX : x ∈ X := hX'X hx
      have hxW : x ∈ W := (Finset.mem_inter.mp hxX).1
      have hxI : x ∈ I := (Finset.mem_inter.mp hxX).2
      have hmin : m ≤ 2 * W.card * (G.neighborFinset x ∩ W).card :=
        min_degree_of_five_thirds_maximizer G hmax hxW
      have hsub : G.neighborFinset x ∩ W ⊆ G.neighborFinset x ∩ A := by
        intro z hz
        rw [Finset.mem_inter, mem_neighborFinset] at hz ⊢
        refine ⟨hz.1, Finset.mem_union.mpr (Or.inr ?_)⟩
        rw [Finset.mem_sdiff]
        exact ⟨hz.2, fun hzI ↦ hindep x hxI z hzI hz.1⟩
      have hcard := Finset.card_le_card hsub
      nlinarith
    have hsum_X' : Y.card * m ≤ 2 * W.card * ∑ x ∈ A, (G.neighborFinset x ∩ A).card := by
      have h1 : ∑ _x ∈ X', m ≤ ∑ x ∈ X', (2 * W.card * (G.neighborFinset x ∩ A).card) :=
        Finset.sum_le_sum hdeg_X'
      simp only [Finset.sum_const, smul_eq_mul, hX'_card, ← Finset.mul_sum] at h1
      have h2 : ∑ x ∈ X', (G.neighborFinset x ∩ A).card ≤ ∑ x ∈ A, (G.neighborFinset x ∩ A).card :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
      nlinarith
    have hY_pos : 0 < Y.card := by
      by_contra hY0
      have hY_empty : Y = ∅ := Finset.card_eq_zero.mp (by omega)
      have hWX : W ⊆ I := by
        intro w hw
        by_contra hwI
        have hwY : w ∈ Y := Finset.mem_sdiff.mpr ⟨hw, hwI⟩
        rw [hY_empty] at hwY
        exact Finset.notMem_empty w hwY
      have hm0 : m = 0 := by
        rw [Finset.sum_eq_zero_iff]
        intro w hw
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [Finset.mem_inter, mem_neighborFinset] at hz
        exact hindep w (hWX hw) z (hWX hz.2) hz.1
      omega
    have hmaxA : (∑ x ∈ A, (G.neighborFinset x ∩ A).card) ^ 3 * W.card ^ 5 ≤
        m ^ 3 * A.card ^ 5 := hmax A hAW
    rw [hA_card] at hmaxA
    have hpos : 0 < m ^ 3 * Y.card ^ 3 :=
      Nat.mul_pos (Nat.pow_pos hm_pos) (Nat.pow_pos hY_pos)
    have hcube : (m ^ 3 * Y.card ^ 3) * W.card ^ 2 ≤ (m ^ 3 * Y.card ^ 3) * (16 * Y.card) ^ 2 := by
      calc (m ^ 3 * Y.card ^ 3) * W.card ^ 2
        _ = (Y.card * m) ^ 3 * W.card ^ 2 := by ring
        _ ≤ (2 * W.card * ∑ x ∈ A, (G.neighborFinset x ∩ A).card) ^ 3 * W.card ^ 2 :=
          Nat.mul_le_mul_right (W.card ^ 2) (Nat.pow_le_pow_left hsum_X' 3)
        _ = 8 * ((∑ x ∈ A, (G.neighborFinset x ∩ A).card) ^ 3 * W.card ^ 5) := by ring
        _ ≤ 8 * (m ^ 3 * (2 * Y.card) ^ 5) := Nat.mul_le_mul_left 8 hmaxA
        _ = (m ^ 3 * Y.card ^ 3) * (16 * Y.card) ^ 2 := by ring
    have hsq := Nat.le_of_mul_le_mul_left hcube hpos
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq

open scoped Classical in
/-- Greedy `B`-closure inside a `(5/3)`-maximizer `W`: for any `S₀ ⊆ W` with
`512 * (2 * S₀.card + 1) ≤ W.card` and `B = m / (16 * W.card)`, there exists `S₁ ⊆ W` containing
`S₀` with `7 * (S₁.card - S₀.card) ≤ S₀.card`, `4 * w_G(S₁) ≤ (B + 1) * S₁.card`, and every
`z ∈ W \ S₁` having at most `B` neighbors in `S₁`. -/
lemma exists_closure_of_five_thirds_maximizer [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {W S₀ : Finset V} (hS₀W : S₀ ⊆ W)
    (hS₀_small : 512 * (2 * S₀.card + 1) ≤ W.card)
    (hmax : ∀ A ⊆ W,
      (∑ x ∈ A, (G.neighborFinset x ∩ A).card) ^ 3 * W.card ^ 5 ≤
        (∑ w ∈ W, (G.neighborFinset w ∩ W).card) ^ 3 * A.card ^ 5) :
    let B := (∑ w ∈ W, (G.neighborFinset w ∩ W).card) / (16 * W.card)
    ∃ S₁ ⊆ W, S₀ ⊆ S₁ ∧
      7 * (S₁.card - S₀.card) ≤ S₀.card ∧
      4 * ∑ x ∈ S₁, (G.neighborFinset x ∩ S₁).card ≤ (B + 1) * S₁.card ∧
      ∀ z ∈ W \ S₁, (G.neighborFinset z ∩ S₁).card ≤ B := by
  intro B
  let m := ∑ w ∈ W, (G.neighborFinset w ∩ W).card
  have hupper : ∀ S ⊆ W, S.card ≤ 2 * S₀.card + 1 →
      4 * ∑ x ∈ S, (G.neighborFinset x ∩ S).card ≤ (B + 1) * S.card := by
    intro S hSW hScard
    have h512 : 8 ^ 3 * S.card ≤ W.card := by
      calc 8 ^ 3 * S.card = 512 * S.card := by norm_num
        _ ≤ 512 * (2 * S₀.card + 1) := Nat.mul_le_mul_left 512 hScard
        _ ≤ W.card := hS₀_small
    have h64 := four_pow_mul_le_of_pow_three_mul_pow_five_le (r := 3) h512 (hmax S hSW)
    have hW_pos : 0 < W.card := by omega
    have hlt_div : m < (B + 1) * (16 * W.card) := by
      calc m < m / (16 * W.card) * (16 * W.card) + 16 * W.card :=
            Nat.lt_div_mul_add (by positivity : 0 < 16 * W.card)
        _ = (B + 1) * (16 * W.card) := by ring
    have hmul : (16 * W.card) * (4 * ∑ x ∈ S, (G.neighborFinset x ∩ S).card) ≤
        (16 * W.card) * ((B + 1) * S.card) := by
      calc (16 * W.card) * (4 * ∑ x ∈ S, (G.neighborFinset x ∩ S).card)
        _ = 4 ^ 3 * W.card * ∑ x ∈ S, (G.neighborFinset x ∩ S).card := by ring
        _ ≤ m * S.card := h64
        _ ≤ ((B + 1) * (16 * W.card)) * S.card := Nat.mul_le_mul_right S.card (le_of_lt hlt_div)
        _ = (16 * W.card) * ((B + 1) * S.card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  by_contra! hno
  have hstep : ∀ j ≤ S₀.card + 1, ∃ S₁ ⊆ W, S₀ ⊆ S₁ ∧ S₁.card = S₀.card + j ∧
      2 * j * (B + 1) ≤ ∑ x ∈ S₁, (G.neighborFinset x ∩ S₁).card := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨S₀, hS₀W, Finset.Subset.rfl, by omega, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨S₁, hS₁W, hS₀S₁, hcard, hsum⟩ := ih (by omega)
      have h7 : 7 * (S₁.card - S₀.card) ≤ S₀.card := by
        by_contra h7_gt
        have hup := hupper S₁ hS₁W (by omega)
        have h1 : (B + 1) * (8 * j) ≤ (B + 1) * (S₀.card + j) := by
          calc (B + 1) * (8 * j)
            _ = 4 * (2 * j * (B + 1)) := by ring
            _ ≤ 4 * ∑ x ∈ S₁, (G.neighborFinset x ∩ S₁).card := Nat.mul_le_mul_left 4 hsum
            _ ≤ (B + 1) * S₁.card := hup
            _ = (B + 1) * (S₀.card + j) := by rw [hcard]
        have h2 := Nat.le_of_mul_le_mul_left h1 (by positivity : 0 < B + 1)
        omega
      have hup₁ := hupper S₁ hS₁W (by omega)
      obtain ⟨z, hzW, hz_gt⟩ := hno S₁ hS₁W hS₀S₁ h7 hup₁
      have hz_in_W : z ∈ W := (Finset.mem_sdiff.mp hzW).1
      have hz_not_S₁ : z ∉ S₁ := (Finset.mem_sdiff.mp hzW).2
      refine ⟨insert z S₁, Finset.insert_subset_iff.mpr ⟨hz_in_W, hS₁W⟩,
        hS₀S₁.trans (Finset.subset_insert z S₁),
        by rw [Finset.card_insert_of_notMem hz_not_S₁, hcard]; omega, ?_⟩
      rw [sum_neighborFinset_inter_insert G S₁ hz_not_S₁]
      nlinarith
  obtain ⟨S₁, hS₁W, _, hcard, hsum⟩ := hstep (S₀.card + 1) le_rfl
  have hup := hupper S₁ hS₁W (by omega)
  have h1 : (B + 1) * (8 * (S₀.card + 1)) ≤ (B + 1) * (2 * S₀.card + 1) := by
    calc (B + 1) * (8 * (S₀.card + 1))
      _ = 4 * (2 * (S₀.card + 1) * (B + 1)) := by ring
      _ ≤ 4 * ∑ x ∈ S₁, (G.neighborFinset x ∩ S₁).card := Nat.mul_le_mul_left 4 hsum
      _ ≤ (B + 1) * S₁.card := hup
      _ = (B + 1) * (2 * S₀.card + 1) := by rw [hcard]; ring
  have h2 := Nat.le_of_mul_le_mul_left h1 (by positivity : 0 < B + 1)
  omega

/- Bipartite Path Endpoint Trimming -/

/-- Drops the head of `l` if it belongs to `X`. -/
def dropHeadIf [DecidableEq V] (X : Finset V) : List V → List V
  | [] => []
  | x :: xs => if x ∈ X then xs else x :: xs

/-- The edge dropped by `dropHeadIf X l` (if any). -/
def droppedHeadEdge [DecidableEq V] (X : Finset V) : List V → Finset (Sym2 V)
  | x :: y :: _ => if x ∈ X then {s(x, y)} else ∅
  | _ => ∅

lemma droppedHeadEdge_card_le_one [DecidableEq V] (X : Finset V) (l : List V) :
    (droppedHeadEdge X l).card ≤ 1 := by
  match l with
  | [] => simp [droppedHeadEdge]
  | [_] => simp [droppedHeadEdge]
  | x :: y :: _ =>
    dsimp [droppedHeadEdge]
    split_ifs <;> simp

lemma isConsecPair_iff_mem_droppedHeadEdge_or [DecidableEq V] (X : Finset V) (l : List V)
    (e : Sym2 V) :
    IsConsecPair l e ↔ e ∈ droppedHeadEdge X l ∨ IsConsecPair (dropHeadIf X l) e := by
  match l with
  | [] =>
    simp only [droppedHeadEdge, Finset.notMem_empty, dropHeadIf, false_or]
  | [x] =>
    simp only [droppedHeadEdge, Finset.notMem_empty, dropHeadIf, false_or]
    split_ifs with hx
    · constructor <;> (rintro ⟨j, hj, _⟩; simp at hj)
    · rfl
  | x :: y :: xs =>
    dsimp [droppedHeadEdge, dropHeadIf]
    split_ifs with hx
    · rw [Finset.mem_singleton]
      constructor
      · rintro ⟨j, hj, rfl⟩
        cases j with
        | zero => exact Or.inl rfl
        | succ j' =>
          simp only [List.length_cons] at hj
          exact Or.inr ⟨j', by simp only [List.length_cons]; omega, rfl⟩
      · rintro (rfl | ⟨j', hj', rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · simp only [List.length_cons] at hj'
          exact ⟨j' + 1, by simp only [List.length_cons]; omega, rfl⟩
    · simp

lemma dropHeadIf_sublist [DecidableEq V] (X : Finset V) (l : List V) :
    (dropHeadIf X l).Sublist l := by
  match l with
  | [] => simp [dropHeadIf]
  | x :: xs =>
    dsimp [dropHeadIf]
    split_ifs
    · exact List.sublist_cons_self x xs
    · exact List.Sublist.refl _

lemma length_dropHeadIf_le [DecidableEq V] (X : Finset V) (l : List V) :
    (dropHeadIf X l).length ≤ l.length :=
  (dropHeadIf_sublist X l).length_le

lemma dropHeadIf_nodup [DecidableEq V] (X : Finset V) {l : List V} (h : l.Nodup) :
    (dropHeadIf X l).Nodup :=
  h.sublist (dropHeadIf_sublist X l)

lemma dropHeadIf_isChain [DecidableEq V] {R : V → V → Prop} (X : Finset V) {l : List V}
    (h : l.IsChain R) :
    (dropHeadIf X l).IsChain R := by
  match l with
  | [] => exact h
  | x :: xs =>
    dsimp [dropHeadIf]
    split_ifs
    · exact List.IsChain.tail h
    · exact h

lemma head_dropHeadIf_mem_and_getLast_eq [DecidableEq V] {X Y : Finset V} (hXY : Disjoint X Y)
    {l : List V} (hlen : 2 ≤ l.length)
    (hbip : l.IsChain (fun a b ↦ (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X))) :
    ∃ hl' : dropHeadIf X l ≠ [],
      (dropHeadIf X l).head hl' ∈ Y ∧
      (dropHeadIf X l).getLast hl' = l.getLast (List.ne_nil_of_length_pos (by omega)) := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | x :: y :: xs =>
    have hrel : (x ∈ X ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ X) := by
      rw [List.isChain_cons_cons] at hbip
      exact hbip.1
    by_cases hx : x ∈ X <;> simp only [dropHeadIf, hx, ↓reduceIte]
    · refine ⟨List.cons_ne_nil y xs, ?_, ?_⟩
      · rcases hrel with ⟨_, hy⟩ | ⟨hxY, _⟩
        · exact hy
        · exact absurd hxY (Finset.disjoint_left.mp hXY hx)
      · symm
        exact List.getLast_cons (List.cons_ne_nil y xs)
    · refine ⟨List.cons_ne_nil x (y :: xs), ?_, trivial⟩
      rcases hrel with ⟨hxX, _⟩ | ⟨hxY, _⟩
      · exact absurd hxX hx
      · exact hxY

/-- Trims the first and last vertices of `l` if they belong to `X`. -/
def trimEndsIf [DecidableEq V] (X : Finset V) (l : List V) : List V :=
  (dropHeadIf X (dropHeadIf X l).reverse).reverse

/-- The set of at most `2` edges dropped from `l` by `trimEndsIf X l`. -/
def droppedEdges [DecidableEq V] (X : Finset V) (l : List V) : Finset (Sym2 V) :=
  droppedHeadEdge X l ∪ droppedHeadEdge X (dropHeadIf X l).reverse

lemma droppedEdges_card_le_two [DecidableEq V] (X : Finset V) (l : List V) :
    (droppedEdges X l).card ≤ 2 := by
  calc (droppedEdges X l).card
    _ ≤ (droppedHeadEdge X l).card + (droppedHeadEdge X (dropHeadIf X l).reverse).card :=
      Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (droppedHeadEdge_card_le_one X l)
      (droppedHeadEdge_card_le_one X (dropHeadIf X l).reverse)
    _ = 2 := rfl

lemma isConsecPair_iff_mem_droppedEdges_or [DecidableEq V] (X : Finset V) (l : List V)
    (e : Sym2 V) :
    IsConsecPair l e ↔ e ∈ droppedEdges X l ∨ IsConsecPair (trimEndsIf X l) e := by
  rw [droppedEdges, Finset.mem_union, trimEndsIf, isConsecPair_reverse_iff,
    isConsecPair_iff_mem_droppedHeadEdge_or X l, ← isConsecPair_reverse_iff (l := dropHeadIf X l),
    isConsecPair_iff_mem_droppedHeadEdge_or X (dropHeadIf X l).reverse, or_assoc]

lemma trimEndsIf_nodup [DecidableEq V] (X : Finset V) {l : List V} (h : l.Nodup) :
    (trimEndsIf X l).Nodup :=
  List.nodup_reverse.mpr (dropHeadIf_nodup X (List.nodup_reverse.mpr (dropHeadIf_nodup X h)))

lemma mem_trimEndsIf [DecidableEq V] {X : Finset V} {l : List V} {v : V}
    (hv : v ∈ trimEndsIf X l) : v ∈ l := by
  rw [trimEndsIf, List.mem_reverse] at hv
  have hv1 := (dropHeadIf_sublist X (dropHeadIf X l).reverse).subset hv
  rw [List.mem_reverse] at hv1
  exact (dropHeadIf_sublist X l).subset hv1

lemma trimEndsIf_isChain [DecidableEq V] {R : V → V → Prop} (hsym : ∀ a b, R a b → R b a)
    (X : Finset V) {l : List V} (h : l.IsChain R) :
    (trimEndsIf X l).IsChain R := by
  have h1 : (dropHeadIf X l).IsChain R := dropHeadIf_isChain X h
  have h2 : (dropHeadIf X l).reverse.IsChain R :=
    List.isChain_reverse.mpr (h1.imp (fun a b hab ↦ hsym a b hab))
  have h3 : (dropHeadIf X (dropHeadIf X l).reverse).IsChain R := dropHeadIf_isChain X h2
  exact List.isChain_reverse.mpr (h3.imp (fun a b hab ↦ hsym a b hab))

lemma head_and_getLast_trimEndsIf_mem [DecidableEq V] {X Y : Finset V} (hXY : Disjoint X Y)
    {l : List V} (hlen : 2 ≤ (trimEndsIf X l).length)
    (hbip : l.IsChain (fun a b ↦ (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X))) :
    let hl' := List.ne_nil_of_length_pos (by omega : 0 < (trimEndsIf X l).length)
    (trimEndsIf X l).head hl' ∈ Y ∧ (trimEndsIf X l).getLast hl' ∈ Y := by
  intro hl'
  have hl₂_len : 2 ≤ (dropHeadIf X (dropHeadIf X l).reverse).length := by
    simpa [trimEndsIf] using hlen
  have hl₁_rev_len : 2 ≤ (dropHeadIf X l).reverse.length :=
    hl₂_len.trans (length_dropHeadIf_le X (dropHeadIf X l).reverse)
  have hl₁_len : 2 ≤ (dropHeadIf X l).length := by simpa using hl₁_rev_len
  have hl_len : 2 ≤ l.length := hl₁_len.trans (length_dropHeadIf_le X l)
  obtain ⟨hl₁_ne, hhead₁, _⟩ := head_dropHeadIf_mem_and_getLast_eq hXY hl_len hbip
  have hbip₁ : (dropHeadIf X l).reverse.IsChain (fun a b ↦ (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)) := by
    rw [List.isChain_reverse]
    exact (dropHeadIf_isChain X hbip).imp (fun a b h ↦ by tauto)
  obtain ⟨hl₂_ne, hhead₂, hlast₂⟩ := head_dropHeadIf_mem_and_getLast_eq hXY hl₁_rev_len hbip₁
  have hhead_eq : (trimEndsIf X l).head hl' =
      (dropHeadIf X (dropHeadIf X l).reverse).getLast hl₂_ne := by
    unfold trimEndsIf
    exact List.head_reverse _
  have hlast_eq : (trimEndsIf X l).getLast hl' =
      (dropHeadIf X (dropHeadIf X l).reverse).head hl₂_ne := by
    unfold trimEndsIf
    exact List.getLast_reverse _
  rw [hhead_eq, hlast₂, List.getLast_reverse, hlast_eq]
  exact ⟨hhead₁, hhead₂⟩

lemma two_le_length_of_isConsecPair {l : List V} {e : Sym2 V} (h : IsConsecPair l e) :
    2 ≤ l.length := by
  rcases h with ⟨i, hi, _⟩
  omega

open scoped Classical in
/-- Eliminates a bipartite subgraph `G₁ ≤ G` between disjoint sets `X` and `Y` by decomposing `G₁`
into an acyclic forest `F` (`≤ (X ∪ Y).card` single edges), at most `2 * (X ∪ Y).card` dropped
endpoint edges `F_drop`, and `t' ≤ (X ∪ Y).card` trimmed simple paths `L'` whose endpoints all lie
in `Y`, then closing all `t'` paths through a connector set `U` (`Disjoint (X ∪ Y) U`), leaving a
residual graph `G_final ≤ G \ G₁` and using at most `4 * (X ∪ Y).card` cycles and single edges.
Crucially, vertices in `X` do not need any neighbors in `U`, and vertices `y ∈ Y` only need
`d₀ + G₁.degree y ≤ (U.filter (fun z ↦ G.Adj y z)).card + 2`. -/
theorem exists_le_sdiff_and_decomposition_of_bipartite_closing [Fintype V] [DecidableEq V]
    (G G₁ : SimpleGraph V) (hG₁ : G₁ ≤ G)
    (X Y U : Finset V) (hXY : Disjoint X Y) (hSU : Disjoint (X ∪ Y) U)
    (hG₁_bip : ∀ a b : V, G₁.Adj a b → (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X))
    (F_U : SimpleGraph V) (hF_U_supp : ∀ a b, F_U.Adj a b → a ∈ U ∧ b ∈ U)
    (B B_D s δ r d₀ M_edges : ℕ)
    (hexp : ∀ A ⊆ U, 2 * A.card ≤ U.card →
      s * A.card ≤ ∑ z ∈ A, (F_U.neighborFinset z ∩ (U \ A)).card)
    (hsparse_D : ∀ D ⊆ U, D.card = B_D + 1 →
      ∑ w ∈ D, (F_U.neighborFinset w ∩ D).card ≤ D.card * B)
    (hM_edges : 4 * M_edges < (B_D + 1) * (B + 2))
    (hδ : B + δ ≤ s)
    (hr : U.card < 2 * (r * δ + 1))
    (hd₀ : B_D + 2 ≤ d₀)
    (hedges : (F_U \ G).edgeFinset.card + (X ∪ Y).card * (2 * r) ≤ M_edges)
    (hbridge : ∀ y ∈ Y, 0 < G₁.degree y →
      d₀ + G₁.degree y ≤ (U.filter (fun z ↦ G.Adj y z)).card + 2) :
    ∃ G_final : SimpleGraph V,
      G_final ≤ G ∧
      G_final ≤ G \ G₁ ∧
      (F_U \ G_final).edgeFinset.card ≤ M_edges ∧
      ((G \ G₁) \ G_final).edgeFinset.card ≤ (X ∪ Y).card * (2 * r + 2) ∧
      (∀ (D' : Finset G_final.Subgraph),
        (∀ K ∈ D', IsCycleOrEdge K.coe) → IsDecomposition G_final D' →
        ∃ D : Finset G.Subgraph,
          (∀ K ∈ D, IsCycleOrEdge K.coe) ∧
          IsDecomposition G D ∧
          D.card ≤ D'.card + 4 * (X ∪ Y).card) := by
  have hS : ∀ v : V, v ∉ X ∪ Y → G₁.degree v = 0 := by
    intro v hv
    by_contra hpos
    obtain ⟨w, hw⟩ := (degree_pos_iff_exists_adj (G := G₁) (v := v)).mp (Nat.pos_of_ne_zero hpos)
    rcases hG₁_bip v w hw with ⟨hvX, _⟩ | ⟨hvY, _⟩
    · exact hv (Finset.mem_union_left Y hvX)
    · exact hv (Finset.mem_union_right X hvY)
  obtain ⟨F, t, L, hFG₁, hF_acyc, ht, hL, hsupp, _⟩ :=
    exists_isAcyclic_and_isPathDecomp_sdiff_le_two G₁ (X ∪ Y) hS
  have hFG : F ≤ G := hFG₁.trans hG₁
  have hF_supp : ∀ v : V, v ∉ X ∪ Y → F.degree v = 0 := by
    intro v hv
    have hle := SimpleGraph.degree_le_of_le hFG₁ (v := v)
    have h0 := hS v hv
    omega
  have hG₁_not_U : ∀ a b : V, b ∈ U → ¬ G₁.Adj a b := by
    intro a b hbU hadj₁
    have hbXY : b ∈ X ∪ Y := by
      rcases hG₁_bip a b hadj₁ with ⟨_, hbY⟩ | ⟨_, hbX⟩
      · exact Finset.mem_union_right X hbY
      · exact Finset.mem_union_left Y hbX
    exact Finset.disjoint_left.mp hSU hbXY hbU
  let S_idx : Finset (Fin t) :=
    Finset.univ.filter (fun i : Fin t ↦ 2 ≤ (trimEndsIf X (L i)).length)
  let t' := S_idx.card
  let e_idx : S_idx ≃ Fin t' := S_idx.equivFin
  have ht' : t' ≤ t := by
    calc S_idx.card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_univ S_idx
      _ = t := by simp
  let L' : Fin t' → List V := fun k ↦ trimEndsIf X (L (e_idx.symm k).1)
  have hlen' : ∀ k : Fin t', 2 ≤ (L' k).length :=
    fun k ↦ (Finset.mem_filter.mp (e_idx.symm k).2).2
  have hnodup' : ∀ k : Fin t', (L' k).Nodup :=
    fun k ↦ trimEndsIf_nodup X (hL.hnodup (e_idx.symm k).1)
  have hsupp' : ∀ k : Fin t', ∀ v ∈ L' k, v ∈ X ∪ Y :=
    fun k v hv ↦ hsupp (e_idx.symm k).1 v (mem_trimEndsIf hv)
  have hchain_GF : ∀ k : Fin t', (L' k).IsChain (fun a b ↦ (G₁ \ F).Adj a b) :=
    fun k ↦ trimEndsIf_isChain (fun _ _ h ↦ h.symm) X (hL.isChain (e_idx.symm k).1)
  have hchain_G₁ : ∀ k : Fin t', (L' k).IsChain (fun a b ↦ G₁.Adj a b) :=
    fun k ↦ (hchain_GF k).imp (fun _ _ h ↦ h.1)
  have hdisj' : ∀ k₁ k₂ : Fin t', ∀ e : Sym2 V,
      IsConsecPair (L' k₁) e → IsConsecPair (L' k₂) e → k₁ = k₂ := by
    intro k₁ k₂ e hc₁ hc₂
    have h1 : IsConsecPair (L (e_idx.symm k₁).1) e :=
      (isConsecPair_iff_mem_droppedEdges_or X _ e).mpr (Or.inr hc₁)
    have h2 : IsConsecPair (L (e_idx.symm k₂).1) e :=
      (isConsecPair_iff_mem_droppedEdges_or X _ e).mpr (Or.inr hc₂)
    have heq := hL.hdisj _ _ e h1 h2
    exact e_idx.symm.injective (Subtype.ext heq)
  let F_drop : SimpleGraph V := {
    Adj a b := (G₁ \ F).Adj a b ∧ ¬ ∃ k : Fin t', IsConsecPair (L' k) s(a, b)
    symm := ⟨fun a b h ↦ ⟨h.1.symm, fun ⟨k, hk⟩ ↦ h.2 ⟨k, isConsecPair_symm hk⟩⟩⟩
    loopless := ⟨fun a h ↦ (G₁ \ F).loopless.irrefl a h.1⟩
  }
  have hF_drop_le_G₁F : F_drop ≤ G₁ \ F := fun _ _ h ↦ h.1
  have hF_drop_le_GF : F_drop ≤ G \ F :=
    hF_drop_le_G₁F.trans (sdiff_le_sdiff_right hG₁)
  have hF_drop_card : F_drop.edgeFinset.card ≤ 2 * (X ∪ Y).card := by
    let E_drop : Finset (Sym2 V) := Finset.univ.biUnion (fun i : Fin t ↦ droppedEdges X (L i))
    have hsub : F_drop.edgeFinset ⊆ E_drop := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        obtain ⟨i, hi⟩ := (hL.hadj s(a, b)).mp he.1
        rcases (isConsecPair_iff_mem_droppedEdges_or X (L i) s(a, b)).mp hi with hdrop | htrim
        · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hdrop⟩
        · exfalso
          have hge2 : 2 ≤ (trimEndsIf X (L i)).length := two_le_length_of_isConsecPair htrim
          have hi_mem : i ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge2⟩
          let k : Fin t' := e_idx ⟨i, hi_mem⟩
          have hk_eq : (e_idx.symm k).1 = i := by simp [k]
          apply he.2
          refine ⟨k, ?_⟩
          dsimp [L']
          rwa [hk_eq]
    calc F_drop.edgeFinset.card
      _ ≤ E_drop.card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin t, (droppedEdges X (L i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin t, 2 := Finset.sum_le_sum (fun i _ ↦ droppedEdges_card_le_two X (L i))
      _ = 2 * t := by simp [mul_comm]
      _ ≤ 2 * (X ∪ Y).card := Nat.mul_le_mul_left 2 ht
  let G'' := (G \ F) \ F_drop
  have hchain'' : ∀ k : Fin t', (L' k).IsChain (fun a b ↦ G''.Adj a b) := by
    intro k
    rw [List.isChain_iff_getElem]
    intro j hj
    have hadj_GF := (List.isChain_iff_getElem.mp (hchain_GF k)) j hj
    have hconsec : IsConsecPair (L' k) s((L' k)[j]'(by omega), (L' k)[j + 1]'hj) := ⟨j, hj, rfl⟩
    refine ⟨⟨hG₁ hadj_GF.1, hadj_GF.2⟩, ?_⟩
    intro hdrop
    exact hdrop.2 ⟨k, hconsec⟩
  have hends'' : ∀ w : V, 0 < endCount L' w →
      d₀ + endCount L' w ≤ (U.filter (fun z ↦ G''.Adj w z)).card + 2 := by
    intro w hw_pos
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hw_pos
    rw [Finset.mem_filter] at hq
    rcases q with ⟨k, b⟩
    have hlk : L' k ≠ [] := List.ne_nil_of_length_pos (by have := hlen' k; omega)
    have hbip_i : (L (e_idx.symm k).1).IsChain
        (fun a b ↦ (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)) :=
      (hL.isChain (e_idx.symm k).1).imp (fun a b h ↦ hG₁_bip a b h.1)
    have h_ends_Y := head_and_getLast_trimEndsIf_mem hXY (hlen' k) hbip_i
    have hwY : w ∈ Y := by
      unfold endVert at hq
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, List.head?_eq_some_head hlk,
          Option.some.injEq] at hq
        rw [← hq.2]
        exact h_ends_Y.1
      · simp only [↓reduceIte, List.getLast?_eq_some_getLast hlk, Option.some.injEq] at hq
        rw [← hq.2]
        exact h_ends_Y.2
    have hG₁_pos : 0 < G₁.degree w := by
      rw [degree_pos_iff_exists_adj]
      exact ⟨_, (adjEndVert_mem_and_isConsecPair hlen' hchain_G₁ hq.2).1⟩
    have hbr := hbridge w hwY hG₁_pos
    have hle_deg : endCount L' w ≤ G₁.degree w :=
      endCount_le_degree hlen' hnodup' hchain_G₁ hdisj' w
    have hfilt_eq : U.filter (fun z ↦ G''.Adj w z) = U.filter (fun z ↦ G.Adj w z) := by
      ext z
      simp only [G'', Finset.mem_filter, sdiff_adj]
      refine ⟨fun h ↦ ⟨h.1, h.2.1.1⟩, fun h ↦ ⟨h.1, ⟨h.2, ?_⟩, ?_⟩⟩
      · intro hadjF
        exact hG₁_not_U w z h.1 (hFG₁ hadjF)
      · intro hadj_drop
        exact hG₁_not_U w z h.1 (hF_drop_le_G₁F hadj_drop).1
    rw [hfilt_eq]
    omega
  have hedges'' : (F_U \ G'').edgeFinset.card + t' * (2 * r) ≤ M_edges := by
    have heq : (F_U \ G'').edgeFinset = (F_U \ G).edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [G'', mem_edgeFinset, mem_edgeSet, sdiff_adj]
        refine ⟨fun h ↦ ⟨h.1, fun hadjG ↦ h.2 ⟨⟨hadjG, ?_⟩, ?_⟩⟩,
          fun h ↦ ⟨h.1, fun h' ↦ h.2 h'.1.1⟩⟩
        · intro hadjF
          exact hG₁_not_U a b (hF_U_supp a b h.1).2 (hFG₁ hadjF)
        · intro hadj_drop
          exact hG₁_not_U a b (hF_U_supp a b h.1).2 (hF_drop_le_G₁F hadj_drop).1
    rw [heq]
    have hmul : t' * (2 * r) ≤ (X ∪ Y).card * (2 * r) :=
      Nat.mul_le_mul_right (2 * r) (ht'.trans ht)
    omega
  have hrem'' : ∀ e ∈ G''.edgeSet,
      e ∈ (G \ G₁).edgeSet ∨ ∃ k : Fin t', IsConsecPair (L' k) e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [G'', mem_edgeSet, sdiff_adj] at he ⊢
      by_cases hadj₁ : G₁.Adj a b
      · right
        by_contra hno
        exact he.2 ⟨⟨hadj₁, he.1.2⟩, hno⟩
      · exact Or.inl ⟨he.1.1, hadj₁⟩
  have hnot_target'' : ∀ k : Fin t', ∀ e : Sym2 V,
      IsConsecPair (L' k) e → e ∉ (G \ G₁).edgeSet := by
    intro k e he hmem
    induction e using Sym2.ind with
    | _ a b =>
      have h1 : IsConsecPair (L (e_idx.symm k).1) s(a, b) :=
        (isConsecPair_iff_mem_droppedEdges_or X _ s(a, b)).mpr (Or.inr he)
      have hadj : s(a, b) ∈ (G₁ \ F).edgeSet := (hL.hadj s(a, b)).mpr ⟨_, h1⟩
      simp only [mem_edgeSet, sdiff_adj] at hadj hmem
      exact hmem.2 hadj.1
  have htarget_init'' : ((G \ G₁) \ G'').edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [G'', mem_edgeFinset, mem_edgeSet, sdiff_adj] at he
      exact he.2 ⟨⟨he.1.1, fun hadjF ↦ he.1.2 (hFG₁ hadjF)⟩,
        fun hadj_drop ↦ he.1.2 (hF_drop_le_G₁F hadj_drop).1⟩
  obtain ⟨G_final, hle_G'', hle_target, hfinal_edges, htarget_edges, hdecomp₀⟩ :=
    exists_le_sdiff_and_decomposition_of_path_family (X ∪ Y) U hSU F_U hF_U_supp
      B B_D s δ r d₀ M_edges hexp hsparse_D hM_edges hδ hr hd₀
      t' G'' (G \ G₁) L' hlen' hnodup' hsupp' hchain'' hdisj'
      (fun w hw ↦ by convert hends'' w hw) (by convert hedges'') hrem'' hnot_target''
  have htarget_edges' : ((G \ G₁) \ G_final).edgeFinset.card ≤
      ((G \ G₁) \ G'').edgeFinset.card + t' * (2 * r + 2) := by
    convert htarget_edges
  have hmul2 : t' * (2 * r + 2) ≤ (X ∪ Y).card * (2 * r + 2) :=
    Nat.mul_le_mul_right (2 * r + 2) (ht'.trans ht)
  refine ⟨G_final, hle_G''.trans (sdiff_le.trans sdiff_le), hle_target, hfinal_edges, by omega,
    fun D' hc' hd' ↦ ?_⟩
  obtain ⟨D₀, hc₀, hd₀_decomp, hcard₀⟩ := hdecomp₀ D' hc' hd'
  obtain ⟨D_drop, hc_drop, hd_drop, hcard_drop⟩ := exists_decomposition_edges F_drop
  have hcard_drop' : D_drop.card ≤ F_drop.edgeFinset.card := by convert hcard_drop
  obtain ⟨D₁, hc₁, hd₁, hcard₁⟩ :=
    exists_decomposition_le_sdiff hF_drop_le_GF hc_drop hd_drop hc₀ hd₀_decomp
  obtain ⟨D_F, hc_F, hd_F, hcard_F⟩ :=
    exists_decomposition_isAcyclic_of_support hF_acyc (X ∪ Y) hF_supp
  obtain ⟨D_out, hc_out, hd_out, hcard_out⟩ :=
    exists_decomposition_le_sdiff hFG hc_F hd_F hc₁ hd₁
  exact ⟨D_out, hc_out, hd_out, by omega⟩

open scoped Classical in
lemma sum_neighborFinset_inter_le_sq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (W : Finset V) :
    ∑ w ∈ W, (G.neighborFinset w ∩ W).card ≤ W.card ^ 2 := by
  calc ∑ w ∈ W, (G.neighborFinset w ∩ W).card
    _ ≤ ∑ _w ∈ W, W.card :=
      Finset.sum_le_sum (fun w _ ↦ Finset.card_le_card Finset.inter_subset_right)
    _ = W.card ^ 2 := by simp [sq]

open scoped Classical in
lemma mul_lt_of_five_thirds_dense [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {W : Finset V} {Γ : ℕ}
    (hdense : Γ * W.card ^ 5 < (∑ w ∈ W, (G.neighborFinset w ∩ W).card) ^ 3) :
    let B := (∑ w ∈ W, (G.neighborFinset w ∩ W).card) / (16 * W.card)
    Γ < W.card ∧
    Γ * W.card < 256 * (B + 1) ^ 2 ∧
    Γ * W.card ^ 2 < 4096 * (B + 1) ^ 3 := by
  intro B
  set m := ∑ w ∈ W, (G.neighborFinset w ∩ W).card
  set k := W.card
  change Γ * k ^ 5 < m ^ 3 at hdense
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0] at hdense
    simp at hdense
  have hk_pos : 0 < k := by
    by_contra hk0
    have hW : W = ∅ := Finset.card_eq_zero.mp (by omega)
    have h0 : m = 0 := by simp [m, hW]
    omega
  have hm_sq : m ≤ k ^ 2 := sum_neighborFinset_inter_le_sq G W
  have hm_div : m < 16 * k * (B + 1) := by
    have hlt : m < m / (16 * k) * (16 * k) + 16 * k :=
      Nat.lt_div_mul_add (by positivity : 0 < 16 * k)
    change m < B * (16 * k) + 16 * k at hlt
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : k ^ 5 * Γ < k ^ 5 * k := by
      calc k ^ 5 * Γ = Γ * k ^ 5 := by ring
        _ < m ^ 3 := hdense
        _ ≤ (k ^ 2) ^ 3 := Nat.pow_le_pow_left hm_sq 3
        _ = k ^ 5 * k := by ring
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
  · have h2 : k ^ 4 * (Γ * k) < k ^ 4 * (256 * (B + 1) ^ 2) := by
      calc k ^ 4 * (Γ * k) = Γ * k ^ 5 := by ring
        _ < m ^ 3 := hdense
        _ = m * m ^ 2 := by ring
        _ < (k ^ 2) * (16 * k * (B + 1)) ^ 2 :=
          Nat.mul_lt_mul_of_le_of_lt hm_sq (Nat.pow_lt_pow_left hm_div (by decide : 2 ≠ 0))
            (by positivity)
        _ = k ^ 4 * (256 * (B + 1) ^ 2) := by ring
    exact lt_of_mul_lt_mul_left h2 (Nat.zero_le _)
  · have h3 : k ^ 3 * (Γ * k ^ 2) < k ^ 3 * (4096 * (B + 1) ^ 3) := by
      calc k ^ 3 * (Γ * k ^ 2) = Γ * k ^ 5 := by ring
        _ < m ^ 3 := hdense
        _ < (16 * k * (B + 1)) ^ 3 := Nat.pow_lt_pow_left hm_div (by decide : 3 ≠ 0)
        _ = k ^ 3 * (4096 * (B + 1) ^ 3) := by ring
    exact lt_of_mul_lt_mul_left h3 (Nat.zero_le _)

lemma card_sdiff_filter_le_mul_le_sum {α : Type*} [DecidableEq α]
    (P : Finset α) (f : α → ℕ) (d : ℕ) :
    (d + 1) * (P.card - (P.filter (fun x ↦ f x ≤ d)).card) ≤ ∑ x ∈ P, f x := by
  have hcard : P.card - (P.filter (fun x ↦ f x ≤ d)).card =
      (P \ P.filter (fun x ↦ f x ≤ d)).card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x ↦ f x ≤ d) P)
    omega
  rw [hcard]
  calc (d + 1) * (P \ P.filter (fun x ↦ f x ≤ d)).card
    _ = ∑ _x ∈ P \ P.filter (fun x ↦ f x ≤ d), (d + 1) := by simp [mul_comm]
    _ ≤ ∑ x ∈ P \ P.filter (fun x ↦ f x ≤ d), f x := by
      refine Finset.sum_le_sum (fun x hx ↦ ?_)
      rw [Finset.mem_sdiff, Finset.mem_filter] at hx
      have hnot : ¬ f x ≤ d := fun h ↦ hx.2 ⟨hx.1, h⟩
      omega
    _ ≤ ∑ x ∈ P, f x := Finset.sum_le_sum_of_subset Finset.sdiff_subset

open scoped Classical in
lemma sum_neighborFinset_inter_le_two_mul_card_edgeFinset [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (W : Finset V) :
    ∑ w ∈ W, (H.neighborFinset w ∩ W).card ≤ 2 * H.edgeFinset.card := by
  calc ∑ w ∈ W, (H.neighborFinset w ∩ W).card
    _ ≤ ∑ w ∈ W, H.degree w := by
      refine Finset.sum_le_sum (fun w _ ↦ ?_)
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_le_card Finset.inter_subset_left
    _ ≤ ∑ v : V, H.degree v :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ W)
    _ = 2 * H.edgeFinset.card := sum_degrees_eq_twice_card_edges H

open scoped Classical in
lemma cut_expansion_of_two_closed [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {W U A : Finset V} (hUW : U ⊆ W) (hAU : A ⊆ U)
    (hA_half : 2 * A.card ≤ U.card)
    (hmax : ∀ X ⊆ W,
      (∑ x ∈ X, (G.neighborFinset x ∩ X).card) ^ 3 * W.card ^ 5 ≤
        (∑ w ∈ W, (G.neighborFinset w ∩ W).card) ^ 3 * X.card ^ 5)
    (hclosed : ∀ z ∈ U, (G.neighborFinset z ∩ (W \ U)).card ≤
      2 * ((∑ w ∈ W, (G.neighborFinset w ∩ W).card) / (16 * W.card))) :
    let B := (∑ w ∈ W, (G.neighborFinset w ∩ W).card) / (16 * W.card)
    2 * (B / 3) * A.card ≤ ∑ z ∈ A, (G.neighborFinset z ∩ (U \ A)).card := by
  intro B
  set m := ∑ w ∈ W, (G.neighborFinset w ∩ W).card
  by_cases hW0 : W.card = 0
  · have hW_empty : W = ∅ := Finset.card_eq_zero.mp hW0
    have hA_empty : A = ∅ := Finset.subset_empty.mp (hAU.trans (hUW.trans hW_empty.subset))
    simp [hA_empty]
  · have hW_pos : 0 < W.card := Nat.pos_of_ne_zero hW0
    have hAW : A ⊆ W := hAU.trans hUW
    have hA_half_W : 2 * A.card ≤ W.card :=
      hA_half.trans (Finset.card_le_card hUW)
    have hexp_W : m * A.card ≤ 6 * W.card * ∑ z ∈ A, (G.neighborFinset z ∩ (W \ A)).card :=
      cut_expansion_of_five_thirds_maximizer G hmax hAW hA_half_W
    have hsum_split : ∑ z ∈ A, (G.neighborFinset z ∩ (W \ A)).card ≤
        ∑ z ∈ A, (G.neighborFinset z ∩ (U \ A)).card + 2 * B * A.card := by
      have hpoint : ∀ z ∈ A, (G.neighborFinset z ∩ (W \ A)).card ≤
          (G.neighborFinset z ∩ (U \ A)).card + 2 * B := by
        intro z hz
        have hsub : G.neighborFinset z ∩ (W \ A) ⊆
            (G.neighborFinset z ∩ (U \ A)) ∪ (G.neighborFinset z ∩ (W \ U)) := by
          intro y hy
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hy ⊢
          by_cases hyU : y ∈ U
          · exact Or.inl ⟨hy.1, hyU, hy.2.2⟩
          · exact Or.inr ⟨hy.1, hy.2.1, hyU⟩
        calc (G.neighborFinset z ∩ (W \ A)).card
          _ ≤ ((G.neighborFinset z ∩ (U \ A)) ∪ (G.neighborFinset z ∩ (W \ U))).card :=
            Finset.card_le_card hsub
          _ ≤ (G.neighborFinset z ∩ (U \ A)).card + (G.neighborFinset z ∩ (W \ U)).card :=
            Finset.card_union_le _ _
          _ ≤ (G.neighborFinset z ∩ (U \ A)).card + 2 * B :=
            Nat.add_le_add_left (hclosed z (hAU hz)) _
      calc ∑ z ∈ A, (G.neighborFinset z ∩ (W \ A)).card
        _ ≤ ∑ z ∈ A, ((G.neighborFinset z ∩ (U \ A)).card + 2 * B) :=
          Finset.sum_le_sum hpoint
        _ = ∑ z ∈ A, (G.neighborFinset z ∩ (U \ A)).card + 2 * B * A.card := by
          rw [Finset.sum_add_distrib]
          simp [mul_comm]
    have hm_ge : 16 * W.card * B ≤ m := by
      have h : m / (16 * W.card) * (16 * W.card) ≤ m := Nat.div_mul_le_self m (16 * W.card)
      change B * (16 * W.card) ≤ m at h
      linarith
    have hB3 : 3 * (B / 3) ≤ B := by
      have h := Nat.div_mul_le_self B 3
      linarith
    have hmul : (6 * W.card) * (2 * (B / 3) * A.card) + 12 * W.card * B * A.card ≤
        (6 * W.card) * ∑ z ∈ A, (G.neighborFinset z ∩ (U \ A)).card +
          12 * W.card * B * A.card := by
      calc (6 * W.card) * (2 * (B / 3) * A.card) + 12 * W.card * B * A.card
        _ = 4 * W.card * (3 * (B / 3)) * A.card + 12 * W.card * B * A.card := by ring
        _ ≤ 4 * W.card * B * A.card + 12 * W.card * B * A.card := by gcongr
        _ = (16 * W.card * B) * A.card := by ring
        _ ≤ m * A.card := Nat.mul_le_mul_right A.card hm_ge
        _ ≤ 6 * W.card * ∑ z ∈ A, (G.neighborFinset z ∩ (W \ A)).card := hexp_W
        _ ≤ 6 * W.card * (∑ z ∈ A, (G.neighborFinset z ∩ (U \ A)).card + 2 * B * A.card) :=
          Nat.mul_le_mul_left (6 * W.card) hsum_split
        _ = (6 * W.card) * ∑ z ∈ A, (G.neighborFinset z ∩ (U \ A)).card +
              12 * W.card * B * A.card := by ring
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hmul) (by positivity)

/- Induced Subgraph on a Vertex Subset and Cross-Stage Edge Deletion Tracking -/

/-- The subgraph of `G` with adjacency restricted to pairs of vertices in `U`. -/
def indSubgraph (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ U ∧ b ∈ U
  symm := ⟨fun _ _ ⟨hadj, ha, hb⟩ ↦ ⟨hadj.symm, hb, ha⟩⟩
  loopless := ⟨fun a ⟨hadj, _, _⟩ ↦ G.loopless.irrefl a hadj⟩

@[simp]
lemma indSubgraph_adj (G : SimpleGraph V) (U : Finset V) (a b : V) :
    (indSubgraph G U).Adj a b ↔ G.Adj a b ∧ a ∈ U ∧ b ∈ U := Iff.rfl

lemma indSubgraph_le (G : SimpleGraph V) (U : Finset V) :
    indSubgraph G U ≤ G := fun _ _ h ↦ h.1

lemma indSubgraph_supp (G : SimpleGraph V) (U : Finset V) :
    ∀ a b, (indSubgraph G U).Adj a b → a ∈ U ∧ b ∈ U := fun _ _ h ↦ h.2

lemma indSubgraph_mono (G : SimpleGraph V) {U W' : Finset V} (h : U ⊆ W') :
    indSubgraph G U ≤ indSubgraph G W' :=
  fun _ _ ⟨hadj, ha, hb⟩ ↦ ⟨hadj, h ha, h hb⟩

open scoped Classical in
lemma neighborFinset_indSubgraph_inter_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {U A : Finset V} (hAU : A ⊆ U) {z : V} (hz : z ∈ U) :
    (indSubgraph G U).neighborFinset z ∩ A = G.neighborFinset z ∩ A := by
  ext y
  simp only [Finset.mem_inter, mem_neighborFinset, indSubgraph_adj]
  exact ⟨fun ⟨⟨hadj, _, _⟩, hyA⟩ ↦ ⟨hadj, hyA⟩,
    fun ⟨hadj, hyA⟩ ↦ ⟨⟨hadj, hz, hAU hyA⟩, hyA⟩⟩

open scoped Classical in
lemma sum_neighborFinset_indSubgraph_inter_sdiff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {U A : Finset V} (hAU : A ⊆ U) :
    ∑ z ∈ A, ((indSubgraph G U).neighborFinset z ∩ (U \ A)).card =
      ∑ z ∈ A, (G.neighborFinset z ∩ (U \ A)).card := by
  refine Finset.sum_congr rfl (fun z hz ↦ ?_)
  rw [neighborFinset_indSubgraph_inter_eq G Finset.sdiff_subset (hAU hz)]

open scoped Classical in
lemma card_edgeFinset_sdiff_le_of_le [Fintype V] [DecidableEq V]
    {F_U F_W G : SimpleGraph V} (h : F_U ≤ F_W) :
    (F_U \ G).edgeFinset.card ≤ (F_W \ G).edgeFinset.card := by
  refine Finset.card_le_card (fun e he ↦ ?_)
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, sdiff_adj] at he ⊢
    exact ⟨h he.1, he.2⟩

open scoped Classical in
lemma card_edgeFinset_indSubgraph_sdiff_le [Fintype V] [DecidableEq V]
    (G_init G : SimpleGraph V) {U W' : Finset V} (hU : U ⊆ W') :
    (indSubgraph G_init U \ G).edgeFinset.card ≤
      (indSubgraph G_init W' \ G).edgeFinset.card :=
  card_edgeFinset_sdiff_le_of_le (indSubgraph_mono G_init hU)

open scoped Classical in
lemma card_edgeFinset_sdiff_le_add_sdiff [Fintype V] [DecidableEq V]
    (F_W G G₁ G_final : SimpleGraph V)
    (hdisj : ∀ a b, F_W.Adj a b → ¬ G₁.Adj a b) :
    (F_W \ G_final).edgeFinset.card ≤
      (F_W \ G).edgeFinset.card + ((G \ G₁) \ G_final).edgeFinset.card := by
  have hsub : (F_W \ G_final).edgeFinset ⊆
      (F_W \ G).edgeFinset ∪ ((G \ G₁) \ G_final).edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, sdiff_adj, Finset.mem_union] at he ⊢
      by_cases hadjG : G.Adj a b
      · exact Or.inr ⟨⟨hadjG, hdisj a b he.1⟩, he.2⟩
      · exact Or.inl ⟨he.1, hadjG⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma indSubgraph_sdiff_disjoint_of_adj_mem [DecidableEq V]
    (G_init G₁ : SimpleGraph V) (W S₀ : Finset V)
    (hG₁ : ∀ a b, G₁.Adj a b → a ∈ S₀ ∨ b ∈ S₀) :
    ∀ a b, (indSubgraph G_init (W \ S₀)).Adj a b → ¬ G₁.Adj a b := by
  intro a b ⟨_, ha, hb⟩ hadj₁
  rcases hG₁ a b hadj₁ with haS₀ | hbS₀
  · exact (Finset.mem_sdiff.mp ha).2 haS₀
  · exact (Finset.mem_sdiff.mp hb).2 hbS₀

lemma indSubgraph_sdiff_disjoint_of_bipartite_left [DecidableEq V]
    (G_init G₁ : SimpleGraph V) (W S₀ X Y : Finset V) (hX : X ⊆ S₀)
    (hG₁_bip : ∀ a b, G₁.Adj a b → (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)) :
    ∀ a b, (indSubgraph G_init (W \ S₀)).Adj a b → ¬ G₁.Adj a b := by
  refine indSubgraph_sdiff_disjoint_of_adj_mem G_init G₁ W S₀ (fun a b hadj ↦ ?_)
  rcases hG₁_bip a b hadj with ⟨ha, _⟩ | ⟨_, hb⟩
  · exact Or.inl (hX ha)
  · exact Or.inr (hX hb)

lemma indSubgraph_sdiff_disjoint_of_bipartite_right [DecidableEq V]
    (G_init G₁ : SimpleGraph V) (W S₀ X Y : Finset V) (hY : Y ⊆ S₀)
    (hG₁_bip : ∀ a b, G₁.Adj a b → (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)) :
    ∀ a b, (indSubgraph G_init (W \ S₀)).Adj a b → ¬ G₁.Adj a b := by
  refine indSubgraph_sdiff_disjoint_of_adj_mem G_init G₁ W S₀ (fun a b hadj ↦ ?_)
  rcases hG₁_bip a b hadj with ⟨_, hb⟩ | ⟨ha, _⟩
  · exact Or.inr (hY hb)
  · exact Or.inl (hY ha)

open scoped Classical in
lemma indSubgraph_sdiff_disjoint_of_support [Fintype V] [DecidableEq V]
    (G_init G₁ : SimpleGraph V) (W S₀ S : Finset V) (hS_sub : S ⊆ S₀)
    (hS : ∀ v : V, v ∉ S → G₁.degree v = 0) :
    ∀ a b, (indSubgraph G_init (W \ S₀)).Adj a b → ¬ G₁.Adj a b := by
  refine indSubgraph_sdiff_disjoint_of_adj_mem G_init G₁ W S₀ (fun a b hadj ↦ ?_)
  left
  apply hS_sub
  by_contra haS
  have hpos : 0 < G₁.degree a := (degree_pos_iff_exists_adj (G := G₁) (v := a)).mpr ⟨b, hadj⟩
  have h0 := hS a haS
  omega

open scoped Classical in
theorem exists_le_sdiff_and_decomposition_of_bipartite_closing_indSubgraph [Fintype V] [DecidableEq V]
    (G_init G G₁ : SimpleGraph V) (hG₁ : G₁ ≤ G)
    (W S₀ X Y U : Finset V) (hXY : Disjoint X Y) (hSU : Disjoint (X ∪ Y) U)
    (hUW : U ⊆ W \ S₀)
    (hG₁_bip : ∀ a b : V, G₁.Adj a b → (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X))
    (hG₁_S₀ : ∀ a b : V, G₁.Adj a b → a ∈ S₀ ∨ b ∈ S₀)
    (B B_D s δ r d₀ M_edges : ℕ)
    (hBD : B_D ≤ B)
    (hexp : ∀ A ⊆ U, 2 * A.card ≤ U.card →
      s * A.card ≤ ∑ z ∈ A, (G_init.neighborFinset z ∩ (U \ A)).card)
    (hM_edges : 4 * M_edges < (B_D + 1) * (B + 2))
    (hδ : B + δ ≤ s)
    (hr : U.card < 2 * (r * δ + 1))
    (hd₀ : B_D + 2 ≤ d₀)
    (hedges : (indSubgraph G_init (W \ S₀) \ G).edgeFinset.card + (X ∪ Y).card * (2 * r) ≤ M_edges)
    (hbridge : ∀ y ∈ Y, 0 < G₁.degree y →
      d₀ + G₁.degree y ≤ (U.filter (fun z ↦ G.Adj y z)).card + 2) :
    ∃ G_final : SimpleGraph V,
      G_final ≤ G ∧
      G_final ≤ G \ G₁ ∧
      (indSubgraph G_init (W \ S₀) \ G_final).edgeFinset.card ≤
        (indSubgraph G_init (W \ S₀) \ G).edgeFinset.card + (X ∪ Y).card * (2 * r + 2) ∧
      (∀ (D' : Finset G_final.Subgraph),
        (∀ K ∈ D', IsCycleOrEdge K.coe) → IsDecomposition G_final D' →
        ∃ D : Finset G.Subgraph,
          (∀ K ∈ D, IsCycleOrEdge K.coe) ∧
          IsDecomposition G D ∧
          D.card ≤ D'.card + 4 * (X ∪ Y).card) := by
  have hexp_U : ∀ A ⊆ U, 2 * A.card ≤ U.card →
      s * A.card ≤ ∑ z ∈ A, ((indSubgraph G_init U).neighborFinset z ∩ (U \ A)).card := by
    intro A hAU hA_half
    rw [sum_neighborFinset_indSubgraph_inter_sdiff G_init hAU]
    exact hexp A hAU hA_half
  have hsparse_D : ∀ D ⊆ U, D.card = B_D + 1 →
      ∑ w ∈ D, ((indSubgraph G_init U).neighborFinset w ∩ D).card ≤ D.card * B :=
    fun D _ hD ↦ sum_neighborFinset_inter_le_card_mul_of_le (indSubgraph G_init U) hBD D hD
  have hle_UW : (indSubgraph G_init U \ G).edgeFinset.card ≤
      (indSubgraph G_init (W \ S₀) \ G).edgeFinset.card :=
    card_edgeFinset_indSubgraph_sdiff_le G_init G hUW
  have hedges_U : (indSubgraph G_init U \ G).edgeFinset.card + (X ∪ Y).card * (2 * r) ≤ M_edges :=
    (Nat.add_le_add_right hle_UW _).trans hedges
  obtain ⟨G_final, hle_G, hle_target, _, htarget_edges, hdecomp⟩ :=
    exists_le_sdiff_and_decomposition_of_bipartite_closing G G₁ hG₁ X Y U hXY hSU hG₁_bip
      (indSubgraph G_init U) (indSubgraph_supp G_init U) B B_D s δ r d₀ M_edges hexp_U hsparse_D
      hM_edges hδ hr hd₀ hedges_U hbridge
  have hFW_step : (indSubgraph G_init (W \ S₀) \ G_final).edgeFinset.card ≤
      (indSubgraph G_init (W \ S₀) \ G).edgeFinset.card +
        ((G \ G₁) \ G_final).edgeFinset.card :=
    card_edgeFinset_sdiff_le_add_sdiff (indSubgraph G_init (W \ S₀)) G G₁ G_final
      (indSubgraph_sdiff_disjoint_of_adj_mem G_init G₁ W S₀ hG₁_S₀)
  exact ⟨G_final, hle_G, hle_target, hFW_step.trans (Nat.add_le_add_left htarget_edges _), hdecomp⟩

open scoped Classical in
theorem exists_le_sdiff_and_decomposition_of_subgraph_closing_indSubgraph [Fintype V] [DecidableEq V]
    (G_init G G₁ : SimpleGraph V) (hG₁ : G₁ ≤ G)
    (W S₀ S U : Finset V) (hSU : Disjoint S U) (hSS₀ : S ⊆ S₀) (hUW : U ⊆ W \ S₀)
    (hS : ∀ v : V, v ∉ S → G₁.degree v = 0)
    (B B_D s δ r d₀ M_edges : ℕ)
    (hBD : B_D ≤ B)
    (hexp : ∀ A ⊆ U, 2 * A.card ≤ U.card →
      s * A.card ≤ ∑ z ∈ A, (G_init.neighborFinset z ∩ (U \ A)).card)
    (hM_edges : 4 * M_edges < (B_D + 1) * (B + 2))
    (hδ : B + δ ≤ s)
    (hr : U.card < 2 * (r * δ + 1))
    (hd₀ : B_D + 2 ≤ d₀)
    (hedges : (indSubgraph G_init (W \ S₀) \ G).edgeFinset.card + S.card * (2 * r) ≤ M_edges)
    (hbridge : ∀ w ∈ S, 0 < G₁.degree w → d₀ ≤ (U.filter (fun z ↦ G.Adj w z)).card) :
    ∃ G_final : SimpleGraph V,
      G_final ≤ G ∧
      G_final ≤ G \ G₁ ∧
      (indSubgraph G_init (W \ S₀) \ G_final).edgeFinset.card ≤
        (indSubgraph G_init (W \ S₀) \ G).edgeFinset.card + S.card * (2 * r + 2) ∧
      (∀ (D' : Finset G_final.Subgraph),
        (∀ K ∈ D', IsCycleOrEdge K.coe) → IsDecomposition G_final D' →
        ∃ D : Finset G.Subgraph,
          (∀ K ∈ D, IsCycleOrEdge K.coe) ∧
          IsDecomposition G D ∧
          D.card ≤ D'.card + 2 * S.card) := by
  have hexp_U : ∀ A ⊆ U, 2 * A.card ≤ U.card →
      s * A.card ≤ ∑ z ∈ A, ((indSubgraph G_init U).neighborFinset z ∩ (U \ A)).card := by
    intro A hAU hA_half
    rw [sum_neighborFinset_indSubgraph_inter_sdiff G_init hAU]
    exact hexp A hAU hA_half
  have hsparse_D : ∀ D ⊆ U, D.card = B_D + 1 →
      ∑ w ∈ D, ((indSubgraph G_init U).neighborFinset w ∩ D).card ≤ D.card * B :=
    fun D _ hD ↦ sum_neighborFinset_inter_le_card_mul_of_le (indSubgraph G_init U) hBD D hD
  have hle_UW : (indSubgraph G_init U \ G).edgeFinset.card ≤
      (indSubgraph G_init (W \ S₀) \ G).edgeFinset.card :=
    card_edgeFinset_indSubgraph_sdiff_le G_init G hUW
  have hedges_U : (indSubgraph G_init U \ G).edgeFinset.card + S.card * (2 * r) ≤ M_edges :=
    (Nat.add_le_add_right hle_UW _).trans hedges
  obtain ⟨G_final, hle_G, hle_target, _, htarget_edges, hdecomp⟩ :=
    exists_le_sdiff_and_decomposition_of_subgraph_closing G G₁ hG₁ S U hSU hS
      (indSubgraph G_init U) (indSubgraph_supp G_init U) B B_D s δ r d₀ M_edges hexp_U hsparse_D
      hM_edges hδ hr hd₀ hedges_U hbridge
  have hFW_step : (indSubgraph G_init (W \ S₀) \ G_final).edgeFinset.card ≤
      (indSubgraph G_init (W \ S₀) \ G).edgeFinset.card +
        ((G \ G₁) \ G_final).edgeFinset.card :=
    card_edgeFinset_sdiff_le_add_sdiff (indSubgraph G_init (W \ S₀)) G G₁ G_final
      (indSubgraph_sdiff_disjoint_of_support G_init G₁ W S₀ S hSS₀ hS)
  exact ⟨G_final, hle_G, hle_target, hFW_step.trans (Nat.add_le_add_left htarget_edges _), hdecomp⟩

end Erdos184
