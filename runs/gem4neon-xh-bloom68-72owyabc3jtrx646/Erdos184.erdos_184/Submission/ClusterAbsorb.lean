import Submission.Basic
import Submission.PathDecomp
import Submission.SparseDecomp
import Submission.TopDownCut

/-!
# Cluster Absorption via Virtual Cut-Density Expansion

This module proves the 6-phase absorption theorem `absorb_six_phases` for a cluster
`(U_a, W_a)` partitioned into `A : Fin 3 → Finset V` and `C : Fin 2 → Finset V`
with 6 edge-disjoint reservoir graphs `R_star : Fin 6 → SimpleGraph V`:

1. **Short paths in virtual cut-dense graphs** (`exists_short_path_in_virtCutDense`):
   Iterated 2-step expansion (`expandStep`, `expandIter`) grows sets of size `≥ s_min`
   inside `A` exponentially until they exceed `|A| / 2`, producing a simple path of
   length `≤ 4 * L + 1` in `R'[A ∪ C]` connecting any disjoint `S, T ⊆ A` of size `≥ s_min`.
2. **Closing sparse-endpoint path decompositions** (`nice0_close_paths`):
   Given a path decomposition `P'` of `G_paths` supported on `Supp` disjoint from `A ∪ C`,
   inductively closes each path `p ∈ P'` into a simple cycle using `≤ 4 * L + 2` unused edges
   of the reservoir `R_res`.
3. **Single-phase absorption** (`absorb_one_phase`):
   Combines `exists_path_decomp_supported`, `sparseends`, `nice0_close_paths`, and
   `hasCycleEdgeDecomp_of_edgeFinset_card` to absorb a subgraph `G_ph` supported on `Supp ⊆ U_a ∪ W_a`
   into at most `3 * (|U_a| + |W_a|)` cycles and single edges.
4. **Six-phase absorption** (`absorb_six_phases`):
   Partitions `G_minus` into 6 edge-disjoint phases, absorbs each with its dedicated reservoir
   `R_star j`, and decomposes all unused reservoir edges via `sparse_cycle_edge_decomp_supported`.
-/

open SimpleGraph Finset

namespace Erdos184

section VirtCutShortPath

/-- If a list is not `Nodup`, it splits around a repeated element `x`. -/
private lemma not_nodup_split {V : Type*} {l : List V} (h : ¬ l.Nodup) :
    ∃ (l₁ l₂ l₃ : List V) (x : V), l = l₁ ++ x :: l₂ ++ x :: l₃ := by
  induction l with
  | nil => exact False.elim (h List.nodup_nil)
  | cons a t ih =>
    rw [List.nodup_cons] at h
    push Not at h
    by_cases hat : a ∈ t
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hat
      exact ⟨[], l₂, l₃, a, by simp⟩
    · obtain ⟨l₁, l₂, l₃, x, rfl⟩ := ih (h hat)
      exact ⟨a :: l₁, l₂, l₃, x, by simp⟩

/-- Shortcut any chain `l` to a `Nodup` chain of length `≤ l.length` preserving endpoints
and staying inside `U`. -/
private lemma shortcut_chain_to_nodup {V : Type*} {R : V → V → Prop} {U : Finset V}
    {a b : V} (l : List V) (hch : l.IsChain R)
    (hhead : l.head? = some a) (hlast : l.getLast? = some b)
    (hverts : ∀ v ∈ l, v ∈ U) :
    ∃ Q : List V, Q.Nodup ∧ Q.IsChain R ∧ Q.length ≤ l.length ∧
      Q.head? = some a ∧ Q.getLast? = some b ∧ ∀ v ∈ Q, v ∈ U := by
  suffices h : ∀ n : ℕ, ∀ l : List V, l.length = n → l.IsChain R →
      l.head? = some a → l.getLast? = some b → (∀ v ∈ l, v ∈ U) →
      ∃ Q : List V, Q.Nodup ∧ Q.IsChain R ∧ Q.length ≤ l.length ∧
        Q.head? = some a ∧ Q.getLast? = some b ∧ ∀ v ∈ Q, v ∈ U by
    exact h l.length l rfl hch hhead hlast hverts
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hlen hch hhead hlast hverts
    by_cases hnd : l.Nodup
    · exact ⟨l, hnd, hch, le_rfl, hhead, hlast, hverts⟩
    · obtain ⟨l₁, l₂, l₃, x, hl_eq⟩ := not_nodup_split hnd
      let l' : List V := l₁ ++ x :: l₃
      have hl'_lt : l'.length < n := by
        rw [← hlen, hl_eq]
        simp [l']
      have hl'_le : l'.length ≤ l.length := by omega
      have hch1 : l₁.IsChain R ∧ ∀ y ∈ l₁.getLast?, R y x := by
        have h1 : (l₁ ++ x :: (l₂ ++ x :: l₃)).IsChain R := by
          simpa [hl_eq, List.append_assoc] using hch
        rw [List.isChain_append] at h1
        exact ⟨h1.1, fun y hy => h1.2.2 y hy x rfl⟩
      have hch2 : (x :: l₃).IsChain R := by
        have h2 : ((l₁ ++ x :: l₂) ++ x :: l₃).IsChain R := by
          simpa [hl_eq, List.append_assoc] using hch
        exact isChain_append_right h2
      have hl'_ch : l'.IsChain R := by
        rw [List.isChain_append]
        refine ⟨hch1.1, hch2, ?_⟩
        intro y hy z hz
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
        subst hz
        exact hch1.2 y hy
      have hl'_head : l'.head? = some a := by
        cases l₁ with
        | nil =>
          simpa [l', hl_eq] using hhead
        | cons c t₁ =>
          simpa [l', hl_eq] using hhead
      have hl'_last : l'.getLast? = some b := by
        have h1 : l'.getLast? = (x :: l₃).getLast? :=
          List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil x l₃)
        have h2 : l.getLast? = (x :: l₃).getLast? := by
          rw [hl_eq]
          exact List.getLast?_append_of_ne_nil (l₁ ++ x :: l₂) (List.cons_ne_nil x l₃)
        rw [h1, ← h2, hlast]
      have hl'_verts : ∀ v ∈ l', v ∈ U := by
        intro v hv
        apply hverts v
        rw [hl_eq]
        simp only [l', List.mem_append, List.mem_cons] at hv ⊢
        tauto
      obtain ⟨Q, hQ_nd, hQ_ch, hQ_len, hQ_hd, hQ_lt, hQ_v⟩ :=
        ih l'.length hl'_lt l' rfl hl'_ch hl'_head hl'_last hl'_verts
      exact ⟨Q, hQ_nd, hQ_ch, hQ_len.trans hl'_le, hQ_hd, hQ_lt, hQ_v⟩

open Classical in
/-- One 2-step expansion of `X ⊆ A` inside `A` using direct edges in `R'` or length-2 paths
through `C`. -/
noncomputable def expandStep {V : Type*} [DecidableEq V]
    (R' : SimpleGraph V) (A C X : Finset V) : Finset V :=
  X ∪ (A \ X).filter (fun v => ∃ u ∈ X, R'.Adj u v ∨ ∃ w ∈ C, R'.Adj u w ∧ R'.Adj w v)

open Classical in
/-- `k`-fold iteration of `expandStep` starting from `S`. -/
noncomputable def expandIter {V : Type*} [DecidableEq V]
    (R' : SimpleGraph V) (A C S : Finset V) : ℕ → Finset V
  | 0 => S
  | k + 1 => expandStep R' A C (expandIter R' A C S k)

private lemma expandStep_subset_self {V : Type*} [DecidableEq V]
    (R' : SimpleGraph V) (A C X : Finset V) : X ⊆ expandStep R' A C X :=
  Finset.subset_union_left

private lemma expandStep_subset {V : Type*} [DecidableEq V]
    (R' : SimpleGraph V) {A C X : Finset V} (hX : X ⊆ A) : expandStep R' A C X ⊆ A := by
  classical
  unfold expandStep
  exact Finset.union_subset hX ((Finset.filter_subset _ _).trans Finset.sdiff_subset)

private lemma expandIter_subset {V : Type*} [DecidableEq V]
    (R' : SimpleGraph V) {A C S : Finset V} (hS : S ⊆ A) (k : ℕ) :
    expandIter R' A C S k ⊆ A := by
  induction k with
  | zero => exact hS
  | succ k ih => exact expandStep_subset R' ih

private lemma subset_expandIter {V : Type*} [DecidableEq V]
    (R' : SimpleGraph V) (A C S : Finset V) (k : ℕ) :
    S ⊆ expandIter R' A C S k := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => exact ih.trans (expandStep_subset_self R' A C _)

private lemma expandStep_sdiff_self {V : Type*} [DecidableEq V]
    (R' : SimpleGraph V) (A C X : Finset V) :
    open Classical in
    expandStep R' A C X \ X =
      (A \ X).filter (fun v => ∃ u ∈ X, R'.Adj u v ∨ ∃ w ∈ C, R'.Adj u w ∧ R'.Adj w v) := by
  classical
  ext v
  simp only [expandStep, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hvX | hfilt, hnvX⟩
    · exact False.elim (hnvX hvX)
    · exact hfilt
  · intro hfilt
    exact ⟨Or.inr hfilt, hfilt.1.2⟩

/-- Every vertex in `expandIter R' A C S k` is reachable from `S` by a walk in `R'[A ∪ C]`
of at most `2 * k + 1` vertices. -/
private lemma expandIter_walk {V : Type*} [DecidableEq V]
    (R' : SimpleGraph V) {A C S : Finset V} (hS : S ⊆ A) (k : ℕ) :
    ∀ v ∈ expandIter R' A C S k,
      ∃ p : List V, 1 ≤ p.length ∧ p.length ≤ 2 * k + 1 ∧ p.IsChain R'.Adj ∧
        (∀ x ∈ p, x ∈ A ∪ C) ∧ (∃ a ∈ S, p.head? = some a) ∧ p.getLast? = some v := by
  classical
  induction k with
  | zero =>
    intro v hv
    refine ⟨[v], by simp, by simp, List.isChain_singleton v, ?_, ⟨v, hv, rfl⟩, rfl⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact Finset.mem_union_left C (hS hv)
  | succ k ih =>
    intro v hv
    simp only [expandIter, expandStep, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at hv
    rcases hv with hv_old | ⟨⟨hvA, _⟩, u, hu, hstep⟩
    · obtain ⟨p, hp1, hp2, hch, hverts, ha, hlast⟩ := ih v hv_old
      exact ⟨p, hp1, by omega, hch, hverts, ha, hlast⟩
    · obtain ⟨p, hp1, hp2, hch, hverts, ⟨a, haS, hhead⟩, hlast⟩ := ih u hu
      have hp_ne : p ≠ [] := by intro h; simp [h] at hp1
      rcases hstep with huv | ⟨w, hwC, huw, hwv⟩
      · refine ⟨p ++ [v], by simp, by simp; omega, ?_, ?_, ⟨a, haS, ?_⟩, ?_⟩
        · rw [List.isChain_append]
          refine ⟨hch, List.isChain_singleton v, ?_⟩
          intro x hx y hy
          rw [hlast, Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, ← hy]
          exact huv
        · intro x hx
          rcases List.mem_append.mp hx with hxp | hxv
          · exact hverts x hxp
          · rw [List.mem_singleton.mp hxv]
            exact Finset.mem_union_left C hvA
        · rw [List.head?_append_of_ne_nil p hp_ne, hhead]
        · simp
      · refine ⟨p ++ [w, v], by simp, by simp; omega, ?_, ?_, ⟨a, haS, ?_⟩, ?_⟩
        · rw [List.isChain_append]
          refine ⟨hch, ?_, ?_⟩
          · rw [List.isChain_cons_cons]
            exact ⟨hwv, List.isChain_singleton v⟩
          · intro x hx y hy
            rw [hlast, Option.mem_def, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            rw [← hx, ← hy]
            exact huw
        · intro x hx
          rcases List.mem_append.mp hx with hxp | hxwv
          · exact hverts x hxp
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxwv
            rcases hxwv with rfl | rfl
            · exact Finset.mem_union_right A hwC
            · exact Finset.mem_union_left C hvA
        · rw [List.head?_append_of_ne_nil p hp_ne, hhead]
        · simp

open Classical in
/-- Virtual cut bound in terms of the newly reached vertices `expandStep R' A C X \ X`:
`virtCut R' A C X ≤ Δ_R * |expandStep R' A C X \ X|`. -/
private lemma virtCut_le_deg_mul_new {V : Type*} [Fintype V] [DecidableEq V]
    {R' R : SimpleGraph V} (hR' : R' ≤ R) {A C X : Finset V}
    (hAC : Disjoint A C) (hX : X ⊆ A) {Δ_R : ℝ}
    (hR_deg : ∀ v ∈ A ∪ C, (R.degree v : ℝ) ≤ Δ_R) :
    (virtCut R' A C X : ℝ) ≤ Δ_R * ((expandStep R' A C X \ X).card : ℝ) := by
  set D := expandStep R' A C X \ X
  have hD_eq : D = (A \ X).filter
      (fun v => ∃ u ∈ X, R'.Adj u v ∨ ∃ w ∈ C, R'.Adj u w ∧ R'.Adj w v) :=
    expandStep_sdiff_self R' A C X
  have hD_sub_AX : D ⊆ A \ X := by
    rw [hD_eq]
    exact Finset.filter_subset _ _
  have hD_sub_A : D ⊆ A := hD_sub_AX.trans Finset.sdiff_subset
  -- Term 1: direct cut edges only land in `D`.
  have hcut_eq : cutEdges R' X (A \ X) = ∑ v ∈ D, (R'.neighborFinset v ∩ X).card := by
    rw [cutEdges_comm, cutEdges_eq_sum]
    symm
    refine Finset.sum_subset hD_sub_AX fun v hvAX hvD => ?_
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [Finset.mem_inter, mem_neighborFinset] at hu
    apply hvD
    rw [hD_eq, Finset.mem_filter]
    exact ⟨hvAX, u, hu.2, Or.inl hu.1.symm⟩
  -- Term 2: 2-paths through `C` only land in `D`.
  have h2path_le :
      ∑ w ∈ C, min (R'.neighborFinset w ∩ X).card (R'.neighborFinset w ∩ (A \ X)).card ≤
      ∑ v ∈ D, (R'.neighborFinset v ∩ C).card := by
    have hstep : ∀ w ∈ C,
        min (R'.neighborFinset w ∩ X).card (R'.neighborFinset w ∩ (A \ X)).card ≤
        (R'.neighborFinset w ∩ D).card := by
      intro w hwC
      by_cases hne : (R'.neighborFinset w ∩ X).Nonempty
      · rcases hne with ⟨u, hu⟩
        rw [Finset.mem_inter, mem_neighborFinset] at hu
        calc min (R'.neighborFinset w ∩ X).card (R'.neighborFinset w ∩ (A \ X)).card
            ≤ (R'.neighborFinset w ∩ (A \ X)).card := min_le_right _ _
          _ ≤ (R'.neighborFinset w ∩ D).card := by
              refine Finset.card_le_card fun v hv => ?_
              rw [Finset.mem_inter, mem_neighborFinset] at hv ⊢
              refine ⟨hv.1, ?_⟩
              rw [hD_eq, Finset.mem_filter]
              exact ⟨hv.2, u, hu.2, Or.inr ⟨w, hwC, hu.1.symm, hv.1⟩⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    calc ∑ w ∈ C, min (R'.neighborFinset w ∩ X).card (R'.neighborFinset w ∩ (A \ X)).card
        ≤ ∑ w ∈ C, (R'.neighborFinset w ∩ D).card := Finset.sum_le_sum hstep
      _ = cutEdges R' C D := (cutEdges_eq_sum R' C D).symm
      _ = cutEdges R' D C := cutEdges_comm R' C D
      _ = ∑ v ∈ D, (R'.neighborFinset v ∩ C).card := cutEdges_eq_sum R' D C
  -- Combine terms using `Disjoint X C` and `R' ≤ R`.
  have hXC : Disjoint X C := hAC.mono_left hX
  have hnat : virtCut R' A C X ≤ ∑ v ∈ D, R.degree v := by
    unfold virtCut
    calc cutEdges R' X (A \ X) +
            ∑ w ∈ C, min (R'.neighborFinset w ∩ X).card (R'.neighborFinset w ∩ (A \ X)).card
        ≤ (∑ v ∈ D, (R'.neighborFinset v ∩ X).card) +
          (∑ v ∈ D, (R'.neighborFinset v ∩ C).card) := by omega
      _ = ∑ v ∈ D, ((R'.neighborFinset v ∩ X).card + (R'.neighborFinset v ∩ C).card) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ v ∈ D, R.degree v := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hdisj : Disjoint (R'.neighborFinset v ∩ X) (R'.neighborFinset v ∩ C) :=
            hXC.mono Finset.inter_subset_right Finset.inter_subset_right
          rw [← Finset.card_union_of_disjoint hdisj, SimpleGraph.degree]
          refine Finset.card_le_card fun u hu => ?_
          rw [mem_neighborFinset]
          rcases Finset.mem_union.mp hu with hu' | hu'
          · exact hR' ((mem_neighborFinset R' v u).mp (Finset.mem_inter.mp hu').1)
          · exact hR' ((mem_neighborFinset R' v u).mp (Finset.mem_inter.mp hu').1)
  calc (virtCut R' A C X : ℝ)
      ≤ ((∑ v ∈ D, R.degree v : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = ∑ v ∈ D, (R.degree v : ℝ) := by push_cast; rfl
    _ ≤ ∑ _v ∈ D, Δ_R := Finset.sum_le_sum fun v hv =>
        hR_deg v (Finset.mem_union_left C (hD_sub_A hv))
    _ = (D.card : ℝ) * Δ_R := by simp
    _ = Δ_R * (D.card : ℝ) := mul_comm _ _

open Classical in
/-- **Short path in virtual cut-dense subgraphs**:
In `R' ≤ R` with bounded degrees `≤ Δ_R` on `A ∪ C`, virtual cut density `d_tilde` on `(A, C)`,
and at most `d_tilde * |A| * s_min / 4` edges deleted from `R` to obtain `R'`, any two disjoint
subsets `S, T ⊆ A` of size `≥ s_min` are joined by a simple path `Q` in `R'[A ∪ C]` of at most
`4 * L + 1` vertices (at most `4 * L` edges). -/
theorem exists_short_path_in_virtCutDense {V : Type*} [Fintype V] [DecidableEq V]
    {R' R : SimpleGraph V} (hR' : R' ≤ R)
    {A C S T : Finset V} (hAC : Disjoint A C) (hST : Disjoint S T)
    (hS : S ⊆ A) (hT : T ⊆ A)
    {s_min L : ℕ} {d_tilde Δ_R : ℝ}
    (hs_S : s_min ≤ S.card) (hs_T : s_min ≤ T.card)
    (_hs_pos : 0 < s_min) (_hA_pos : 0 < A.card)
    (hd_pos : 0 < d_tilde) (hΔ_pos : 0 < Δ_R) (_hL_pos : 0 < L)
    (hR_deg : ∀ v ∈ A ∪ C, (R.degree v : ℝ) ≤ Δ_R)
    (hR_vcut : ∀ X : Finset V, X ⊆ A →
      d_tilde * (X.card : ℝ) * ((A \ X).card : ℝ) ≤ (virtCut R A C X : ℝ))
    (hdel : ((R \ R').edgeFinset.card : ℝ) ≤ d_tilde * (A.card : ℝ) * (s_min : ℝ) / 4)
    (hexp : (A.card : ℝ) / 2 <
      (s_min : ℝ) * (1 + d_tilde * (A.card : ℝ) / (4 * Δ_R)) ^ L) :
    ∃ Q : List V, 2 ≤ Q.length ∧ Q.length ≤ 4 * L + 1 ∧
      Q.Nodup ∧ Q.IsChain R'.Adj ∧ (∀ v ∈ Q, v ∈ A ∪ C) ∧
      ∃ a ∈ S, ∃ b ∈ T, Q.head? = some a ∧ Q.getLast? = some b := by
  set r : ℝ := 1 + d_tilde * (A.card : ℝ) / (4 * Δ_R)
  have hr_pos : 0 < r := by
    dsimp [r]
    have hnn : 0 ≤ d_tilde * (A.card : ℝ) / (4 * Δ_R) := by positivity
    linarith
  -- Helper: any starting set `U ⊆ A` of size `≥ s_min` expands to size `> |A| / 2` in `L` steps.
  have hexpand_half : ∀ U : Finset V, U ⊆ A → s_min ≤ U.card →
      (A.card : ℝ) / 2 < ((expandIter R' A C U L).card : ℝ) := by
    intro U hU hsU
    suffices h : ∀ k : ℕ,
        (A.card : ℝ) / 2 < ((expandIter R' A C U k).card : ℝ) ∨
        (s_min : ℝ) * r ^ k ≤ ((expandIter R' A C U k).card : ℝ) by
      rcases h L with hlt | hge
      · exact hlt
      · exact lt_of_lt_of_le hexp hge
    intro k
    induction k with
    | zero =>
      right
      simp only [expandIter, pow_zero, mul_one]
      exact_mod_cast hsU
    | succ k ih =>
      set X := expandIter R' A C U k
      set X' := expandStep R' A C X
      have hX_sub : X ⊆ A := expandIter_subset R' hU k
      have hX_sub_X' : X ⊆ X' := expandStep_subset_self R' A C X
      have hcard_mono : (X.card : ℝ) ≤ (X'.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hX_sub_X'
      rcases ih with hbig | hgrow
      · left; exact lt_of_lt_of_le hbig hcard_mono
      · by_cases hhalf : (A.card : ℝ) / 2 < (X.card : ℝ)
        · left; exact lt_of_lt_of_le hhalf hcard_mono
        · right
          push Not at hhalf
          have hAX_card : (A \ X).card + X.card = A.card := Finset.card_sdiff_add_card_eq_card hX_sub
          have hAX_ge : (A.card : ℝ) / 2 ≤ ((A \ X).card : ℝ) := by
            have hcast : ((A \ X).card : ℝ) + (X.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hAX_card
            linarith
          have hs_le_X : (s_min : ℝ) ≤ (X.card : ℝ) := by
            have : s_min ≤ X.card := hsU.trans (Finset.card_le_card (subset_expandIter R' A C U k))
            exact_mod_cast this
          have hvR : d_tilde * (A.card : ℝ) * (X.card : ℝ) / 2 ≤ (virtCut R A C X : ℝ) := by
            have h1 := hR_vcut X hX_sub
            have h2 : d_tilde * (X.card : ℝ) * ((A.card : ℝ) / 2) ≤
                d_tilde * (X.card : ℝ) * ((A \ X).card : ℝ) :=
              mul_le_mul_of_nonneg_left hAX_ge (by positivity)
            linarith
          have hv_sdiff : (virtCut R A C X : ℝ) ≤
              (virtCut R' A C X : ℝ) + ((R \ R').edgeFinset.card : ℝ) := by
            exact_mod_cast virtCut_le_add_sdiff hR' hAC hX_sub
          have hdel_X : ((R \ R').edgeFinset.card : ℝ) ≤ d_tilde * (A.card : ℝ) * (X.card : ℝ) / 4 := by
            have h1 : d_tilde * (A.card : ℝ) * (s_min : ℝ) / 4 ≤
                d_tilde * (A.card : ℝ) * (X.card : ℝ) / 4 := by
              have hnn : 0 ≤ d_tilde * (A.card : ℝ) := by positivity
              nlinarith
            exact le_trans hdel h1
          have hvR' : d_tilde * (A.card : ℝ) * (X.card : ℝ) / 4 ≤ (virtCut R' A C X : ℝ) := by
            linarith
          have hnew_bound := virtCut_le_deg_mul_new hR' hAC hX_sub hR_deg
          have hnew_ge : (d_tilde * (A.card : ℝ) / (4 * Δ_R)) * (X.card : ℝ) ≤
              ((X' \ X).card : ℝ) := by
            have h1 : d_tilde * (A.card : ℝ) * (X.card : ℝ) / 4 ≤ Δ_R * ((X' \ X).card : ℝ) :=
              le_trans hvR' hnew_bound
            have h2 : (d_tilde * (A.card : ℝ) / (4 * Δ_R)) * (X.card : ℝ) * Δ_R =
                d_tilde * (A.card : ℝ) * (X.card : ℝ) / 4 := by
              field_simp
            nlinarith
          have hX'_split : (X' \ X).card + X.card = X'.card :=
            Finset.card_sdiff_add_card_eq_card hX_sub_X'
          have hX'_cast : ((X' \ X).card : ℝ) + (X.card : ℝ) = (X'.card : ℝ) := by
            exact_mod_cast hX'_split
          have hstep_grow : r * (X.card : ℝ) ≤ (X'.card : ℝ) := by
            dsimp [r]
            linarith
          calc (s_min : ℝ) * r ^ (k + 1)
              = r * ((s_min : ℝ) * r ^ k) := by ring
            _ ≤ r * (X.card : ℝ) := mul_le_mul_of_nonneg_left hgrow (le_of_lt hr_pos)
            _ ≤ (X'.card : ℝ) := hstep_grow
  set N_L := expandIter R' A C S L
  set M_L := expandIter R' A C T L
  have hN_sub : N_L ⊆ A := expandIter_subset R' hS L
  have hM_sub : M_L ⊆ A := expandIter_subset R' hT L
  have hN_big : (A.card : ℝ) / 2 < (N_L.card : ℝ) := hexpand_half S hS hs_S
  have hM_big : (A.card : ℝ) / 2 < (M_L.card : ℝ) := hexpand_half T hT hs_T
  have hsum_gt : A.card < N_L.card + M_L.card := by
    have hR : (A.card : ℝ) < (N_L.card : ℝ) + (M_L.card : ℝ) := by linarith
    exact_mod_cast hR
  have hinter_ne : (N_L ∩ M_L).Nonempty := by
    have hunion_le : (N_L ∪ M_L).card ≤ A.card := Finset.card_le_card (Finset.union_subset hN_sub hM_sub)
    have hadd := Finset.card_union_add_card_inter N_L M_L
    exact Finset.card_pos.mp (by omega)
  obtain ⟨z, hz⟩ := hinter_ne
  rw [Finset.mem_inter] at hz
  obtain ⟨p₁, hp₁_ge, hp₁_le, hp₁_ch, hp₁_v, ⟨a, haS, hp₁_hd⟩, hp₁_lt⟩ :=
    expandIter_walk R' hS L z hz.1
  obtain ⟨p₂, hp₂_ge, hp₂_le, hp₂_ch, hp₂_v, ⟨b, hbT, hp₂_hd⟩, hp₂_lt⟩ :=
    expandIter_walk R' hT L z hz.2
  have hp₁_ne : p₁ ≠ [] := by intro h; simp [h] at hp₁_ge
  let r₂ := p₂.reverse
  have hr₂_ch : r₂.IsChain R'.Adj := isChain_reverse_of_symm (fun _ _ h => h.symm) hp₂_ch
  have hr₂_hd : r₂.head? = some z := by simp [r₂, hp₂_lt]
  have hr₂_lt : r₂.getLast? = some b := by simp [r₂, hp₂_hd]
  have hr₂_len : r₂.length = p₂.length := List.length_reverse
  have hr₂_v : ∀ x ∈ r₂, x ∈ A ∪ C := fun x hx => hp₂_v x (List.mem_reverse.mp hx)
  let W := p₁ ++ r₂.tail
  have hW_len : W.length ≤ 4 * L + 1 := by
    simp only [W, List.length_append, List.length_tail, hr₂_len]
    omega
  have hW_hd : W.head? = some a := by
    simp [W, List.head?_append_of_ne_nil p₁ hp₁_ne, hp₁_hd]
  have hW_v : ∀ x ∈ W, x ∈ A ∪ C := by
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hp₁_v x hx1
    · exact hr₂_v x (List.mem_of_mem_tail hx2)
  have hW_ch_last : W.IsChain R'.Adj ∧ W.getLast? = some b := by
    cases hr₂_eq : r₂ with
    | nil => simp [hr₂_eq] at hr₂_hd
    | cons z' t =>
      simp only [hr₂_eq, List.head?_cons, Option.some.injEq] at hr₂_hd
      subst hr₂_hd
      cases t with
      | nil =>
        simp only [hr₂_eq, List.getLast?_singleton, Option.some.injEq] at hr₂_lt
        subst hr₂_lt
        simp [W, hr₂_eq, hp₁_ch, hp₁_lt]
      | cons c t' =>
        simp only [hr₂_eq, List.isChain_cons_cons] at hr₂_ch
        have hW_eq : W = p₁ ++ (c :: t') := by simp [W, hr₂_eq]
        constructor
        · rw [hW_eq, List.isChain_append]
          refine ⟨hp₁_ch, hr₂_ch.2, ?_⟩
          intro x hx y hy
          rw [hp₁_lt, Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, ← hy]
          exact hr₂_ch.1
        · rw [hW_eq, List.getLast?_append_of_ne_nil p₁ (List.cons_ne_nil c t')]
          simpa [hr₂_eq] using hr₂_lt
  obtain ⟨Q, hQ_nd, hQ_ch, hQ_len, hQ_hd, hQ_lt, hQ_v⟩ :=
    shortcut_chain_to_nodup W hW_ch_last.1 hW_hd hW_ch_last.2 hW_v
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp hST haS (h ▸ hbT)
  have hQ_ge2 : 2 ≤ Q.length := by
    cases Q with
    | nil => simp at hQ_hd
    | cons x t =>
      cases t with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hQ_hd
        simp only [List.getLast?_singleton, Option.some.injEq] at hQ_lt
        exact False.elim (hab (hQ_hd.symm.trans hQ_lt))
      | cons y t' => simp
  exact ⟨Q, hQ_ge2, hQ_len.trans hW_len, hQ_nd, hQ_ch, hQ_v, a, haS, b, hbT, hQ_hd, hQ_lt⟩

end VirtCutShortPath

section ClosePaths

/-- Every vertex of a chain of length `≥ 2` in a graph supported on `Supp` belongs to `Supp`. -/
private lemma mem_supp_of_isChain {V : Type*} {G : SimpleGraph V} {Supp : Finset V}
    (hG : ∀ u v, G.Adj u v → u ∈ Supp ∧ v ∈ Supp)
    {p : List V} (hlen : 2 ≤ p.length) (hch : p.IsChain G.Adj) :
    ∀ x ∈ p, x ∈ Supp := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.isChain_iff_getElem] at hch
  by_cases hi1 : i + 1 < p.length
  · exact (hG _ _ (hch i hi1)).1
  · have hi0 : 0 < i := by omega
    have hpred : (i - 1) + 1 < p.length := by omega
    have hadj := hch (i - 1) hpred
    have heq : p[(i - 1) + 1] = p[i] := by congr 1; omega
    rw [heq] at hadj
    exact (hG _ _ hadj).2

/-- Edge list of the concatenation of two nonempty lists. -/
private lemma listEdges_append_nonempty {V : Type*} {l₁ l₂ : List V}
    (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    listEdges (l₁ ++ l₂) = listEdges l₁ ++ s(l₁.getLast hl₁, l₂.head hl₂) :: listEdges l₂ := by
  cases l₂ with
  | nil => exact False.elim (hl₂ rfl)
  | cons b t =>
    rw [listEdges_append_cons, listEdges_append_singleton l₁ hl₁ b]
    simp

/-- Graph formed by the union of edge sets of paths in a finite family `F`. -/
private def pathsGraph {V : Type*} (F : Finset (List V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (⋃ p ∈ F, {e | e ∈ listEdges p})

private lemma pathsGraph_empty {V : Type*} : pathsGraph (∅ : Finset (List V)) = ⊥ := by
  ext u v
  simp [pathsGraph]

private lemma pathsGraph_insert {V : Type*} [DecidableEq V] (p : List V) (F : Finset (List V)) :
    pathsGraph (insert p F) = pathsGraph F ⊔ SimpleGraph.fromEdgeSet {e | e ∈ listEdges p} := by
  ext u v
  simp only [pathsGraph, sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_iUnion, exists_prop,
    Finset.mem_insert, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨q, rfl | hq, he⟩, hne⟩
    · exact Or.inr ⟨he, hne⟩
    · exact Or.inl ⟨⟨q, hq, he⟩, hne⟩
  · rintro (⟨⟨q, hq, he⟩, hne⟩ | ⟨he, hne⟩)
    · exact ⟨⟨q, Or.inr hq, he⟩, hne⟩
    · exact ⟨⟨p, Or.inl rfl, he⟩, hne⟩

open Classical in
/-- **Closing sparse-endpoint path decompositions**:
Given a simple path decomposition `P'` of `G_paths` supported on `Supp` disjoint from `A ∪ C`,
and a virtual cut-dense reservoir `R_res` with sufficient cross-degrees from `Supp` to `A`,
there exists a subgraph `R_used ≤ R_res` such that `G_paths ⊔ R_used` decomposes into at most
`P'.card` simple cycles and single edges. -/
theorem nice0_close_paths {V : Type*} [Fintype V] [DecidableEq V]
    {G_paths R_res : SimpleGraph V} {Supp A C : Finset V} {P' : Finset (List V)}
    {d_tilde Δ_R : ℝ} {s_min L : ℕ}
    (hSupp_disj : Disjoint Supp (A ∪ C))
    (hAC_disj : Disjoint A C)
    (hGp_supp : ∀ u v, G_paths.Adj u v → u ∈ Supp ∧ v ∈ Supp)
    (hP' : IsPathDecomp G_paths P')
    (hR_deg : ∀ v ∈ A ∪ C, (R_res.degree v : ℝ) ≤ Δ_R)
    (hR_vcut : ∀ X : Finset V, X ⊆ A →
      d_tilde * (X.card : ℝ) * ((A \ X).card : ℝ) ≤ (virtCut R_res A C X : ℝ))
    (hR_nbr : ∀ v ∈ Supp, 2 * s_min + endMult P' v ≤ (R_res.neighborFinset v ∩ A).card)
    (hdel_budget : ((P'.card * (4 * L + 2) : ℕ) : ℝ) ≤
      d_tilde * (A.card : ℝ) * (s_min : ℝ) / 4)
    (hexp : (A.card : ℝ) / 2 <
      (s_min : ℝ) * (1 + d_tilde * (A.card : ℝ) / (4 * Δ_R)) ^ L)
    (hA_pos : 0 < A.card) (hd_pos : 0 < d_tilde) (hΔ_pos : 0 < Δ_R)
    (hs_pos : 0 < s_min) (hL_pos : 0 < L) :
    ∃ R_used : SimpleGraph V, R_used ≤ R_res ∧
      HasCycleEdgeDecomp (G_paths ⊔ R_used) P'.card := by
  have hind : ∀ F : Finset (List V), F ⊆ P' →
      ∃ R_used : SimpleGraph V,
        R_used ≤ R_res ∧
        R_used.edgeFinset.card ≤ F.card * (4 * L + 2) ∧
        (∀ x y, R_used.Adj x y → ¬ (x ∈ Supp ∧ y ∈ Supp)) ∧
        (∀ x ∈ Supp, R_used.degree x ≤ endMult F x) ∧
        HasCycleEdgeDecomp (pathsGraph F ⊔ R_used) F.card := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨⊥, bot_le, ?_, fun _ _ h => False.elim h, fun _ _ => ?_, ?_⟩
      · simp
      · simp [SimpleGraph.degree]
      · rw [pathsGraph_empty, bot_sup_eq, Finset.card_empty]
        exact hasCycleEdgeDecomp_bot
    | @insert p F hpF ih =>
      intro hsub
      have hpP' : p ∈ P' := hsub (Finset.mem_insert_self p F)
      have hFP' : F ⊆ P' := (Finset.subset_insert p F).trans hsub
      obtain ⟨R_used, hRu_le, hRu_edges, hRu_noSupp, hRu_deg, hRu_decomp⟩ := ih hFP'
      rcases hP'.1 p hpP' with ⟨hp_len, hp_nd, hp_ch⟩
      have hp_ne : p ≠ [] := by intro h; simp [h] at hp_len
      have hp_supp : ∀ x ∈ p, x ∈ Supp := mem_supp_of_isChain hGp_supp hp_len hp_ch
      set u := p.head hp_ne
      set v := p.getLast hp_ne
      have hu_supp : u ∈ Supp := hp_supp u (List.head_mem hp_ne)
      have hv_supp : v ∈ Supp := hp_supp v (List.getLast_mem hp_ne)
      have huv_ne : u ≠ v := head_ne_getLast_of_nodup hp_len hp_nd
      -- Available reservoir `R' = R_res \ R_used`.
      set R' := R_res \ R_used
      have hR'_le : R' ≤ R_res := sdiff_le
      have hR_sdiff_R' : R_res \ R' = R_used := by
        ext x y
        simp only [R', sdiff_adj]
        constructor
        · rintro ⟨h1, h2⟩
          by_contra hnu
          exact h2 ⟨h1, hnu⟩
        · intro hu'
          exact ⟨hRu_le hu', fun h => h.2 hu'⟩
      have hR'_nbr : ∀ x ∈ Supp, 2 * s_min ≤ (R'.neighborFinset x ∩ A).card := by
        intro x hx
        have h1 := hR_nbr x hx
        have h2 : endMult F x ≤ endMult P' x :=
          Finset.card_le_card (Finset.filter_subset_filter _ hFP')
        have h3 := (hRu_deg x hx).trans h2
        have hsplit : R_res.neighborFinset x ∩ A ⊆
            (R'.neighborFinset x ∩ A) ∪ R_used.neighborFinset x := by
          intro y hy
          rw [Finset.mem_inter, mem_neighborFinset] at hy
          rw [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
          by_cases h : R_used.Adj x y
          · exact Or.inr h
          · exact Or.inl ⟨⟨hy.1, h⟩, hy.2⟩
        have hcard : (R_res.neighborFinset x ∩ A).card ≤
            (R'.neighborFinset x ∩ A).card + R_used.degree x := by
          rw [SimpleGraph.degree]
          exact (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
        omega
      -- Choose disjoint neighbor sets `S, T ⊆ A` of `u, v` of size `s_min`.
      have hSu_card : s_min ≤ (R'.neighborFinset u ∩ A).card := by
        have := hR'_nbr u hu_supp; omega
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hSu_card
      have hTv_card : s_min ≤ ((R'.neighborFinset v ∩ A) \ S).card := by
        have h1 := hR'_nbr v hv_supp
        have h2 : (R'.neighborFinset v ∩ A).card - S.card ≤ ((R'.neighborFinset v ∩ A) \ S).card :=
          Finset.le_card_sdiff S (R'.neighborFinset v ∩ A)
        omega
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hTv_card
      have hS_A : S ⊆ A := hS_sub.trans Finset.inter_subset_right
      have hT_A : T ⊆ A := (hT_sub.trans Finset.sdiff_subset).trans Finset.inter_subset_right
      have hST_disj : Disjoint S T :=
        Finset.disjoint_sdiff.mono_right hT_sub
      -- Deletion bound for `R' ≤ R_res`.
      have hdel_R' : ((R_res \ R').edgeFinset.card : ℝ) ≤
          d_tilde * (A.card : ℝ) * (s_min : ℝ) / 4 := by
        have hcard_eq : (R_res \ R').edgeFinset.card = R_used.edgeFinset.card := by
          congr 1
          ext e
          simp only [mem_edgeFinset, hR_sdiff_R']
        rw [hcard_eq]
        have hle_nat : R_used.edgeFinset.card ≤ P'.card * (4 * L + 2) :=
          hRu_edges.trans (Nat.mul_le_mul_right _ (Finset.card_le_card hFP'))
        have hle_real : (R_used.edgeFinset.card : ℝ) ≤ ((P'.card * (4 * L + 2) : ℕ) : ℝ) := by
          exact_mod_cast hle_nat
        exact le_trans hle_real hdel_budget
      -- Obtain short simple path `Q` in `R'[A ∪ C]` from `a ∈ S` to `b ∈ T`.
      obtain ⟨Q, hQ_ge2, hQ_le, hQ_nd, hQ_ch, hQ_verts, a, haS, b, hbT, hQ_hd, hQ_lt⟩ :=
        exists_short_path_in_virtCutDense hR'_le hAC_disj hST_disj hS_A hT_A
          (le_of_eq hS_card.symm) (le_of_eq hT_card.symm)
          hs_pos hA_pos hd_pos hΔ_pos hL_pos (by convert hR_deg) (by convert hR_vcut)
          (by convert hdel_R') hexp
      have hQ_ne : Q ≠ [] := by intro h; simp [h] at hQ_ge2
      have ha_adj : R'.Adj u a := (mem_neighborFinset R' u a).mp (Finset.mem_inter.mp (hS_sub haS)).1
      have hb_adj : R'.Adj v b :=
        (mem_neighborFinset R' v b).mp (Finset.mem_inter.mp (Finset.sdiff_subset (hT_sub hbT))).1
      have ha_A : a ∈ A := hS_A haS
      have hb_A : b ∈ A := hT_A hbT
      have hvb_ne : v ≠ b := fun h =>
        Finset.disjoint_left.mp hSupp_disj hv_supp (h ▸ Finset.mem_union_left C hb_A)
      have hau_ne : a ≠ u := fun h =>
        Finset.disjoint_left.mp hSupp_disj hu_supp (h ▸ Finset.mem_union_left C ha_A)
      -- Define the single-step reservoir edges `R_step` and single-path graph `G_p`.
      set G_p : SimpleGraph V := SimpleGraph.fromEdgeSet {e | e ∈ listEdges p}
      set R_step : SimpleGraph V :=
        SimpleGraph.fromEdgeSet ({s(v, b), s(a, u)} ∪ {e | e ∈ listEdges Q})
      have hRstep_le_R' : R_step ≤ R' := by
        intro x y hxy
        simp only [R_step, SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq] at hxy
        rcases hxy.1 with (h1 | h2) | h3
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hb_adj
          · exact hb_adj.symm
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ha_adj.symm
          · exact ha_adj
        · exact listEdges_subset_of_isChain hQ_ch _ h3
      have hRstep_le_Rres : R_step ≤ R_res := hRstep_le_R'.trans hR'_le
      have hRu_disj_Rstep : Disjoint R_used R_step := by
        rw [disjoint_iff]
        ext x y
        simp only [inf_adj, bot_adj, iff_false, not_and]
        intro h1 h2
        exact (hRstep_le_R' h2).2 h1
      have hRstep_noSupp : ∀ x y, R_step.Adj x y → ¬ (x ∈ Supp ∧ y ∈ Supp) := by
        intro x y hxy ⟨hx, hy⟩
        simp only [R_step, SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq] at hxy
        rcases hxy.1 with (h1 | h2) | h3
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.disjoint_left.mp hSupp_disj hy (Finset.mem_union_left C hb_A)
          · exact Finset.disjoint_left.mp hSupp_disj hx (Finset.mem_union_left C hb_A)
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.disjoint_left.mp hSupp_disj hx (Finset.mem_union_left C ha_A)
          · exact Finset.disjoint_left.mp hSupp_disj hy (Finset.mem_union_left C ha_A)
        · exact Finset.disjoint_left.mp hSupp_disj hx (hQ_verts x (listEdges_mem_verts h3).1)
      have hRstep_edges : R_step.edgeFinset.card ≤ 4 * L + 2 := by
        have hsub_e : R_step.edgeFinset ⊆
            ({s(v, b), s(a, u)} : Finset (Sym2 V)) ∪ (listEdges Q).toFinset := by
          intro e he
          rw [mem_edgeFinset] at he
          rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]
          induction e using Sym2.ind with
          | _ x y =>
            simp only [R_step, mem_edgeSet, SimpleGraph.fromEdgeSet_adj, Set.mem_union,
              Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at he
            rcases he.1 with (h1 | h2) | h3
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · exact Or.inr h3
        calc R_step.edgeFinset.card
            ≤ (({s(v, b), s(a, u)} : Finset (Sym2 V)) ∪ (listEdges Q).toFinset).card :=
              Finset.card_le_card hsub_e
          _ ≤ ({s(v, b), s(a, u)} : Finset (Sym2 V)).card + (listEdges Q).toFinset.card :=
              Finset.card_union_le _ _
          _ ≤ 2 + (listEdges Q).length :=
              Nat.add_le_add (Finset.card_le_two) (List.toFinset_card_le _)
          _ = 2 + (Q.length - 1) := by rw [listEdges_length]
          _ ≤ 4 * L + 2 := by omega
      have hRstep_deg_supp : ∀ x ∈ Supp, R_step.degree x ≤ if isEndpoint p x then 1 else 0 := by
        intro x hx
        have hnb_sub : ∀ y, R_step.Adj x y → (x = u ∧ y = a) ∨ (x = v ∧ y = b) := by
          intro y hxy
          simp only [R_step, SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_ofPred_eq] at hxy
          rcases hxy.1 with (h1 | h2) | h3
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact False.elim (Finset.disjoint_left.mp hSupp_disj hx (Finset.mem_union_left C hb_A))
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact False.elim (Finset.disjoint_left.mp hSupp_disj hx (Finset.mem_union_left C ha_A))
            · exact Or.inl ⟨rfl, rfl⟩
          · exact False.elim (Finset.disjoint_left.mp hSupp_disj hx (hQ_verts x (listEdges_mem_verts h3).1))
        by_cases hxu : x = u
        · have hend : isEndpoint p x := by
            left; rw [hxu, List.head?_eq_some_head hp_ne]
          rw [if_pos hend, SimpleGraph.degree]
          have hsub_nb : R_step.neighborFinset x ⊆ {a} := by
            intro y hy
            rw [mem_neighborFinset] at hy
            rw [Finset.mem_singleton]
            rcases hnb_sub y hy with ⟨_, rfl⟩ | ⟨hxv, _⟩
            · rfl
            · exact False.elim (huv_ne (hxu.symm.trans hxv))
          exact (Finset.card_le_card hsub_nb).trans (by simp)
        · by_cases hxv : x = v
          · have hend : isEndpoint p x := by
              right; rw [hxv, List.getLast?_eq_some_getLast hp_ne]
            rw [if_pos hend, SimpleGraph.degree]
            have hsub_nb : R_step.neighborFinset x ⊆ {b} := by
              intro y hy
              rw [mem_neighborFinset] at hy
              rw [Finset.mem_singleton]
              rcases hnb_sub y hy with ⟨hxu', _⟩ | ⟨_, rfl⟩
              · exact False.elim (hxu hxu')
              · rfl
            exact (Finset.card_le_card hsub_nb).trans (by simp)
          · have hnotend : ¬ isEndpoint p x := by
              rw [isEndpoint_iff_of_ne_nil hp_ne]
              push Not
              exact ⟨hxu, hxv⟩
            rw [if_neg hnotend, SimpleGraph.degree, Nat.le_zero, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro y hy
            rw [mem_neighborFinset] at hy
            rcases hnb_sub y hy with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact hxu h1
            · exact hxv h2
      -- Construct the simple cycle `p ++ Q.reverse` in `G_cyc := G_p ⊔ R_step`.
      set G_cyc : SimpleGraph V := G_p ⊔ R_step
      let C_list : List V := p ++ Q.reverse
      have hQr_ne : Q.reverse ≠ [] := by simpa using hQ_ne
      have hC_ne : C_list ≠ [] := by simp [C_list, hp_ne]
      have hQr_hd : Q.reverse.head hQr_ne = b := by
        have h1 : Q.reverse.head? = some b := by simp [hQ_lt]
        rw [List.head?_eq_some_head hQr_ne, Option.some.injEq] at h1
        exact h1
      have hQr_lt : Q.reverse.getLast hQr_ne = a := by
        have h1 : Q.reverse.getLast? = some a := by simp [hQ_hd]
        rw [List.getLast?_eq_some_getLast hQr_ne, Option.some.injEq] at h1
        exact h1
      have hC_hd : C_list.head hC_ne = u := List.head_append_of_ne_nil hp_ne
      have hC_lt : C_list.getLast hC_ne = a := by
        rw [List.getLast_append_of_ne_nil hC_ne hQr_ne, hQr_lt]
      have hC_nd : C_list.Nodup := by
        rw [List.nodup_append]
        refine ⟨hp_nd, List.nodup_reverse.mpr hQ_nd, ?_⟩
        intro x hx y hy hxy
        subst hxy
        exact Finset.disjoint_left.mp hSupp_disj (hp_supp x hx) (hQ_verts x (List.mem_reverse.mp hy))
      have hC_len3 : 3 ≤ C_list.length := by
        simp only [C_list, List.length_append, List.length_reverse]
        omega
      have hp_ch_Gcyc : p.IsChain G_cyc.Adj := by
        rw [isChain_iff_listEdges_subset]
        intro e he
        have heGp : e ∈ G_paths.edgeSet := listEdges_subset_of_isChain hp_ch e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet] at heGp ⊢
          exact Or.inl ⟨he, heGp.ne⟩
      have hQr_ch_Gcyc : Q.reverse.IsChain G_cyc.Adj := by
        rw [isChain_iff_listEdges_subset]
        intro e he
        rw [listEdges_reverse, List.mem_reverse] at he
        have heR' : e ∈ R'.edgeSet := listEdges_subset_of_isChain hQ_ch e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet] at heR' ⊢
          exact Or.inr ⟨Or.inr he, heR'.ne⟩
      have hvb_Gcyc : G_cyc.Adj v b := Or.inr ⟨Or.inl (Or.inl rfl), hvb_ne⟩
      have hau_Gcyc : G_cyc.Adj a u := Or.inr ⟨Or.inl (Or.inr rfl), hau_ne⟩
      have hC_ch : C_list.IsChain G_cyc.Adj := by
        rw [List.isChain_append]
        refine ⟨hp_ch_Gcyc, hQr_ch_Gcyc, ?_⟩
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast hp_ne, Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_eq_some_head hQr_ne, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy, hQr_hd]
        exact hvb_Gcyc
      have hC_close : G_cyc.Adj (C_list.getLast hC_ne) (C_list.head hC_ne) := by
        rw [hC_lt, hC_hd]
        exact hau_Gcyc
      let H_cyc : G_cyc.Subgraph := cycleSubgraphOfList G_cyc C_list hC_ne hC_ch hC_close
      have hH_valid : IsCycleOrEdgeGraph H_cyc.coe :=
        cycleSubgraphOfList_isCycleOrEdge G_cyc hC_ne hC_ch hC_nd hC_len3 hC_close
      have hH_edges : H_cyc.edgeSet = G_cyc.edgeSet := by
        rw [cycleSubgraphOfList_edgeSet, hC_lt, hC_hd]
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
            mem_edgeSet, G_cyc, sup_adj, G_p, R_step, SimpleGraph.fromEdgeSet_adj, C_list,
            listEdges_append_nonempty hp_ne hQr_ne, List.mem_append, List.mem_cons,
            hQr_hd, listEdges_reverse, List.mem_reverse]
          constructor
          · rintro ((he_p | h_vb | he_Q) | h_au)
            · have hne : x ≠ y := (listEdges_subset_of_isChain hp_ch _ he_p).ne
              exact Or.inl ⟨he_p, hne⟩
            · have hne : x ≠ y := by
                rw [Sym2.eq_iff] at h_vb
                rcases h_vb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hvb_ne
                · exact hvb_ne.symm
              exact Or.inr ⟨Or.inl (Or.inl h_vb), hne⟩
            · have hne : x ≠ y := (R'.mem_edgeSet.mp (listEdges_subset_of_isChain hQ_ch _ he_Q)).ne
              exact Or.inr ⟨Or.inr he_Q, hne⟩
            · have hne : x ≠ y := by
                rw [Sym2.eq_iff] at h_au
                rcases h_au with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hau_ne
                · exact hau_ne.symm
              exact Or.inr ⟨Or.inl (Or.inr h_au), hne⟩
          · rintro (⟨he_p, _⟩ | ⟨(h_vb | h_au) | he_Q, _⟩)
            · exact Or.inl (Or.inl he_p)
            · exact Or.inl (Or.inr (Or.inl h_vb))
            · exact Or.inr h_au
            · exact Or.inl (Or.inr (Or.inr he_Q))
      have hGcyc_decomp : HasCycleEdgeDecomp G_cyc 1 := by
        refine ⟨{H_cyc}, ?_, ⟨?_, ?_⟩, by simp⟩
        · intro K hK; rw [Finset.mem_singleton.mp hK]; exact hH_valid
        · intro K₁ hK₁ K₂ hK₂ hne
          rw [Finset.mem_singleton.mp hK₁, Finset.mem_singleton.mp hK₂] at hne
          exact False.elim (hne rfl)
        · simp [hH_edges]
      -- Disjointness between `(pathsGraph F ⊔ R_used)` and `G_cyc = G_p ⊔ R_step`.
      have hPF_le_Gp : pathsGraph F ≤ G_paths := by
        intro x y hxy
        rw [pathsGraph, SimpleGraph.fromEdgeSet_adj] at hxy
        rcases Set.mem_iUnion₂.mp hxy.1 with ⟨q, hqF, heq⟩
        exact listEdges_subset_of_isChain (hP'.1 q (hFP' hqF)).2.2 _ heq
      have hGp_le_Gp : G_p ≤ G_paths := by
        intro x y hxy
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        exact listEdges_subset_of_isChain hp_ch _ hxy.1
      have hPF_disj_Gp : Disjoint (pathsGraph F) G_p := by
        rw [disjoint_iff]
        ext x y
        simp only [inf_adj, bot_adj, iff_false, not_and]
        intro h1 h2
        rw [pathsGraph, SimpleGraph.fromEdgeSet_adj] at h1
        rw [SimpleGraph.fromEdgeSet_adj] at h2
        rcases Set.mem_iUnion₂.mp h1.1 with ⟨q, hqF, heq⟩
        have hqp : q ≠ p := fun h => hpF (h ▸ hqF)
        exact Set.disjoint_left.mp (hP'.2.1 (hFP' hqF) hpP' hqp) heq h2.1
      have hdisj_comb : Disjoint (pathsGraph F ⊔ R_used) G_cyc := by
        rw [disjoint_iff]
        ext x y
        simp only [inf_adj, sup_adj, bot_adj, iff_false, not_and]
        rintro (h1 | h1) (h2 | h2)
        · have : (pathsGraph F ⊓ G_p).Adj x y := ⟨h1, h2⟩
          rw [disjoint_iff.mp hPF_disj_Gp] at this
          exact this
        · exact hRstep_noSupp x y h2 (hGp_supp x y (hPF_le_Gp h1))
        · exact hRu_noSupp x y h1 (hGp_supp x y (hGp_le_Gp h2))
        · have : (R_used ⊓ R_step).Adj x y := ⟨h1, h2⟩
          rw [disjoint_iff.mp hRu_disj_Rstep] at this
          exact this
      have hsup_eq : (pathsGraph F ⊔ R_used) ⊔ G_cyc =
          pathsGraph (insert p F) ⊔ (R_used ⊔ R_step) := by
        rw [pathsGraph_insert]
        ext x y
        simp only [G_cyc, sup_adj]
        tauto
      refine ⟨R_used ⊔ R_step, sup_le hRu_le hRstep_le_Rres, ?_, ?_, ?_, ?_⟩
      · have hsub_ef : (R_used ⊔ R_step).edgeFinset ⊆ R_used.edgeFinset ∪ R_step.edgeFinset := by
          intro e he
          rw [mem_edgeFinset] at he
          rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset]
          induction e using Sym2.ind with
          | _ x y => exact he
        have hcalc : (R_used ⊔ R_step).edgeFinset.card ≤ (insert p F).card * (4 * L + 2) := by
          calc (R_used ⊔ R_step).edgeFinset.card
              ≤ (R_used.edgeFinset ∪ R_step.edgeFinset).card := Finset.card_le_card hsub_ef
            _ ≤ R_used.edgeFinset.card + R_step.edgeFinset.card := Finset.card_union_le _ _
            _ ≤ F.card * (4 * L + 2) + (4 * L + 2) := Nat.add_le_add hRu_edges hRstep_edges
            _ = (F.card + 1) * (4 * L + 2) := by ring
            _ = (insert p F).card * (4 * L + 2) := by rw [Finset.card_insert_of_notMem hpF]
        convert hcalc
      · intro x y hxy
        rcases hxy with h1 | h2
        · exact hRu_noSupp x y h1
        · exact hRstep_noSupp x y h2
      · intro x hx
        have hdeg_le : (R_used ⊔ R_step).degree x ≤ R_used.degree x + R_step.degree x := by
          simp only [SimpleGraph.degree]
          have hsub_nb : (R_used ⊔ R_step).neighborFinset x ⊆
              R_used.neighborFinset x ∪ R_step.neighborFinset x := by
            intro y hy
            rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
            exact (mem_neighborFinset (R_used ⊔ R_step) x y).mp hy
          exact (Finset.card_le_card hsub_nb).trans (Finset.card_union_le _ _)
        rw [endMult_insert_of_notMem hpF x]
        exact hdeg_le.trans (Nat.add_le_add (hRu_deg x hx) (hRstep_deg_supp x hx))
      · rw [← hsup_eq, Finset.card_insert_of_notMem hpF]
        exact hasCycleEdgeDecomp_sup hdisj_comb hRu_decomp hGcyc_decomp
  obtain ⟨R_used, hRu_le, _, _, _, hdecomp⟩ := hind P' Finset.Subset.rfl
  have hPG_eq : pathsGraph P' = G_paths := by
    ext u v
    rw [pathsGraph, SimpleGraph.fromEdgeSet_adj, hP'.2.2, mem_edgeSet]
    exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩
  rw [hPG_eq] at hdecomp
  exact ⟨R_used, hRu_le, hdecomp⟩

end ClosePaths

section OnePhaseAbsorb

open Classical in
/-- **Single-phase absorption**:
Any subgraph `G_ph` supported on `Supp ⊆ U_a ∪ W_a` (disjoint from `A_r ∪ C_s` and from `R_res`)
can be absorbed using a subgraph `R_used ≤ R_res` into at most `3 * (U_a.card + W_a.card)`
simple cycles and single edges. -/
theorem absorb_one_phase {V : Type*} [Fintype V] [DecidableEq V]
    {G_ph R_res : SimpleGraph V} {Supp U_a W_a A_r C_s : Finset V}
    {d_tilde Δ_R : ℝ} {s_min L : ℕ}
    (hSupp_sub : Supp ⊆ U_a ∪ W_a)
    (hSupp_disj : Disjoint Supp (A_r ∪ C_s))
    (hAC_disj : Disjoint A_r C_s)
    (hGph_supp : ∀ u v, G_ph.Adj u v → u ∈ Supp ∧ v ∈ Supp)
    (hGph_disj_R : Disjoint G_ph R_res)
    (hR_deg : ∀ v ∈ A_r ∪ C_s, (R_res.degree v : ℝ) ≤ Δ_R)
    (hR_vcut : ∀ X : Finset V, X ⊆ A_r →
      d_tilde * (X.card : ℝ) * ((A_r \ X).card : ℝ) ≤ (virtCut R_res A_r C_s X : ℝ))
    (hR_nbr : ∀ v ∈ Supp,
      2 * s_min + Nat.sqrt (2 * (U_a.card + W_a.card)) ≤ (R_res.neighborFinset v ∩ A_r).card)
    (hBudget_del : (((U_a.card + W_a.card) * (4 * L + 2) : ℕ) : ℝ) ≤
      d_tilde * (A_r.card : ℝ) * (s_min : ℝ) / 4)
    (hBudget_exp : (A_r.card : ℝ) / 2 <
      (s_min : ℝ) * (1 + d_tilde * (A_r.card : ℝ) / (4 * Δ_R)) ^ L)
    (hA_pos : 0 < A_r.card) (hd_pos : 0 < d_tilde) (hΔ_pos : 0 < Δ_R)
    (hs_pos : 0 < s_min) (hL_pos : 0 < L) :
    ∃ R_used : SimpleGraph V, R_used ≤ R_res ∧
      HasCycleEdgeDecomp (G_ph ⊔ R_used) (3 * (U_a.card + W_a.card)) := by
  obtain ⟨P, hP, hP_card⟩ := exists_path_decomp_supported G_ph Supp hGph_supp
  have hSupp_le : Supp.card ≤ U_a.card + W_a.card :=
    (Finset.card_le_card hSupp_sub).trans (Finset.card_union_le U_a W_a)
  have hP_le : P.card ≤ U_a.card + W_a.card := hP_card.trans hSupp_le
  obtain ⟨G_p, G_e, P', hGpGe_disj, hGpGe_eq, hP', hP'_card, hGe_edges, hP'_endMult⟩ :=
    sparseends hP
  have hGp_supp : ∀ u v, G_p.Adj u v → u ∈ Supp ∧ v ∈ Supp := by
    intro u v huv
    have : G_ph.Adj u v := by rw [← hGpGe_eq]; exact Or.inl huv
    exact hGph_supp u v this
  have hR_nbr' : ∀ v ∈ Supp, 2 * s_min + endMult P' v ≤ (R_res.neighborFinset v ∩ A_r).card := by
    intro v hv
    have h1 := hP'_endMult v
    have h2 : Nat.sqrt (2 * P.card) ≤ Nat.sqrt (2 * (U_a.card + W_a.card)) :=
      Nat.sqrt_le_sqrt (by omega)
    have h3 := hR_nbr v hv
    omega
  have hdel_budget : ((P'.card * (4 * L + 2) : ℕ) : ℝ) ≤
      d_tilde * (A_r.card : ℝ) * (s_min : ℝ) / 4 := by
    have hnat : P'.card * (4 * L + 2) ≤ (U_a.card + W_a.card) * (4 * L + 2) :=
      Nat.mul_le_mul_right _ (hP'_card.trans hP_le)
    have hreal : ((P'.card * (4 * L + 2) : ℕ) : ℝ) ≤
        (((U_a.card + W_a.card) * (4 * L + 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    exact le_trans hreal hBudget_del
  obtain ⟨R_used, hRu_le, hGpRu_decomp⟩ :=
    nice0_close_paths hSupp_disj hAC_disj hGp_supp hP' hR_deg hR_vcut hR_nbr'
      hdel_budget hBudget_exp hA_pos hd_pos hΔ_pos hs_pos hL_pos
  have hGe_decomp : HasCycleEdgeDecomp G_e G_e.edgeFinset.card :=
    hasCycleEdgeDecomp_of_edgeFinset_card G_e
  have hdisj : Disjoint (G_p ⊔ R_used) G_e := by
    have hGe_le : G_e ≤ G_ph := by rw [← hGpGe_eq]; exact le_sup_right
    have hRu_Ge : Disjoint R_used G_e := (hGph_disj_R.mono hGe_le hRu_le).symm
    exact disjoint_sup_left.mpr ⟨hGpGe_disj, hRu_Ge⟩
  have hsup_eq : (G_p ⊔ R_used) ⊔ G_e = G_ph ⊔ R_used := by
    rw [← hGpGe_eq]
    ext u v
    simp only [sup_adj]
    tauto
  have hcomb := hasCycleEdgeDecomp_sup hdisj hGpRu_decomp hGe_decomp
  rw [hsup_eq] at hcomb
  have hbound : P'.card + G_e.edgeFinset.card ≤ 3 * (U_a.card + W_a.card) := by omega
  exact ⟨R_used, hRu_le, hcomb.mono hbound⟩

end OnePhaseAbsorb

section SixPhaseAbsorb

open Classical in
/-- **Six-phase cluster absorption theorem**:
Given a cluster graph `G_a = G_minus ⊔ ⨆ j : Fin 6, R_star j` supported on `U_a ∪ W_a` (with no
edges inside `W_a`), partitioned into `U_a = A 0 ∪ A 1 ∪ A 2` and `W_a = C 0 ∪ C 1`, where each
reservoir `R_star j` satisfies degree, cross-degree, and virtual cut-density bounds and their union
is `(1/25, 50)`-sparse on `U_a ∪ W_a`, `G_a` admits a cycle-edge decomposition of size at most
`(18 + sparseDecompConst (1 / 25) 50) * (U_a.card + W_a.card)`. -/
theorem absorb_six_phases {V : Type*} [Fintype V] [DecidableEq V]
    {G_a G_minus : SimpleGraph V} {R_star : Fin 6 → SimpleGraph V}
    {U_a W_a : Finset V} {A : Fin 3 → Finset V} {C : Fin 2 → Finset V}
    {d_tilde Δ_R : ℝ} {s_min L : ℕ}
    (hUW_disj : Disjoint U_a W_a)
    (hA_disj : Pairwise (fun r₁ r₂ => Disjoint (A r₁) (A r₂)))
    (hA_union : Finset.univ.biUnion A = U_a)
    (hC_disj : Disjoint (C 0) (C 1))
    (hC_union : C 0 ∪ C 1 = W_a)
    (hG_supp : ∀ u v, G_a.Adj u v →
      (u ∈ U_a ∧ v ∈ U_a) ∨ (u ∈ U_a ∧ v ∈ W_a) ∨ (u ∈ W_a ∧ v ∈ U_a))
    (hR_disj : Pairwise (fun j₁ j₂ => Disjoint (R_star j₁) (R_star j₂)))
    (hGm_disj : ∀ j : Fin 6, Disjoint G_minus (R_star j))
    (hG_eq : G_a = G_minus ⊔ ⨆ j : Fin 6, R_star j)
    (hR_sparse : ∀ X : Finset V, X ⊆ U_a ∪ W_a → X.Nonempty →
      ((inducedSubgraph (⨆ j : Fin 6, R_star j) (X : Set V)).edgeFinset.card : ℝ) ≤
        50 * (X.card : ℝ) ^ (2 - (1 : ℝ) / 25))
    (hd_pos : 0 < d_tilde)
    (hΔ_pos : 0 < Δ_R)
    (hs_pos : 0 < s_min)
    (hL_pos : 0 < L)
    (hR_deg : ∀ j : Fin 6, ∀ v ∈ U_a ∪ W_a, ((R_star j).degree v : ℝ) ≤ Δ_R)
    (hR_nbr : ∀ j : Fin 6, ∀ r : Fin 3, ∀ v ∈ U_a ∪ W_a,
      2 * s_min + Nat.sqrt (2 * (U_a.card + W_a.card)) ≤ ((R_star j).neighborFinset v ∩ A r).card)
    (hR_vcut : ∀ j : Fin 6, ∀ r : Fin 3, ∀ s : Fin 2, ∀ X : Finset V, X ⊆ A r →
      d_tilde * (X.card : ℝ) * ((A r \ X).card : ℝ) ≤ (virtCut (R_star j) (A r) (C s) X : ℝ))
    (hA_pos : ∀ r : Fin 3, 0 < (A r).card)
    (hBudget_del : ∀ r : Fin 3,
      (((U_a.card + W_a.card) * (4 * L + 2) : ℕ) : ℝ) ≤
        d_tilde * ((A r).card : ℝ) * (s_min : ℝ) / 4)
    (hBudget_exp : ∀ r : Fin 3,
      ((A r).card : ℝ) / 2 <
        (s_min : ℝ) * (1 + d_tilde * ((A r).card : ℝ) / (4 * Δ_R)) ^ L) :
    HasCycleEdgeDecomp G_a ((18 + sparseDecompConst (1 / 25) 50) * (U_a.card + W_a.card)) := by
  -- Subset and pairwise disjointness helpers for `A 0, A 1, A 2, C 0, C 1`.
  have hA_sub_U : ∀ r : Fin 3, A r ⊆ U_a := by
    intro r v hv
    rw [← hA_union, Finset.mem_biUnion]
    exact ⟨r, Finset.mem_univ r, hv⟩
  have hC_sub_W : ∀ s : Fin 2, C s ⊆ W_a := by
    intro s
    fin_cases s
    · rw [← hC_union]; exact Finset.subset_union_left
    · rw [← hC_union]; exact Finset.subset_union_right
  have hAC_disj : ∀ (r : Fin 3) (s : Fin 2), Disjoint (A r) (C s) :=
    fun r s => hUW_disj.mono (hA_sub_U r) (hC_sub_W s)
  have hAC_sub_UW : ∀ (r : Fin 3) (s : Fin 2), A r ∪ C s ⊆ U_a ∪ W_a :=
    fun r s => Finset.union_subset_union (hA_sub_U r) (hC_sub_W s)
  -- Membership exclusion helpers among the 5 pairwise disjoint parts.
  have hA_ne : ∀ {r₁ r₂ : Fin 3} {x : V}, r₁ ≠ r₂ → x ∈ A r₁ → x ∉ A r₂ :=
    fun hne h1 => Finset.disjoint_left.mp (hA_disj hne) h1
  have hAC_ne : ∀ {r : Fin 3} {s : Fin 2} {x : V}, x ∈ A r → x ∉ C s :=
    fun h1 => Finset.disjoint_left.mp (hAC_disj _ _) h1
  have hC01_ne : ∀ {x : V}, x ∈ C 0 → x ∉ C 1 :=
    fun h1 => Finset.disjoint_left.mp hC_disj h1
  -- Define the 6 edge-disjoint phases of `G_minus`, their supports, and target pairs `(r j, s j)`.
  let G_ph : Fin 6 → SimpleGraph V := fun j =>
    match j with
    | ⟨0, _⟩ => inducedSubgraph G_minus (A 0 : Set V) ⊔ bipSubgraph G_minus (A 0 : Set V) (C 0 : Set V)
    | ⟨1, _⟩ => inducedSubgraph G_minus (A 1 : Set V) ⊔ bipSubgraph G_minus (A 1 : Set V) (C 0 : Set V)
    | ⟨2, _⟩ => inducedSubgraph G_minus (A 2 : Set V) ⊔ bipSubgraph G_minus (A 2 : Set V) (C 0 : Set V)
    | ⟨3, _⟩ => bipSubgraph G_minus (A 0 : Set V) (A 1 : Set V) ⊔ bipSubgraph G_minus (A 0 : Set V) (C 1 : Set V)
    | ⟨4, _⟩ => bipSubgraph G_minus (A 1 : Set V) (A 2 : Set V) ⊔ bipSubgraph G_minus (A 1 : Set V) (C 1 : Set V)
    | ⟨5, _⟩ => bipSubgraph G_minus (A 2 : Set V) (A 0 : Set V) ⊔ bipSubgraph G_minus (A 2 : Set V) (C 1 : Set V)
  let Supp : Fin 6 → Finset V := fun j =>
    match j with
    | ⟨0, _⟩ => A 0 ∪ C 0
    | ⟨1, _⟩ => A 1 ∪ C 0
    | ⟨2, _⟩ => A 2 ∪ C 0
    | ⟨3, _⟩ => A 0 ∪ A 1 ∪ C 1
    | ⟨4, _⟩ => A 1 ∪ A 2 ∪ C 1
    | ⟨5, _⟩ => A 2 ∪ A 0 ∪ C 1
  let rTgt : Fin 6 → Fin 3 := fun j =>
    match j with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 2
    | ⟨4, _⟩ => 0
    | ⟨5, _⟩ => 1
  let sTgt : Fin 6 → Fin 2 := fun j =>
    match j with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 0
    | ⟨5, _⟩ => 0
  -- Each phase is a subgraph of `G_minus`.
  have hGph_le : ∀ j : Fin 6, G_ph j ≤ G_minus := by
    intro j
    fin_cases j <;> exact sup_le (by first | exact inducedSubgraph_le _ _ | exact bipSubgraph_le _ _ _)
      (bipSubgraph_le _ _ _)
  -- The 6 phases partition `G_minus` (pairwise edge-disjoint and supremum equals `G_minus`).
  let partIdx : V → ℕ := fun x =>
    if x ∈ A 0 then 0 else if x ∈ A 1 then 1 else if x ∈ A 2 then 2
    else if x ∈ C 0 then 3 else if x ∈ C 1 then 4 else 5
  have hpA0 : ∀ {x : V}, x ∈ A 0 → partIdx x = 0 := fun hx => by simp [partIdx, hx]
  have hpA1 : ∀ {x : V}, x ∈ A 1 → partIdx x = 1 := fun hx => by
    simp [partIdx, hx, hA_ne (by decide : (1 : Fin 3) ≠ 0) hx]
  have hpA2 : ∀ {x : V}, x ∈ A 2 → partIdx x = 2 := fun hx => by
    simp [partIdx, hx, hA_ne (by decide : (2 : Fin 3) ≠ 0) hx,
      hA_ne (by decide : (2 : Fin 3) ≠ 1) hx]
  have hpC0 : ∀ {x : V}, x ∈ C 0 → partIdx x = 3 := by
    intro x hx
    have h0 : x ∉ A 0 := fun h => hAC_ne h hx
    have h1 : x ∉ A 1 := fun h => hAC_ne h hx
    have h2 : x ∉ A 2 := fun h => hAC_ne h hx
    simp [partIdx, hx, h0, h1, h2]
  have hpC1 : ∀ {x : V}, x ∈ C 1 → partIdx x = 4 := by
    intro x hx
    have h0 : x ∉ A 0 := fun h => hAC_ne h hx
    have h1 : x ∉ A 1 := fun h => hAC_ne h hx
    have h2 : x ∉ A 2 := fun h => hAC_ne h hx
    have h3 : x ∉ C 0 := fun h => hC01_ne h hx
    simp [partIdx, hx, h0, h1, h2, h3]
  let edgePhase : V → V → Fin 6 := fun u v =>
    match partIdx u, partIdx v with
    | 0, 0 | 0, 3 | 3, 0 => 0
    | 1, 1 | 1, 3 | 3, 1 => 1
    | 2, 2 | 2, 3 | 3, 2 => 2
    | 0, 1 | 1, 0 | 0, 4 | 4, 0 => 3
    | 1, 2 | 2, 1 | 1, 4 | 4, 1 => 4
    | _, _ => 5
  have hedgePhase : ∀ (j : Fin 6) (u v : V), (G_ph j).Adj u v → edgePhase u v = j := by
    intro j u v huv
    fin_cases j
    · simp only [G_ph, sup_adj, inducedSubgraph, bipSubgraph, SetLike.mem_coe] at huv
      rcases huv with ⟨hu, hv, _⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · simp [edgePhase, hpA0 hu, hpA0 hv]
      · simp [edgePhase, hpA0 hu, hpC0 hv]
      · simp [edgePhase, hpC0 hu, hpA0 hv]
    · simp only [G_ph, sup_adj, inducedSubgraph, bipSubgraph, SetLike.mem_coe] at huv
      rcases huv with ⟨hu, hv, _⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · simp [edgePhase, hpA1 hu, hpA1 hv]
      · simp [edgePhase, hpA1 hu, hpC0 hv]
      · simp [edgePhase, hpC0 hu, hpA1 hv]
    · simp only [G_ph, sup_adj, inducedSubgraph, bipSubgraph, SetLike.mem_coe] at huv
      rcases huv with ⟨hu, hv, _⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · simp [edgePhase, hpA2 hu, hpA2 hv]
      · simp [edgePhase, hpA2 hu, hpC0 hv]
      · simp [edgePhase, hpC0 hu, hpA2 hv]
    · simp only [G_ph, sup_adj, bipSubgraph, SetLike.mem_coe] at huv
      rcases huv with ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · simp [edgePhase, hpA0 hu, hpA1 hv]
      · simp [edgePhase, hpA1 hu, hpA0 hv]
      · simp [edgePhase, hpA0 hu, hpC1 hv]
      · simp [edgePhase, hpC1 hu, hpA0 hv]
    · simp only [G_ph, sup_adj, bipSubgraph, SetLike.mem_coe] at huv
      rcases huv with ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · simp [edgePhase, hpA1 hu, hpA2 hv]
      · simp [edgePhase, hpA2 hu, hpA1 hv]
      · simp [edgePhase, hpA1 hu, hpC1 hv]
      · simp [edgePhase, hpC1 hu, hpA1 hv]
    · simp only [G_ph, sup_adj, bipSubgraph, SetLike.mem_coe] at huv
      rcases huv with ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · simp [edgePhase, hpA2 hu, hpA0 hv]
      · simp [edgePhase, hpA0 hu, hpA2 hv]
      · simp [edgePhase, hpA2 hu, hpC1 hv]
      · simp [edgePhase, hpC1 hu, hpA2 hv]
  have hGph_disj : Pairwise (fun j₁ j₂ => Disjoint (G_ph j₁) (G_ph j₂)) := by
    intro j₁ j₂ hne
    rw [disjoint_iff]
    ext u v
    simp only [inf_adj, bot_adj, iff_false, not_and]
    intro h1 h2
    exact hne ((hedgePhase j₁ u v h1).symm.trans (hedgePhase j₂ u v h2))
  have hGph_sup : (⨆ j : Fin 6, G_ph j) = G_minus := by
    apply le_antisymm (iSup_le hGph_le)
    intro u v huv
    rw [iSup_adj]
    have hGa : G_a.Adj u v := by rw [hG_eq]; exact Or.inl huv
    rcases hG_supp u v hGa with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [← hA_union, Finset.mem_biUnion] at hu hv
      rcases hu with ⟨r₁, _, hr₁⟩
      rcases hv with ⟨r₂, _, hr₂⟩
      fin_cases r₁ <;> fin_cases r₂
      · exact ⟨0, Or.inl ⟨hr₁, hr₂, huv⟩⟩
      · exact ⟨3, Or.inl ⟨huv, Or.inl ⟨hr₁, hr₂⟩⟩⟩
      · exact ⟨5, Or.inl ⟨huv, Or.inr ⟨hr₁, hr₂⟩⟩⟩
      · exact ⟨3, Or.inl ⟨huv, Or.inr ⟨hr₁, hr₂⟩⟩⟩
      · exact ⟨1, Or.inl ⟨hr₁, hr₂, huv⟩⟩
      · exact ⟨4, Or.inl ⟨huv, Or.inl ⟨hr₁, hr₂⟩⟩⟩
      · exact ⟨5, Or.inl ⟨huv, Or.inl ⟨hr₁, hr₂⟩⟩⟩
      · exact ⟨4, Or.inl ⟨huv, Or.inr ⟨hr₁, hr₂⟩⟩⟩
      · exact ⟨2, Or.inl ⟨hr₁, hr₂, huv⟩⟩
    · rw [← hA_union, Finset.mem_biUnion] at hu
      rw [← hC_union, Finset.mem_union] at hv
      rcases hu with ⟨r, _, hr⟩
      fin_cases r <;> rcases hv with hv0 | hv1
      · exact ⟨0, Or.inr ⟨huv, Or.inl ⟨hr, hv0⟩⟩⟩
      · exact ⟨3, Or.inr ⟨huv, Or.inl ⟨hr, hv1⟩⟩⟩
      · exact ⟨1, Or.inr ⟨huv, Or.inl ⟨hr, hv0⟩⟩⟩
      · exact ⟨4, Or.inr ⟨huv, Or.inl ⟨hr, hv1⟩⟩⟩
      · exact ⟨2, Or.inr ⟨huv, Or.inl ⟨hr, hv0⟩⟩⟩
      · exact ⟨5, Or.inr ⟨huv, Or.inl ⟨hr, hv1⟩⟩⟩
    · rw [← hC_union, Finset.mem_union] at hu
      rw [← hA_union, Finset.mem_biUnion] at hv
      rcases hv with ⟨r, _, hr⟩
      fin_cases r <;> rcases hu with hu0 | hu1
      · exact ⟨0, Or.inr ⟨huv, Or.inr ⟨hu0, hr⟩⟩⟩
      · exact ⟨3, Or.inr ⟨huv, Or.inr ⟨hu1, hr⟩⟩⟩
      · exact ⟨1, Or.inr ⟨huv, Or.inr ⟨hu0, hr⟩⟩⟩
      · exact ⟨4, Or.inr ⟨huv, Or.inr ⟨hu1, hr⟩⟩⟩
      · exact ⟨2, Or.inr ⟨huv, Or.inr ⟨hu0, hr⟩⟩⟩
      · exact ⟨5, Or.inr ⟨huv, Or.inr ⟨hu1, hr⟩⟩⟩
  -- Absorb each phase `j : Fin 6` using `absorb_one_phase`.
  have hphase_exists : ∀ j : Fin 6, ∃ R_u : SimpleGraph V,
      R_u ≤ R_star j ∧ HasCycleEdgeDecomp (G_ph j ⊔ R_u) (3 * (U_a.card + W_a.card)) := by
    intro j
    have hSupp_sub : Supp j ⊆ U_a ∪ W_a := by
      fin_cases j
      · exact Finset.union_subset_union (hA_sub_U 0) (hC_sub_W 0)
      · exact Finset.union_subset_union (hA_sub_U 1) (hC_sub_W 0)
      · exact Finset.union_subset_union (hA_sub_U 2) (hC_sub_W 0)
      · exact Finset.union_subset
          (Finset.union_subset ((hA_sub_U 0).trans Finset.subset_union_left)
            ((hA_sub_U 1).trans Finset.subset_union_left))
          ((hC_sub_W 1).trans Finset.subset_union_right)
      · exact Finset.union_subset
          (Finset.union_subset ((hA_sub_U 1).trans Finset.subset_union_left)
            ((hA_sub_U 2).trans Finset.subset_union_left))
          ((hC_sub_W 1).trans Finset.subset_union_right)
      · exact Finset.union_subset
          (Finset.union_subset ((hA_sub_U 2).trans Finset.subset_union_left)
            ((hA_sub_U 0).trans Finset.subset_union_left))
          ((hC_sub_W 1).trans Finset.subset_union_right)
    have hSupp_disj : Disjoint (Supp j) (A (rTgt j) ∪ C (sTgt j)) := by
      fin_cases j <;> dsimp only [Supp, rTgt, sTgt]
      · exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hA_disj (by decide), hAC_disj 0 1⟩,
           Finset.disjoint_union_right.mpr ⟨(hAC_disj 1 0).symm, hC_disj⟩⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hA_disj (by decide), hAC_disj 1 1⟩,
           Finset.disjoint_union_right.mpr ⟨(hAC_disj 2 0).symm, hC_disj⟩⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hA_disj (by decide), hAC_disj 2 1⟩,
           Finset.disjoint_union_right.mpr ⟨(hAC_disj 0 0).symm, hC_disj⟩⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hA_disj (by decide), hAC_disj 0 0⟩,
             Finset.disjoint_union_right.mpr ⟨hA_disj (by decide), hAC_disj 1 0⟩⟩,
           Finset.disjoint_union_right.mpr ⟨(hAC_disj 2 1).symm, hC_disj.symm⟩⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hA_disj (by decide), hAC_disj 1 0⟩,
             Finset.disjoint_union_right.mpr ⟨hA_disj (by decide), hAC_disj 2 0⟩⟩,
           Finset.disjoint_union_right.mpr ⟨(hAC_disj 0 1).symm, hC_disj.symm⟩⟩
      · exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hA_disj (by decide), hAC_disj 2 0⟩,
             Finset.disjoint_union_right.mpr ⟨hA_disj (by decide), hAC_disj 0 0⟩⟩,
           Finset.disjoint_union_right.mpr ⟨(hAC_disj 1 1).symm, hC_disj.symm⟩⟩
    have hGph_supp : ∀ u v, (G_ph j).Adj u v → u ∈ Supp j ∧ v ∈ Supp j := by
      intro u v huv
      fin_cases j
      · simp only [G_ph, sup_adj, inducedSubgraph, bipSubgraph, SetLike.mem_coe] at huv
        dsimp only [Supp]
        rcases huv with ⟨hu, hv, _⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_left _ hv⟩
        · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ hv⟩
        · exact ⟨Finset.mem_union_right _ hu, Finset.mem_union_left _ hv⟩
      · simp only [G_ph, sup_adj, inducedSubgraph, bipSubgraph, SetLike.mem_coe] at huv
        dsimp only [Supp]
        rcases huv with ⟨hu, hv, _⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_left _ hv⟩
        · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ hv⟩
        · exact ⟨Finset.mem_union_right _ hu, Finset.mem_union_left _ hv⟩
      · simp only [G_ph, sup_adj, inducedSubgraph, bipSubgraph, SetLike.mem_coe] at huv
        dsimp only [Supp]
        rcases huv with ⟨hu, hv, _⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_left _ hv⟩
        · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ hv⟩
        · exact ⟨Finset.mem_union_right _ hu, Finset.mem_union_left _ hv⟩
      · simp only [G_ph, sup_adj, bipSubgraph, SetLike.mem_coe] at huv
        dsimp only [Supp]
        rcases huv with ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
            Finset.mem_union_left _ (Finset.mem_union_right _ hv)⟩
        · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hu),
            Finset.mem_union_left _ (Finset.mem_union_left _ hv)⟩
        · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
            Finset.mem_union_right _ hv⟩
        · exact ⟨Finset.mem_union_right _ hu,
            Finset.mem_union_left _ (Finset.mem_union_left _ hv)⟩
      · simp only [G_ph, sup_adj, bipSubgraph, SetLike.mem_coe] at huv
        dsimp only [Supp]
        rcases huv with ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
            Finset.mem_union_left _ (Finset.mem_union_right _ hv)⟩
        · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hu),
            Finset.mem_union_left _ (Finset.mem_union_left _ hv)⟩
        · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
            Finset.mem_union_right _ hv⟩
        · exact ⟨Finset.mem_union_right _ hu,
            Finset.mem_union_left _ (Finset.mem_union_left _ hv)⟩
      · simp only [G_ph, sup_adj, bipSubgraph, SetLike.mem_coe] at huv
        dsimp only [Supp]
        rcases huv with ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
            Finset.mem_union_left _ (Finset.mem_union_right _ hv)⟩
        · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hu),
            Finset.mem_union_left _ (Finset.mem_union_left _ hv)⟩
        · exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
            Finset.mem_union_right _ hv⟩
        · exact ⟨Finset.mem_union_right _ hu,
            Finset.mem_union_left _ (Finset.mem_union_left _ hv)⟩
    exact absorb_one_phase hSupp_sub hSupp_disj (hAC_disj (rTgt j) (sTgt j)) hGph_supp
      ((hGm_disj j).mono_left (hGph_le j))
      (fun v hv => hR_deg j v (hAC_sub_UW (rTgt j) (sTgt j) hv))
      (hR_vcut j (rTgt j) (sTgt j))
      (fun v hv => hR_nbr j (rTgt j) v (hSupp_sub hv))
      (hBudget_del (rTgt j)) (hBudget_exp (rTgt j))
      (hA_pos (rTgt j)) hd_pos hΔ_pos hs_pos hL_pos
  choose R_used hRu_le hRu_decomp using hphase_exists
  -- Combine the 6 phase decompositions.
  let G_main : SimpleGraph V := ⨆ j : Fin 6, (G_ph j ⊔ R_used j)
  have hmain_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 6)) : Set (Fin 6))
      (fun j => G_ph j ⊔ R_used j) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, disjoint_sup_left]
    exact ⟨disjoint_sup_right.mpr ⟨hGph_disj hne, (hGm_disj j₂).mono (hGph_le j₁) (hRu_le j₂)⟩,
      disjoint_sup_right.mpr ⟨((hGm_disj j₁).mono (hGph_le j₂) (hRu_le j₁)).symm,
        (hR_disj hne).mono (hRu_le j₁) (hRu_le j₂)⟩⟩
  have hmain_biSup :=
    hasCycleEdgeDecomp_biSup (Finset.univ : Finset (Fin 6))
      (fun j => G_ph j ⊔ R_used j) (fun _ => 3 * (U_a.card + W_a.card))
      hmain_disj (fun j _ => hRu_decomp j)
  have hmain_eq : (⨆ j ∈ (Finset.univ : Finset (Fin 6)), (G_ph j ⊔ R_used j)) = G_main := by
    ext u v
    simp [G_main]
  have hmain_sum : (∑ _j : Fin 6, 3 * (U_a.card + W_a.card)) = 18 * (U_a.card + W_a.card) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hmain_eq, hmain_sum] at hmain_biSup
  -- Decompose remaining unused reservoir edges via `sparse_cycle_edge_decomp_supported`.
  let R_rem : SimpleGraph V := ⨆ j : Fin 6, (R_star j \ R_used j)
  have hRrem_le : R_rem ≤ ⨆ j : Fin 6, R_star j :=
    iSup_mono (fun j => sdiff_le)
  have hRrem_supp : ∀ u v, R_rem.Adj u v → u ∈ U_a ∪ W_a ∧ v ∈ U_a ∪ W_a := by
    intro u v huv
    have hGa : G_a.Adj u v := by
      rw [hG_eq]
      exact Or.inr (hRrem_le huv)
    rcases hG_supp u v hGa with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_left _ hv⟩
    · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ hv⟩
    · exact ⟨Finset.mem_union_right _ hu, Finset.mem_union_left _ hv⟩
  have hRrem_sparse : ∀ X : Finset V, X ⊆ U_a ∪ W_a → X.Nonempty →
      ((inducedSubgraph R_rem (X : Set V)).edgeFinset.card : ℝ) ≤
        50 * (X.card : ℝ) ^ (2 - (1 : ℝ) / 25) := by
    intro X hX hXne
    have hind_le : inducedSubgraph R_rem (X : Set V) ≤
        inducedSubgraph (⨆ j : Fin 6, R_star j) (X : Set V) :=
      fun _ _ ⟨hu, hv, h⟩ => ⟨hu, hv, hRrem_le h⟩
    have hcard_le : ((inducedSubgraph R_rem (X : Set V)).edgeFinset.card : ℝ) ≤
        ((inducedSubgraph (⨆ j : Fin 6, R_star j) (X : Set V)).edgeFinset.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (SimpleGraph.edgeFinset_mono hind_le)
    exact le_trans hcard_le (hR_sparse X hX hXne)
  have hRrem_decomp :=
    sparse_cycle_edge_decomp_supported R_rem (U_a ∪ W_a) hRrem_supp
      (by norm_num : (0 : ℝ) < 1 / 25) (by norm_num : (1 : ℝ) / 25 < 1)
      (by norm_num : (0 : ℝ) < 50) hRrem_sparse
  rw [Finset.card_union_of_disjoint hUW_disj] at hRrem_decomp
  -- Combine `G_main` and `R_rem`.
  have hdisj_main_rem : Disjoint G_main R_rem := by
    rw [disjoint_iff]
    ext u v
    simp only [G_main, R_rem, inf_adj, iSup_adj, sup_adj, sdiff_adj, bot_adj, iff_false, not_and]
    rintro ⟨j₁, h1 | h1⟩ ⟨j₂, h2, h2n⟩
    · have : (G_minus ⊓ R_star j₂).Adj u v := ⟨hGph_le j₁ h1, h2⟩
      rw [disjoint_iff.mp (hGm_disj j₂)] at this
      exact this
    · by_cases hEq : j₁ = j₂
      · subst hEq; exact h2n h1
      · have : (R_star j₁ ⊓ R_star j₂).Adj u v := ⟨hRu_le j₁ h1, h2⟩
        rw [disjoint_iff.mp (hR_disj hEq)] at this
        exact this
  have hGa_split : G_main ⊔ R_rem = G_a := by
    rw [hG_eq]
    ext u v
    simp only [G_main, R_rem, sup_adj, iSup_adj, sdiff_adj]
    constructor
    · rintro (⟨j, h | h⟩ | ⟨j, h, _⟩)
      · exact Or.inl (hGph_le j h)
      · exact Or.inr ⟨j, hRu_le j h⟩
      · exact Or.inr ⟨j, h⟩
    · rintro (h | ⟨j, h⟩)
      · rw [← hGph_sup, iSup_adj] at h
        rcases h with ⟨j, hj⟩
        exact Or.inl ⟨j, Or.inl hj⟩
      · by_cases hu : (R_used j).Adj u v
        · exact Or.inl ⟨j, Or.inr hu⟩
        · exact Or.inr ⟨j, h, hu⟩
  have hfinal := hasCycleEdgeDecomp_sup hdisj_main_rem hmain_biSup hRrem_decomp
  rw [hGa_split] at hfinal
  have hcount : 18 * (U_a.card + W_a.card) + sparseDecompConst (1 / 25) 50 * (U_a.card + W_a.card) =
      (18 + sparseDecompConst (1 / 25) 50) * (U_a.card + W_a.card) := by ring
  rwa [hcount] at hfinal

end SixPhaseAbsorb

end Erdos184
