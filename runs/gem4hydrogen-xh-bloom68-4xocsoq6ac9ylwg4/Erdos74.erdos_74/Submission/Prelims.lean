import FormalConjecturesUtil

/-!
# Preliminaries for the Disproof of Erdős Problem 74

This file provides:
- The slowly growing threshold functions `L`, `L'`, and `f`, with `Tendsto f atTop atTop`.
- Extraction of an odd cycle from any odd closed walk in a `SimpleGraph`.
- Equivalence between bipartiteness and absence of odd cycles.
- Basic `bDist` and `NoShortOddCycles` utilities for finite simple graphs.
-/

open Filter SimpleGraph

namespace Erdos74Disproof

/- Slow-growing function `f` and odd-girth thresholds `L` -/

/-- Recursive odd-girth threshold sequence `L t`. -/
def L : ℕ → ℕ
  | 0 => 10
  | t + 1 => max (L t + 1) ((30 * (t + 2) + 3 * (L t + 1) + 25) * (2 * (t + 1)))

lemma ten_le_L (t : ℕ) : 10 ≤ L t := by
  induction t with
  | zero => simp [L]
  | succ t ih =>
    simp only [L]
    exact le_trans ih (le_trans (Nat.le_succ _) (le_max_left _ _))

lemma L_lt_succ (t : ℕ) : L t < L (t + 1) := by
  simp only [L]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

lemma L_strictMono : StrictMono L :=
  strictMono_nat_of_lt_succ L_lt_succ

lemma L_mono : Monotone L := L_strictMono.monotone

lemma two_mul_L_add_three_le_L_succ (t : ℕ) : 2 * L t + 3 ≤ L (t + 1) := by
  simp only [L]
  refine le_trans ?_ (le_max_right _ _)
  have h1 : 2 ≤ 2 * (t + 1) := by omega
  have h2 : 3 * (L t + 1) ≤ 30 * (t + 2) + 3 * (L t + 1) + 25 := by omega
  nlinarith

/-- Vertex upper bound sequence `L' t = 2 * (L t) ^ (t + 1)`. -/
def L' (t : ℕ) : ℕ := 2 * (L t) ^ (t + 1)

lemma L'_lt_succ (t : ℕ) : L' t < L' (t + 1) := by
  unfold L'
  have hL : L t < L (t + 1) := L_lt_succ t
  have hLpos : 1 ≤ L (t + 1) := by have := ten_le_L (t + 1); omega
  have h1 : (L t) ^ (t + 1) < (L (t + 1)) ^ (t + 1) :=
    Nat.pow_lt_pow_left hL (Nat.succ_ne_zero t)
  have h2 : (L (t + 1)) ^ (t + 1) ≤ (L (t + 1)) ^ (t + 1 + 1) :=
    Nat.pow_le_pow_right hLpos (Nat.le_succ _)
  omega

lemma L'_strictMono : StrictMono L' :=
  strictMono_nat_of_lt_succ L'_lt_succ

lemma L'_mono : Monotone L' := L'_strictMono.monotone

lemma self_le_L' (t : ℕ) : t ≤ L' t := by
  induction t with
  | zero => simp [L', L]
  | succ t ih =>
    have hlt := L'_lt_succ t
    omega

/-- The slow-growing function `f(n) = min {t | n ≤ L' t}`. -/
noncomputable def f (n : ℕ) : ℕ := by
  classical
  exact Nat.find (p := fun t => n ≤ L' t) ⟨n, self_le_L' n⟩

lemma le_L'_f (n : ℕ) : n ≤ L' (f n) := by
  classical
  exact Nat.find_spec (p := fun t => n ≤ L' t) ⟨n, self_le_L' n⟩

lemma f_le_of_le_L' {n t : ℕ} (h : n ≤ L' t) : f n ≤ t := by
  classical
  exact Nat.find_min' (p := fun t => n ≤ L' t) ⟨n, self_le_L' n⟩ h

lemma tendsto_f : Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  refine ⟨L' K + 1, fun n hn => ?_⟩
  by_contra hlt
  push Not at hlt
  have hle : L' (f n) ≤ L' K := L'_mono (Nat.le_of_lt hlt)
  have hfn := le_L'_f n
  omega

/- Odd walks and odd cycles -/

/-- Any closed walk of odd length contains an odd cycle whose length is at most the walk's length,
and whose edges and support vertices are subsets of the walk's edges and support. -/
theorem exists_isCycle_odd_of_walk_odd {V : Type*} {G : SimpleGraph V} :
    ∀ (m : ℕ) {u : V} (w : G.Walk u u), w.length = m → Odd w.length →
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length ∧ c.length ≤ w.length ∧
        (∀ e ∈ c.edges, e ∈ w.edges) ∧ (∀ x ∈ c.support, x ∈ w.support) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro u w hm hodd
    have h3 : 3 ≤ w.length := by
      cases w with
      | nil => simp at hodd
      | cons hadj q =>
        cases q with
        | nil => exact (hadj.ne rfl).elim
        | cons hadj' q' =>
          cases q' with
          | nil =>
            simp only [Walk.length_cons, Walk.length_nil] at hodd
            exact absurd hodd (by decide)
          | cons hadj'' q'' =>
            simp only [Walk.length_cons]
            omega
    by_cases hcyc : w.IsCycle
    · exact ⟨u, w, hcyc, hodd, le_rfl, fun _ h => h, fun _ h => h⟩
    · have hnotpath : ¬ w.tail.IsPath := by
        intro hp
        exact hcyc (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hp, h3⟩)
      cases w with
      | nil => simp at hodd
      | cons hadj q =>
        have hnotq : ¬ q.IsPath := fun hq => hnotpath (by simpa [Walk.tail_cons] using hq)
        rw [Walk.isPath_iff_isSubwalk_imp_nil] at hnotq
        push Not at hnotq
        obtain ⟨x, c₀, hc₀sub, hc₀nnil⟩ := hnotq
        obtain ⟨r₁, r₂, hq⟩ := hc₀sub
        have hc₀pos : 0 < c₀.length := Walk.not_nil_iff_lt_length.mp hc₀nnil
        let w' : G.Walk u u := (r₁.cons hadj).append r₂
        have hlen : (Walk.cons hadj q).length = w'.length + c₀.length := by
          simp only [w', Walk.length_cons, Walk.length_append, hq]
          omega
        have hw'lt : w'.length < m := by omega
        have hc₀lt : c₀.length < m := by
          rw [← hm]
          simp only [Walk.length_cons, Walk.length_append, hq]
          omega
        have hodd_cases : Odd w'.length ∨ Odd c₀.length := by
          simp only [← Nat.not_even_iff_odd] at hodd ⊢
          by_contra! h
          exact hodd (hlen ▸ h.1.add h.2)
        rcases hodd_cases with hw'odd | hc₀odd
        · obtain ⟨z, γ, hγcyc, hγodd, hγlen, hγedges, hγsupp⟩ :=
            ih w'.length hw'lt w' rfl hw'odd
          refine ⟨z, γ, hγcyc, hγodd, hγlen.trans (by omega), ?_, ?_⟩
          · intro e he
            have he' := hγedges e he
            simp only [w', Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons,
              hq] at he' ⊢
            rcases he' with (rfl | hr₁) | hr₂
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Or.inl hr₁))
            · exact Or.inr (Or.inr hr₂)
          · intro y hy
            have hy' := hγsupp y hy
            simp only [w', Walk.support_append, Walk.support_cons, List.mem_append,
              List.mem_cons] at hy'
            simp only [Walk.support_cons, List.mem_cons, hq]
            rcases hy' with (rfl | hr₁) | hr₂
            · exact Or.inl rfl
            · exact Or.inr (Walk.support_subset_support_append_left _ _
                (Walk.support_subset_support_append_left _ _ hr₁))
            · exact Or.inr (Walk.support_subset_support_append_right _ _ (List.mem_of_mem_tail hr₂))
        · obtain ⟨z, γ, hγcyc, hγodd, hγlen, hγedges, hγsupp⟩ :=
            ih c₀.length hc₀lt c₀ rfl hc₀odd
          refine ⟨z, γ, hγcyc, hγodd, hγlen.trans (by omega), ?_, ?_⟩
          · intro e he
            have he' := hγedges e he
            simp only [Walk.edges_cons, List.mem_cons, hq, Walk.edges_append, List.mem_append]
            exact Or.inr (Or.inl (Or.inr he'))
          · intro y hy
            have hy' := hγsupp y hy
            simp only [Walk.support_cons, List.mem_cons, hq]
            exact Or.inr (Walk.support_subset_support_append_left _ _
              (Walk.support_subset_support_append_right _ _ hy'))

/-- Any graph containing a closed walk of odd length is not bipartite. -/
lemma not_isBipartite_of_walk_odd {V : Type*} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) (hodd : Odd w.length) : ¬ G.IsBipartite := by
  intro hb
  have hle := hb.chromaticNumber_le
  have hge := Walk.three_le_chromaticNumber_of_odd_loop w hodd
  have : (3 : ℕ∞) ≤ 2 := hge.trans hle
  norm_num at this

/-- A graph is bipartite if and only if it has no odd cycle. -/
lemma isBipartite_of_forall_odd_cycle_false {V : Type*} {G : SimpleGraph V}
    (h : ∀ (a : V) (c : G.Walk a a), c.IsCycle → Odd c.length → False) : G.IsBipartite := by
  rw [IsBipartite, two_colorable_iff_forall_loop_even]
  intro u w
  by_contra hne
  rw [Nat.not_even_iff_odd] at hne
  obtain ⟨v, c, hc, hodd, _⟩ := exists_isCycle_odd_of_walk_odd w.length w rfl hne
  exact h v c hc hodd

/-- `NoShortOddCycles G m` means every odd cycle in `G` has length strictly greater than `m`. -/
def NoShortOddCycles {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ (a : V) (c : G.Walk a a), c.IsCycle → Odd c.length → m < c.length

lemma NoShortOddCycles.mono {V : Type*} {G : SimpleGraph V} {m₁ m₂ : ℕ}
    (h : NoShortOddCycles G m₂) (hle : m₁ ≤ m₂) : NoShortOddCycles G m₁ :=
  fun a c hc hodd => lt_of_le_of_lt hle (h a c hc hodd)

lemma IsBipartite.noShortOddCycles {V : Type*} {G : SimpleGraph V} (hb : G.IsBipartite) (m : ℕ) :
    NoShortOddCycles G m := by
  intro a c _ hodd
  exact (not_isBipartite_of_walk_odd c hodd hb).elim

lemma noShortOddCycles_of_hom {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hinj : Function.Injective f) {m : ℕ} (h : NoShortOddCycles G' m) :
    NoShortOddCycles G m := by
  intro a c hc hodd
  have hc' : (c.map f).IsCycle := hc.map hinj
  have hodd' : Odd (c.map f).length := by simpa using hodd
  have hlt := h (f a) (c.map f) hc' hodd'
  simpa using hlt

/- Bipartite edge deletion distance on finite graphs -/

/-- Minimum number of edges to delete from a finite graph `H` on `Fin N` to make it bipartite. -/
noncomputable def bDist {N : ℕ} (H : SimpleGraph (Fin N)) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ E : Finset (Sym2 (Fin N)),
    E ⊆ H.edgeFinset ∧ (H.deleteEdges (E : Set (Sym2 (Fin N)))).IsBipartite ∧ E.card = k}

lemma bDist_set_nonempty {N : ℕ} (H : SimpleGraph (Fin N)) :
    letI := Classical.decEq (Fin N)
    letI := Classical.decRel H.Adj
    {k : ℕ | ∃ E : Finset (Sym2 (Fin N)),
      E ⊆ H.edgeFinset ∧ (H.deleteEdges (E : Set (Sym2 (Fin N)))).IsBipartite ∧ E.card = k}.Nonempty := by
  classical
  refine ⟨H.edgeFinset.card, H.edgeFinset, Finset.Subset.rfl, ?_, rfl⟩
  have hbot : H.deleteEdges (H.edgeFinset : Set (Sym2 (Fin N))) = ⊥ := by
    rw [deleteEdges_eq_bot]
    intro e he
    simpa [mem_edgeFinset] using he
  rw [hbot]
  exact (colorable_one_iff.mpr rfl).mono (by decide)

lemma exists_bDist_witness {N : ℕ} (H : SimpleGraph (Fin N)) :
    letI := Classical.decEq (Fin N)
    letI := Classical.decRel H.Adj
    ∃ E : Finset (Sym2 (Fin N)),
      E ⊆ H.edgeFinset ∧ (H.deleteEdges (E : Set (Sym2 (Fin N)))).IsBipartite ∧ E.card = bDist H := by
  classical
  exact Nat.sInf_mem (bDist_set_nonempty H)

lemma bDist_le_of_isBipartite {N : ℕ} {H : SimpleGraph (Fin N)}
    (E : Finset (Sym2 (Fin N)))
    (hb : (H.deleteEdges (E : Set (Sym2 (Fin N)))).IsBipartite) :
    bDist H ≤ E.card := by
  classical
  let E' := E ∩ H.edgeFinset
  have hsub : E' ⊆ H.edgeFinset := Finset.inter_subset_right
  have hdel : H.deleteEdges (E' : Set (Sym2 (Fin N))) = H.deleteEdges (E : Set (Sym2 (Fin N))) := by
    ext u v
    simp only [deleteEdges_adj, Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe,
      mem_edgeFinset, mem_edgeSet, E']
    tauto
  have hb' : (H.deleteEdges (E' : Set (Sym2 (Fin N)))).IsBipartite := hdel ▸ hb
  have hle : bDist H ≤ E'.card := Nat.sInf_le ⟨E', hsub, hb', rfl⟩
  exact hle.trans (Finset.card_le_card Finset.inter_subset_left)

lemma two_le_bDist_of_not_colorable_three {N : ℕ} {H : SimpleGraph (Fin N)}
    (hnc : ¬ H.Colorable 3) : 2 ≤ bDist H := by
  classical
  obtain ⟨E, _, hb, hcard⟩ := exists_bDist_witness H
  by_contra! hlt
  have hle1 : E.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hE : (E : Set (Sym2 (Fin N))) = ∅ := by
      rw [Finset.card_eq_zero] at h0
      simp [h0]
    rw [hE, deleteEdges_empty] at hb
    exact hnc (hb.mono (by decide))
  · rw [Finset.card_eq_one] at h1
    obtain ⟨e, he_eq⟩ := h1
    induction e using Sym2.ind with | _ u v =>
    rw [he_eq] at hb
    obtain ⟨c⟩ := hb
    let c3 : Fin N → Fin 3 := fun x =>
      if x = u then 2 else ⟨(c x).val, lt_trans (c x).isLt (by decide)⟩
    apply hnc
    refine ⟨Coloring.mk c3 ?_⟩
    intro x y hxy hEq
    by_cases hx : x = u <;> by_cases hy : y = u
    · subst hx; subst hy; exact hxy.ne rfl
    · subst hx
      have hval := congrArg Fin.val hEq
      simp only [c3, ↓reduceIte, hy] at hval
      change (2 : Fin 3).val = (c y).val at hval
      have : (2 : Fin 3).val = 2 := rfl
      have := (c y).isLt
      omega
    · subst hy
      have hval := congrArg Fin.val hEq
      simp only [c3, ↓reduceIte, hx] at hval
      change (c x).val = (2 : Fin 3).val at hval
      have : (2 : Fin 3).val = 2 := rfl
      have := (c x).isLt
      omega
    · simp only [c3, hx, ↓reduceIte, hy] at hEq
      have hce : c x = c y := Fin.ext (by simpa [Fin.ext_iff] using hEq)
      have hadj : (H.deleteEdges (({s(u, v)} : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))).Adj x y := by
        rw [deleteEdges_adj]
        refine ⟨hxy, ?_⟩
        intro he
        rw [Finset.coe_singleton, Set.mem_singleton_iff, Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx rfl
        · exact hy rfl
      exact c.valid hadj hce

end Erdos74Disproof
