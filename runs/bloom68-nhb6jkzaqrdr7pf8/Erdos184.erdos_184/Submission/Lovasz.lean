import Submission.Posa

/-!
# Path Decomposition and Fan's Rotation Lemma

This file formalizes Fan's path rotation lemma (`lemma:fan2`) on top of `posaRotate` from
`Submission.Posa`, and uses it to prove path decomposition bounds for graphs.
-/

open SimpleGraph

namespace Erdos184

variable {V : Type*}

lemma isConsecPair_symm {l : List V} {u v : V} (h : IsConsecPair l s(u, v)) :
    IsConsecPair l s(v, u) := by
  rwa [Sym2.eq_swap]

lemma adj_of_isChain_of_isConsecPair {G : SimpleGraph V} {l : List V}
    (hchain : l.IsChain (fun a b ↦ G.Adj a b)) {u v : V} (h : IsConsecPair l s(u, v)) :
    G.Adj u v := by
  rcases h with ⟨j, hj, heq⟩
  rw [List.isChain_iff_getElem] at hchain
  have hadj := hchain j hj
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · exact hadj.symm

lemma isConsecPair_inj_of_nodup {l : List V} (hnodup : l.Nodup)
    {j₁ j₂ : ℕ} (hj₁ : j₁ + 1 < l.length) (hj₂ : j₂ + 1 < l.length)
    (heq : (s(l[j₁], l[j₁ + 1]) : Sym2 V) = s(l[j₂], l[j₂ + 1])) :
    j₁ = j₂ := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (List.Nodup.getElem_inj_iff hnodup).mp h1
  · have e1 : j₁ = j₂ + 1 := (List.Nodup.getElem_inj_iff hnodup).mp h1
    have e2 : j₁ + 1 = j₂ := (List.Nodup.getElem_inj_iff hnodup).mp h2
    omega

lemma isConsecPair_reverse_iff (l : List V) (e : Sym2 V) :
    IsConsecPair l.reverse e ↔ IsConsecPair l e := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.length_reverse] at hj
    let m := l.length - 1 - (j + 1)
    refine ⟨m, by omega, ?_⟩
    simp only [List.getElem_reverse]
    have h1 : l.length - 1 - j = m + 1 := by omega
    have h2 : l.length - 1 - (j + 1) = m := rfl
    simp only [h1, h2]
    exact Sym2.eq_swap
  · rintro ⟨j, hj, rfl⟩
    let m := l.length - 1 - (j + 1)
    refine ⟨m, by rw [List.length_reverse]; omega, ?_⟩
    simp only [List.getElem_reverse]
    have h1 : l.length - 1 - m = j + 1 := by omega
    have h2 : l.length - 1 - (m + 1) = j := by omega
    simp only [h1, h2]
    exact Sym2.eq_swap

lemma isConsecPair_append_singleton_iff {l : List V} (hl : l ≠ []) (u : V) (e : Sym2 V) :
    IsConsecPair (l ++ [u]) e ↔ IsConsecPair l e ∨ e = s(l.getLast hl, u) := by
  have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hl
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.length_append, List.length_singleton] at hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · left
      refine ⟨j, hlt, ?_⟩
      rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    · right
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hsub : j + 1 - l.length = 0 := by omega
      simp only [hsub, List.getElem_singleton]
      rw [List.getLast_eq_getElem]
      have hj_eq : j = l.length - 1 := by omega
      simp only [hj_eq]
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · refine ⟨j, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
      rw [List.getElem_append_left (by omega), List.getElem_append_left hj]
    · refine ⟨l.length - 1, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hsub : l.length - 1 + 1 - l.length = 0 := by omega
      simp only [hsub, List.getElem_singleton]
      rw [List.getLast_eq_getElem]

lemma isConsecPair_posaRotate_iff {l : List V} (hl : l ≠ []) (hnodup : l.Nodup)
    (i : ℕ) (hi : i + 1 < l.length) (e : Sym2 V) :
    IsConsecPair (posaRotate l i) e ↔
      (IsConsecPair l e ∧ e ≠ s(l[i], l[i + 1])) ∨ e = s(l[i], l.getLast hl) := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [length_posaRotate] at hk
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · left
      rw [getElem_posaRotate_lt l i k (by omega) (by omega),
        getElem_posaRotate_lt l i (k + 1) (by omega) (by omega)]
      refine ⟨⟨k, hk, rfl⟩, ?_⟩
      intro heq
      have := isConsecPair_inj_of_nodup hnodup hk hi heq
      omega
    · right
      rw [getElem_posaRotate_lt l k k (by omega) (by omega),
        getElem_posaRotate_gt l k (k + 1) (by omega) (by omega)]
      have hlast : l[l.length - 1 - (k + 1 - (k + 1))] = l.getLast hl := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      rw [hlast]
    · left
      rw [getElem_posaRotate_gt l i k (by omega) (by omega),
        getElem_posaRotate_gt l i (k + 1) (by omega) (by omega)]
      let m := l.length - 1 - (k + 1 - (i + 1))
      have hm : m + 1 < l.length := by omega
      have h1 : l.length - 1 - (k - (i + 1)) = m + 1 := by omega
      have h2 : l.length - 1 - (k + 1 - (i + 1)) = m := rfl
      simp only [h1, h2]
      rw [Sym2.eq_swap]
      refine ⟨⟨m, hm, rfl⟩, ?_⟩
      intro heq
      have := isConsecPair_inj_of_nodup hnodup hm hi heq
      omega
  · rintro (⟨⟨j, hj, rfl⟩, hne⟩ | rfl)
    · rcases lt_trichotomy j i with hlt | rfl | hgt
      · refine ⟨j, by rw [length_posaRotate]; exact hj, ?_⟩
        rw [getElem_posaRotate_lt l i j (by omega) (by omega),
          getElem_posaRotate_lt l i (j + 1) (by omega) (by omega)]
      · exact absurd rfl hne
      · let k := i + (l.length - 1 - j)
        have hk : k + 1 < (posaRotate l i).length := by rw [length_posaRotate]; omega
        refine ⟨k, hk, ?_⟩
        rw [getElem_posaRotate_gt l i k (by omega) (by omega),
          getElem_posaRotate_gt l i (k + 1) (by omega) (by omega)]
        have h1 : l.length - 1 - (k - (i + 1)) = j + 1 := by omega
        have h2 : l.length - 1 - (k + 1 - (i + 1)) = j := by omega
        simp only [h1, h2]
        exact Sym2.eq_swap
    · refine ⟨i, by rw [length_posaRotate]; exact hi, ?_⟩
      rw [getElem_posaRotate_lt l i i (by omega) (by omega),
        getElem_posaRotate_gt l i (i + 1) (by omega) (by omega)]
      have hlast : l[l.length - 1 - (i + 1 - (i + 1))] = l.getLast hl := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      rw [hlast]

/-- An indexed edge-disjoint decomposition of `G` into simple paths of length at least 1
(represented as `Nodup` vertex lists of length at least 2). -/
structure IsPathDecomp (G : SimpleGraph V) {t : ℕ} (L : Fin t → List V) : Prop where
  hlen : ∀ k, 2 ≤ (L k).length
  hnodup : ∀ k, (L k).Nodup
  hadj : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ ∃ k, IsConsecPair (L k) e
  hdisj : ∀ k₁ k₂ e, IsConsecPair (L k₁) e → IsConsecPair (L k₂) e → k₁ = k₂

lemma IsPathDecomp.ne_nil {G : SimpleGraph V} {t : ℕ} {L : Fin t → List V}
    (h : IsPathDecomp G L) (k : Fin t) : L k ≠ [] :=
  List.ne_nil_of_length_pos (by have := h.hlen k; omega)

lemma IsPathDecomp.isChain {G : SimpleGraph V} {t : ℕ} {L : Fin t → List V}
    (h : IsPathDecomp G L) (k : Fin t) : (L k).IsChain (fun a b ↦ G.Adj a b) := by
  rw [List.isChain_iff_getElem]
  intro j hj
  rw [← mem_edgeSet, h.hadj]
  exact ⟨k, j, hj, rfl⟩

/-- The endpoint vertex at path-end `p = (k, b)`, where `b = true` is `getLast?` and
`b = false` is `head?`. -/
def endVert {t : ℕ} (L : Fin t → List V) (p : Fin t × Bool) : Option V :=
  if p.2 then (L p.1).getLast? else (L p.1).head?

/-- Directional neighbor condition: if `u` appears on `l`, the neighbor of `u` along `l`
toward the `b`-endpoint (`getLast` when `b = true`, `head` when `b = false`) belongs to `A`. -/
def DirNeighbor (l : List V) (b : Bool) (u : V) (A : Finset V) : Prop :=
  if b then
    ∀ i (hi : i + 1 < l.length), l[i] = u → l[i + 1] ∈ A
  else
    ∀ i (hi : i < l.length) (_ : 0 < i), l[i] = u → l[i - 1] ∈ A

lemma dirNeighbor_of_isChain [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {l : List V}
    (hchain : l.IsChain (fun a b ↦ G.Adj a b)) (b : Bool) (u : V) :
    DirNeighbor l b u (G.neighborFinset u) := by
  rw [List.isChain_iff_getElem] at hchain
  unfold DirNeighbor
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    intro i hi h0 hu
    rw [mem_neighborFinset, ← hu]
    have h1 : i - 1 + 1 = i := by omega
    have hadj := (hchain (i - 1) (by omega)).symm
    simp only [h1] at hadj
    exact hadj
  · simp only [↓reduceIte]
    intro i hi hu
    rw [mem_neighborFinset, ← hu]
    exact hchain i hi

lemma dirNeighbor_reverse {l : List V} {b : Bool} {u : V} {A : Finset V}
    (h : DirNeighbor l b u A) :
    DirNeighbor l.reverse (!b) u A := by
  unfold DirNeighbor at h ⊢
  cases b
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true] at h ⊢
    intro i hi hu
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse] at hu ⊢
    have h1 : l.length - 1 - (i + 1) = l.length - 1 - i - 1 := by omega
    simp only [h1]
    exact h (l.length - 1 - i) (by omega) (by omega) hu
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    intro i hi h0 hu
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse] at hu ⊢
    have h1 : l.length - 1 - (i - 1) = l.length - 1 - i + 1 := by omega
    simp only [h1]
    exact h (l.length - 1 - i) (by omega) hu

lemma isPathDecomp_reverse [DecidableEq V] {G : SimpleGraph V} {t : ℕ} {L : Fin t → List V}
    (hL : IsPathDecomp G L) (k₀ : Fin t) :
    let L' := Function.update L k₀ (L k₀).reverse
    let σ₀ : Equiv.Perm (Fin t × Bool) := Equiv.swap (k₀, false) (k₀, true)
    IsPathDecomp G L' ∧
      (∀ p, endVert L' (σ₀ p) = endVert L p) ∧
      (∀ p u A, DirNeighbor (L p.1) p.2 u A → DirNeighbor (L' (σ₀ p).1) (σ₀ p).2 u A) := by
  intro L' σ₀
  have hconsec : ∀ k e, IsConsecPair (L' k) e ↔ IsConsecPair (L k) e := by
    intro k e
    by_cases hk : k = k₀
    · subst hk
      simp only [L', Function.update_self, isConsecPair_reverse_iff]
    · simp only [L', Function.update_of_ne hk]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k
    by_cases hk : k = k₀
    · subst hk
      simp only [L', Function.update_self, List.length_reverse]
      exact hL.hlen k
    · simp only [L', Function.update_of_ne hk]
      exact hL.hlen k
  · intro k
    by_cases hk : k = k₀
    · subst hk
      simp only [L', Function.update_self, List.nodup_reverse]
      exact hL.hnodup k
    · simp only [L', Function.update_of_ne hk]
      exact hL.hnodup k
  · intro e
    rw [hL.hadj]
    exact exists_congr (fun k ↦ (hconsec k e).symm)
  · intro k₁ k₂ e h₁ h₂
    exact hL.hdisj k₁ k₂ e ((hconsec k₁ e).mp h₁) ((hconsec k₂ e).mp h₂)
  · rintro ⟨k, b⟩
    by_cases hk : k = k₀
    · subst hk
      cases b <;> simp [σ₀, L', endVert]
    · have h1 : (k, b) ≠ (k₀, false) := fun h ↦ hk (Prod.ext_iff.mp h).1
      have h2 : (k, b) ≠ (k₀, true) := fun h ↦ hk (Prod.ext_iff.mp h).1
      simp [σ₀, Equiv.swap_apply_of_ne_of_ne h1 h2, L', Function.update_of_ne hk, endVert]
  · rintro ⟨k, b⟩ u A hdir
    by_cases hk : k = k₀
    · subst hk
      cases b
      · have hsw : σ₀ (k, false) = (k, true) := Equiv.swap_apply_left (k, false) (k, true)
        rw [hsw]
        simp only [L', Function.update_self]
        exact dirNeighbor_reverse hdir
      · have hsw : σ₀ (k, true) = (k, false) := Equiv.swap_apply_right (k, false) (k, true)
        rw [hsw]
        simp only [L', Function.update_self]
        exact dirNeighbor_reverse hdir
    · have h1 : (k, b) ≠ (k₀, false) := fun h ↦ hk (Prod.ext_iff.mp h).1
      have h2 : (k, b) ≠ (k₀, true) := fun h ↦ hk (Prod.ext_iff.mp h).1
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp only [L', Function.update_of_ne hk]
      exact hdir

lemma mem_edgeSet_sdiff_singleton {G : SimpleGraph V} (e₀ e : Sym2 V) :
    e ∈ (G \ SimpleGraph.fromEdgeSet {e₀}).edgeSet ↔ e ∈ G.edgeSet ∧ e ≠ e₀ := by
  rw [SimpleGraph.edgeSet_sdiff, Set.mem_sdiff, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨he, hnot⟩
    exact ⟨he, fun rfl ↦ hnot ⟨rfl, SimpleGraph.not_isDiag_of_mem_edgeSet G he⟩⟩
  · rintro ⟨he, hne⟩
    exact ⟨he, fun ⟨heq, _⟩ ↦ hne heq⟩

lemma isPathDecomp_append_singleton [DecidableEq V] {G : SimpleGraph V} {u v₀ : V}
    (hadj_uv₀ : G.Adj u v₀) {t : ℕ} {L' : Fin t → List V}
    (hL' : IsPathDecomp (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}) L')
    (k₀ : Fin t) (hp₀ : endVert L' (k₀, true) = some v₀) (hu_not_mem : u ∉ L' k₀) :
    let L := Function.update L' k₀ (L' k₀ ++ [u])
    IsPathDecomp G L ∧
      endVert L (k₀, true) = some u ∧
      (∀ p ≠ (k₀, true), endVert L p = endVert L' p) := by
  intro L
  have hl₀ : L' k₀ ≠ [] := hL'.ne_nil k₀
  have hlast₀ : (L' k₀).getLast hl₀ = v₀ := by
    simp only [endVert, ↓reduceIte, List.getLast?_eq_some_getLast hl₀, Option.some.injEq] at hp₀
    exact hp₀
  have hnot_consec : ∀ k, ¬ IsConsecPair (L' k) s(u, v₀) := by
    intro k hc
    have hmem : s(u, v₀) ∈ (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).edgeSet :=
      (hL'.hadj s(u, v₀)).mpr ⟨k, hc⟩
    rw [mem_edgeSet_sdiff_singleton] at hmem
    exact hmem.2 rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k
    by_cases hk : k = k₀
    · subst hk
      simp only [L, Function.update_self, List.length_append, List.length_singleton]
      have := hL'.hlen k
      omega
    · simp only [L, Function.update_of_ne hk]
      exact hL'.hlen k
  · intro k
    by_cases hk : k = k₀
    · subst hk
      simp only [L, Function.update_self, List.nodup_append, List.nodup_singleton]
      refine ⟨hL'.hnodup k, trivial, ?_⟩
      intro x hx y hy rfl
      rw [List.mem_singleton] at hy
      subst hy
      exact hu_not_mem hx
    · simp only [L, Function.update_of_ne hk]
      exact hL'.hnodup k
  · intro e
    constructor
    · intro he
      by_cases heq : e = s(u, v₀)
      · subst heq
        refine ⟨k₀, ?_⟩
        simp only [L, Function.update_self, isConsecPair_append_singleton_iff hl₀, hlast₀,
          Sym2.eq_swap, or_true]
      · have he' : e ∈ (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).edgeSet :=
          (mem_edgeSet_sdiff_singleton _ _).mpr ⟨he, heq⟩
        obtain ⟨k, hk⟩ := (hL'.hadj e).mp he'
        refine ⟨k, ?_⟩
        by_cases hk₀ : k = k₀
        · subst hk₀
          simp only [L, Function.update_self, isConsecPair_append_singleton_iff hl₀]
          exact Or.inl hk
        · simp only [L, Function.update_of_ne hk₀]
          exact hk
    · rintro ⟨k, hk⟩
      by_cases hk₀ : k = k₀
      · subst hk₀
        simp only [L, Function.update_self, isConsecPair_append_singleton_iff hl₀, hlast₀] at hk
        rcases hk with hk | rfl
        · exact ((mem_edgeSet_sdiff_singleton _ _).mp ((hL'.hadj e).mpr ⟨k, hk⟩)).1
        · rw [Sym2.eq_swap, mem_edgeSet]
          exact hadj_uv₀
      · simp only [L, Function.update_of_ne hk₀] at hk
        exact ((mem_edgeSet_sdiff_singleton _ _).mp ((hL'.hadj e).mpr ⟨k, hk⟩)).1
  · intro k₁ k₂ e h₁ h₂
    have h₁' : IsConsecPair (L' k₁) e ∨ (k₁ = k₀ ∧ e = s(u, v₀)) := by
      by_cases hk₁ : k₁ = k₀
      · subst hk₁
        simp only [L, Function.update_self, isConsecPair_append_singleton_iff hl₀, hlast₀] at h₁
        rcases h₁ with h₁ | rfl
        · exact Or.inl h₁
        · exact Or.inr ⟨rfl, Sym2.eq_swap⟩
      · simp only [L, Function.update_of_ne hk₁] at h₁
        exact Or.inl h₁
    have h₂' : IsConsecPair (L' k₂) e ∨ (k₂ = k₀ ∧ e = s(u, v₀)) := by
      by_cases hk₂ : k₂ = k₀
      · subst hk₂
        simp only [L, Function.update_self, isConsecPair_append_singleton_iff hl₀, hlast₀] at h₂
        rcases h₂ with h₂ | rfl
        · exact Or.inl h₂
        · exact Or.inr ⟨rfl, Sym2.eq_swap⟩
      · simp only [L, Function.update_of_ne hk₂] at h₂
        exact Or.inl h₂
    rcases h₁' with h₁' | ⟨rfl, rfl⟩
    · rcases h₂' with h₂' | ⟨rfl, rfl⟩
      · exact hL'.hdisj k₁ k₂ e h₁' h₂'
      · exact absurd h₁' (hnot_consec k₁)
    · rcases h₂' with h₂' | ⟨rfl, _⟩
      · exact absurd h₂' (hnot_consec k₂)
      · rfl
  · simp [L, endVert]
  · rintro ⟨k, b⟩ hne
    by_cases hk : k = k₀
    · subst hk
      cases b
      · simp [L, endVert, List.head?_append_of_ne_nil _ hl₀]
      · exact absurd rfl hne
    · simp [L, Function.update_of_ne hk, endVert]

lemma isPathDecomp_posaRotate [DecidableEq V] {G : SimpleGraph V} {u v₀ : V}
    (hadj_uv₀ : G.Adj u v₀) {t : ℕ} {L' : Fin t → List V}
    (hL' : IsPathDecomp (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}) L')
    (k₀ : Fin t) (hp₀ : endVert L' (k₀, true) = some v₀)
    {i : ℕ} (hi : i + 1 < (L' k₀).length) (hu : (L' k₀)[i] = u) :
    let v₁ := (L' k₀)[i + 1]
    let G'' := G \ SimpleGraph.fromEdgeSet {s(u, v₁)}
    let L'' := Function.update L' k₀ (posaRotate (L' k₀) i)
    G.Adj u v₁ ∧
      IsPathDecomp G'' L'' ∧
      endVert L'' (k₀, true) = some v₁ ∧
      (∀ p ≠ (k₀, true), endVert L'' p = endVert L' p) ∧
      (∀ p ≠ (k₀, true), ∀ A : Finset V,
        DirNeighbor (L' p.1) p.2 u A → DirNeighbor (L'' p.1) p.2 u (A.erase v₁)) := by
  intro v₁ G'' L''
  have hl₀ : L' k₀ ≠ [] := hL'.ne_nil k₀
  have hnodup₀ : (L' k₀).Nodup := hL'.hnodup k₀
  have hlast₀ : (L' k₀).getLast hl₀ = v₀ := by
    simp only [endVert, ↓reduceIte, List.getLast?_eq_some_getLast hl₀, Option.some.injEq] at hp₀
    exact hp₀
  have hconsec_uv₁ : IsConsecPair (L' k₀) s(u, v₁) := ⟨i, hi, by rw [hu]⟩
  have hmem'_uv₁ : s(u, v₁) ∈ (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).edgeSet :=
    (hL'.hadj s(u, v₁)).mpr ⟨k₀, hconsec_uv₁⟩
  rw [mem_edgeSet_sdiff_singleton, mem_edgeSet] at hmem'_uv₁
  have hadj_uv₁ : G.Adj u v₁ := hmem'_uv₁.1
  have hne_edges : (s(u, v₁) : Sym2 V) ≠ s(u, v₀) := hmem'_uv₁.2
  have hnot_consec_uv₀ : ∀ k, ¬ IsConsecPair (L' k) s(u, v₀) := by
    intro k hc
    have hmem : s(u, v₀) ∈ (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).edgeSet :=
      (hL'.hadj s(u, v₀)).mpr ⟨k, hc⟩
    rw [mem_edgeSet_sdiff_singleton] at hmem
    exact hmem.2 rfl
  have hconsec_L'' : ∀ k e, IsConsecPair (L'' k) e ↔
      (k = k₀ ∧ ((IsConsecPair (L' k₀) e ∧ e ≠ s(u, v₁)) ∨ e = s(u, v₀))) ∨
      (k ≠ k₀ ∧ IsConsecPair (L' k) e) := by
    intro k e
    by_cases hk : k = k₀
    · subst hk
      simp only [L'', Function.update_self, isConsecPair_posaRotate_iff hl₀ hnodup₀ i hi,
        hu, hlast₀, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      rfl
    · simp only [L'', Function.update_of_ne hk, hk, false_and, ne_eq, not_false_eq_true,
        true_and, false_or]
  refine ⟨hadj_uv₁, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = k₀
    · subst hk
      simp only [L'', Function.update_self, length_posaRotate]
      exact hL'.hlen k
    · simp only [L'', Function.update_of_ne hk]
      exact hL'.hlen k
  · intro k
    by_cases hk : k = k₀
    · subst hk
      simp only [L'', Function.update_self]
      exact nodup_posaRotate hnodup₀ i
    · simp only [L'', Function.update_of_ne hk]
      exact hL'.hnodup k
  · intro e
    rw [mem_edgeSet_sdiff_singleton]
    constructor
    · rintro ⟨he, he_ne_uv₁⟩
      by_cases he_uv₀ : e = s(u, v₀)
      · subst he_uv₀
        refine ⟨k₀, ?_⟩
        rw [hconsec_L'']
        exact Or.inl ⟨rfl, Or.inr rfl⟩
      · have he' : e ∈ (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).edgeSet :=
          (mem_edgeSet_sdiff_singleton _ _).mpr ⟨he, he_uv₀⟩
        obtain ⟨k, hk⟩ := (hL'.hadj e).mp he'
        refine ⟨k, ?_⟩
        rw [hconsec_L'']
        by_cases hk₀ : k = k₀
        · subst hk₀
          exact Or.inl ⟨rfl, Or.inl ⟨hk, he_ne_uv₁⟩⟩
        · exact Or.inr ⟨hk₀, hk⟩
    · rintro ⟨k, hk⟩
      rw [hconsec_L''] at hk
      rcases hk with ⟨rfl, ⟨hk, hne⟩ | rfl⟩ | ⟨hk_ne, hk⟩
      · have he' := (mem_edgeSet_sdiff_singleton _ _).mp ((hL'.hadj e).mpr ⟨k, hk⟩)
        exact ⟨he'.1, hne⟩
      · refine ⟨?_, hne_edges.symm⟩
        rw [mem_edgeSet]
        exact hadj_uv₀
      · have he' := (mem_edgeSet_sdiff_singleton _ _).mp ((hL'.hadj e).mpr ⟨k, hk⟩)
        refine ⟨he'.1, fun heq ↦ ?_⟩
        rw [heq] at hk
        exact hk_ne (hL'.hdisj k k₀ s(u, v₁) hk hconsec_uv₁)
  · intro k₁ k₂ e h₁ h₂
    rw [hconsec_L''] at h₁ h₂
    rcases h₁ with ⟨rfl, ⟨h₁, _⟩ | rfl⟩ | ⟨hk₁, h₁⟩
    · rcases h₂ with ⟨rfl, _⟩ | ⟨_, h₂⟩
      · rfl
      · exact hL'.hdisj k₁ k₂ e h₁ h₂
    · rcases h₂ with ⟨rfl, _⟩ | ⟨_, h₂⟩
      · rfl
      · exact absurd h₂ (hnot_consec_uv₀ k₂)
    · rcases h₂ with ⟨rfl, ⟨h₂, _⟩ | rfl⟩ | ⟨_, h₂⟩
      · exact hL'.hdisj k₁ k₂ e h₁ h₂
      · exact absurd h₁ (hnot_consec_uv₀ k₁)
      · exact hL'.hdisj k₁ k₂ e h₁ h₂
  · simp only [endVert, ↓reduceIte, L'', Function.update_self,
      List.getLast?_eq_some_getLast (posaRotate_ne_nil hl₀ i), Option.some.injEq]
    exact getLast_posaRotate (L' k₀) hl₀ i hi
  · rintro ⟨k, b⟩ hne
    by_cases hk : k = k₀
    · subst hk
      cases b
      · simp only [endVert, Bool.false_eq_true, ↓reduceIte, L'', Function.update_self,
          List.head?_eq_some_head (posaRotate_ne_nil hl₀ i), List.head?_eq_some_head hl₀,
          Option.some.injEq]
        exact head_posaRotate (L' k) hl₀ i
      · exact absurd rfl hne
    · simp [L'', Function.update_of_ne hk, endVert]
  · rintro ⟨k, b⟩ hne A hdir
    by_cases hk : k = k₀
    · subst hk
      cases b
      · simp only [DirNeighbor, Bool.false_eq_true, ↓reduceIte, L'', Function.update_self] at hdir ⊢
        intro j hj h0 hj_u
        rw [length_posaRotate] at hj
        have hi_u : (posaRotate (L' k) i)[i]'(by rw [length_posaRotate]; omega) = u := by
          rw [getElem_posaRotate_lt (L' k) i i (le_refl i) (by omega)]
          exact hu
        have hnodup_rot : (posaRotate (L' k) i).Nodup := nodup_posaRotate hnodup₀ i
        have hj_eq_i : j = i := (List.Nodup.getElem_inj_iff hnodup_rot).mp (hj_u.trans hi_u.symm)
        subst hj_eq_i
        rw [getElem_posaRotate_lt (L' k) j (j - 1) (by omega) (by omega)]
        rw [Finset.mem_erase]
        refine ⟨?_, hdir j (by omega) h0 hu⟩
        intro heq
        have hidx : j - 1 = j + 1 := (List.Nodup.getElem_inj_iff hnodup₀).mp heq
        omega
      · exact absurd rfl hne
    · simp only [L'', Function.update_of_ne hk]
      unfold DirNeighbor at hdir ⊢
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hdir ⊢
        intro j hj h0 hj_u
        rw [Finset.mem_erase]
        refine ⟨?_, hdir j hj h0 hj_u⟩
        intro heq
        have hc : IsConsecPair (L' k) s(u, v₁) := by
          refine ⟨j - 1, by omega, ?_⟩
          have h1 : j - 1 + 1 = j := by omega
          simp only [h1, hj_u, heq]
          exact Sym2.eq_swap
        exact hk (hL'.hdisj k k₀ s(u, v₁) hc hconsec_uv₁)
      · simp only [↓reduceIte] at hdir ⊢
        intro j hj hj_u
        rw [Finset.mem_erase]
        refine ⟨?_, hdir j hj hj_u⟩
        intro heq
        have hc : IsConsecPair (L' k) s(u, v₁) := ⟨j, hj, by rw [hj_u, heq]⟩
        exact hk (hL'.hdisj k k₀ s(u, v₁) hc hconsec_uv₁)

lemma lemma_fan2_step [DecidableEq V] {t : ℕ} {A : Finset V} {u : V}
    {G : SimpleGraph V} {v₀ : V} (hadj_uv₀ : G.Adj u v₀) (hv₀_not_mem : v₀ ∉ A)
    {L' : Fin t → List V} (hL' : IsPathDecomp (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}) L')
    (k₀ : Fin t) (hp₀ : endVert L' (k₀, true) = some v₀)
    (hp₀_dir : DirNeighbor (L' k₀) true u A)
    (hq : ∀ w ∈ A, ∃ q : Fin t × Bool, endVert L' q = some w ∧ DirNeighbor (L' q.1) q.2 u A)
    (ih : ∀ v₁ ∈ A, ∀ {L'' : Fin t → List V},
      G.Adj u v₁ → IsPathDecomp (G \ SimpleGraph.fromEdgeSet {s(u, v₁)}) L'' →
      ∀ q₁ : Fin t × Bool, endVert L'' q₁ = some v₁ →
      DirNeighbor (L'' q₁.1) q₁.2 u (A.erase v₁) →
      (∀ w ∈ A.erase v₁, ∃ q : Fin t × Bool,
        endVert L'' q = some w ∧ DirNeighbor (L'' q.1) q.2 u (A.erase v₁)) →
      ∃ (L : Fin t → List V) (σ' : Equiv.Perm (Fin t × Bool)),
        IsPathDecomp G L ∧
        endVert L (σ' q₁) = some u ∧
        ∀ p ≠ q₁, endVert L (σ' p) = endVert L'' p) :
    ∃ (L : Fin t → List V) (σ : Equiv.Perm (Fin t × Bool)),
      IsPathDecomp G L ∧
      endVert L (σ (k₀, true)) = some u ∧
      ∀ p ≠ (k₀, true), endVert L (σ p) = endVert L' p := by
  by_cases hu_mem : u ∈ L' k₀
  · obtain ⟨i, hi_len, hu_eq⟩ := List.mem_iff_getElem.mp hu_mem
    have hl₀ : L' k₀ ≠ [] := hL'.ne_nil k₀
    have hlast₀ : (L' k₀).getLast hl₀ = v₀ := by
      simp only [endVert, ↓reduceIte, List.getLast?_eq_some_getLast hl₀, Option.some.injEq] at hp₀
      exact hp₀
    have hi : i + 1 < (L' k₀).length := by
      by_contra hnot
      have hi_eq : i = (L' k₀).length - 1 := by omega
      have hu_v₀ : u = v₀ := by
        rw [← hu_eq, ← hlast₀, List.getLast_eq_getElem]
        congr 1
      exact hadj_uv₀.ne hu_v₀
    let v₁ := (L' k₀)[i + 1]
    have hv₁_mem : v₁ ∈ A := hp₀_dir i hi hu_eq
    obtain ⟨q₁, hq₁_end, hq₁_dir⟩ := hq v₁ hv₁_mem
    have hq₁_ne : q₁ ≠ (k₀, true) := by
      intro heq
      rw [heq, hp₀, Option.some.injEq] at hq₁_end
      exact hv₀_not_mem (hq₁_end ▸ hv₁_mem)
    obtain ⟨hadj_uv₁, hL'', hend''_k₀, hend''_other, hdir''_other⟩ :=
      isPathDecomp_posaRotate hadj_uv₀ hL' k₀ hp₀ hi hu_eq
    let L'' := Function.update L' k₀ (posaRotate (L' k₀) i)
    have hq₁_end'' : endVert L'' q₁ = some v₁ := by
      rw [hend''_other q₁ hq₁_ne, hq₁_end]
    have hq₁_dir'' : DirNeighbor (L'' q₁.1) q₁.2 u (A.erase v₁) :=
      hdir''_other q₁ hq₁_ne A hq₁_dir
    have hq'' : ∀ w ∈ A.erase v₁, ∃ q : Fin t × Bool,
        endVert L'' q = some w ∧ DirNeighbor (L'' q.1) q.2 u (A.erase v₁) := by
      intro w hw
      obtain ⟨q, hq_end, hq_dir⟩ := hq w (Finset.mem_of_mem_erase hw)
      have hq_ne : q ≠ (k₀, true) := by
        intro heq
        rw [heq, hp₀, Option.some.injEq] at hq_end
        exact hv₀_not_mem (hq_end ▸ Finset.mem_of_mem_erase hw)
      exact ⟨q, by rw [hend''_other q hq_ne, hq_end], hdir''_other q hq_ne A hq_dir⟩
    obtain ⟨L, σ', hL, hσ'_q₁, hσ'_other⟩ :=
      ih v₁ hv₁_mem hadj_uv₁ hL'' q₁ hq₁_end'' hq₁_dir'' hq''
    refine ⟨L, (Equiv.swap (k₀, true) q₁).trans σ', hL, ?_, ?_⟩
    · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
      exact hσ'_q₁
    · intro p hp
      simp only [Equiv.trans_apply]
      by_cases hpq₁ : p = q₁
      · subst hpq₁
        rw [Equiv.swap_apply_right, hσ'_other (k₀, true) hq₁_ne.symm, hend''_k₀, hq₁_end]
      · rw [Equiv.swap_apply_of_ne_of_ne hp hpq₁, hσ'_other p hpq₁, hend''_other p hp]
  · obtain ⟨hL, hend_u, hend_other⟩ := isPathDecomp_append_singleton hadj_uv₀ hL' k₀ hp₀ hu_mem
    exact ⟨Function.update L' k₀ (L' k₀ ++ [u]), Equiv.refl _, hL, hend_u, hend_other⟩

lemma lemma_fan2_aux [DecidableEq V] {t : ℕ} (n : ℕ) :
    ∀ (A : Finset V) (_ : A.card = n) (u : V)
      {G : SimpleGraph V} {v₀ : V} (_ : G.Adj u v₀) (_ : v₀ ∉ A)
      {L' : Fin t → List V} (_ : IsPathDecomp (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}) L')
      (p₀ : Fin t × Bool) (_ : endVert L' p₀ = some v₀)
      (_ : DirNeighbor (L' p₀.1) p₀.2 u A)
      (_ : ∀ w ∈ A, ∃ q : Fin t × Bool, endVert L' q = some w ∧ DirNeighbor (L' q.1) q.2 u A),
      ∃ (L : Fin t → List V) (σ : Equiv.Perm (Fin t × Bool)),
        IsPathDecomp G L ∧
        endVert L (σ p₀) = some u ∧
        ∀ p ≠ p₀, endVert L (σ p) = endVert L' p := by
  induction n with
  | zero =>
    intro A hcard u G v₀ hadj_uv₀ hv₀_not_mem L' hL' ⟨k₀, b₀⟩ hp₀ hp₀_dir hq
    have hih : ∀ v₁ ∈ A, ∀ {L'' : Fin t → List V},
        G.Adj u v₁ → IsPathDecomp (G \ SimpleGraph.fromEdgeSet {s(u, v₁)}) L'' →
        ∀ q₁ : Fin t × Bool, endVert L'' q₁ = some v₁ →
        DirNeighbor (L'' q₁.1) q₁.2 u (A.erase v₁) →
        (∀ w ∈ A.erase v₁, ∃ q : Fin t × Bool,
          endVert L'' q = some w ∧ DirNeighbor (L'' q.1) q.2 u (A.erase v₁)) →
        ∃ (L : Fin t → List V) (σ' : Equiv.Perm (Fin t × Bool)),
          IsPathDecomp G L ∧
          endVert L (σ' q₁) = some u ∧
          ∀ p ≠ q₁, endVert L (σ' p) = endVert L'' p := by
      intro v₁ hv₁
      rw [Finset.card_eq_zero] at hcard
      subst hcard
      exact absurd hv₁ (Finset.notMem_empty v₁)
    cases b₀
    · obtain ⟨hL'_rev, hend_rev, hdir_rev⟩ := isPathDecomp_reverse hL' k₀
      let σ₀ : Equiv.Perm (Fin t × Bool) := Equiv.swap (k₀, false) (k₀, true)
      have hp₀_rev : endVert (Function.update L' k₀ (L' k₀).reverse) (k₀, true) = some v₀ := by
        have hsw : σ₀ (k₀, false) = (k₀, true) := Equiv.swap_apply_left (k₀, false) (k₀, true)
        rw [← hsw, hend_rev, hp₀]
      have hp₀_dir_rev : DirNeighbor (Function.update L' k₀ (L' k₀).reverse k₀) true u A := by
        have hsw : σ₀ (k₀, false) = (k₀, true) := Equiv.swap_apply_left (k₀, false) (k₀, true)
        have hd := hdir_rev (k₀, false) u A hp₀_dir
        rwa [hsw] at hd
      have hq_rev : ∀ w ∈ A, ∃ q : Fin t × Bool,
          endVert (Function.update L' k₀ (L' k₀).reverse) q = some w ∧
          DirNeighbor (Function.update L' k₀ (L' k₀).reverse q.1) q.2 u A := by
        intro w hw
        obtain ⟨q, hq_e, hq_d⟩ := hq w hw
        exact ⟨σ₀ q, by rw [hend_rev, hq_e], hdir_rev q u A hq_d⟩
      obtain ⟨L, σ, hL, hσ_u, hσ_other⟩ :=
        lemma_fan2_step hadj_uv₀ hv₀_not_mem hL'_rev k₀ hp₀_rev hp₀_dir_rev hq_rev hih
      refine ⟨L, σ₀.trans σ, hL, ?_, ?_⟩
      · simp only [Equiv.trans_apply, σ₀, Equiv.swap_apply_left]
        exact hσ_u
      · intro p hp
        simp only [Equiv.trans_apply]
        have hne : σ₀ p ≠ (k₀, true) := by
          intro heq
          have : σ₀ (σ₀ p) = σ₀ (k₀, true) := congrArg σ₀ heq
          simp only [σ₀, Equiv.swap_apply_self, Equiv.swap_apply_right] at this
          exact hp this
        rw [hσ_other (σ₀ p) hne, hend_rev]
    · exact lemma_fan2_step hadj_uv₀ hv₀_not_mem hL' k₀ hp₀ hp₀_dir hq hih
  | succ n ih =>
    intro A hcard u G v₀ hadj_uv₀ hv₀_not_mem L' hL' ⟨k₀, b₀⟩ hp₀ hp₀_dir hq
    have hih : ∀ v₁ ∈ A, ∀ {L'' : Fin t → List V},
        G.Adj u v₁ → IsPathDecomp (G \ SimpleGraph.fromEdgeSet {s(u, v₁)}) L'' →
        ∀ q₁ : Fin t × Bool, endVert L'' q₁ = some v₁ →
        DirNeighbor (L'' q₁.1) q₁.2 u (A.erase v₁) →
        (∀ w ∈ A.erase v₁, ∃ q : Fin t × Bool,
          endVert L'' q = some w ∧ DirNeighbor (L'' q.1) q.2 u (A.erase v₁)) →
        ∃ (L : Fin t → List V) (σ' : Equiv.Perm (Fin t × Bool)),
          IsPathDecomp G L ∧
          endVert L (σ' q₁) = some u ∧
          ∀ p ≠ q₁, endVert L (σ' p) = endVert L'' p := by
      intro v₁ hv₁ L'' hadj_uv₁ hL'' q₁ hq₁_end hq₁_dir hq''
      have hcard_erase : (A.erase v₁).card = n := by
        rw [Finset.card_erase_of_mem hv₁, hcard, Nat.add_sub_cancel]
      exact ih (A.erase v₁) hcard_erase u hadj_uv₁ (Finset.notMem_erase v₁ A)
        hL'' q₁ hq₁_end hq₁_dir hq''
    cases b₀
    · obtain ⟨hL'_rev, hend_rev, hdir_rev⟩ := isPathDecomp_reverse hL' k₀
      let σ₀ : Equiv.Perm (Fin t × Bool) := Equiv.swap (k₀, false) (k₀, true)
      have hp₀_rev : endVert (Function.update L' k₀ (L' k₀).reverse) (k₀, true) = some v₀ := by
        have hsw : σ₀ (k₀, false) = (k₀, true) := Equiv.swap_apply_left (k₀, false) (k₀, true)
        rw [← hsw, hend_rev, hp₀]
      have hp₀_dir_rev : DirNeighbor (Function.update L' k₀ (L' k₀).reverse k₀) true u A := by
        have hsw : σ₀ (k₀, false) = (k₀, true) := Equiv.swap_apply_left (k₀, false) (k₀, true)
        have hd := hdir_rev (k₀, false) u A hp₀_dir
        rwa [hsw] at hd
      have hq_rev : ∀ w ∈ A, ∃ q : Fin t × Bool,
          endVert (Function.update L' k₀ (L' k₀).reverse) q = some w ∧
          DirNeighbor (Function.update L' k₀ (L' k₀).reverse q.1) q.2 u A := by
        intro w hw
        obtain ⟨q, hq_e, hq_d⟩ := hq w hw
        exact ⟨σ₀ q, by rw [hend_rev, hq_e], hdir_rev q u A hq_d⟩
      obtain ⟨L, σ, hL, hσ_u, hσ_other⟩ :=
        lemma_fan2_step hadj_uv₀ hv₀_not_mem hL'_rev k₀ hp₀_rev hp₀_dir_rev hq_rev hih
      refine ⟨L, σ₀.trans σ, hL, ?_, ?_⟩
      · simp only [Equiv.trans_apply, σ₀, Equiv.swap_apply_left]
        exact hσ_u
      · intro p hp
        simp only [Equiv.trans_apply]
        have hne : σ₀ p ≠ (k₀, true) := by
          intro heq
          have : σ₀ (σ₀ p) = σ₀ (k₀, true) := congrArg σ₀ heq
          simp only [σ₀, Equiv.swap_apply_self, Equiv.swap_apply_right] at this
          exact hp this
        rw [hσ_other (σ₀ p) hne, hend_rev]
    · exact lemma_fan2_step hadj_uv₀ hv₀_not_mem hL' k₀ hp₀ hp₀_dir hq hih

/-- Fan's Path Rotation Lemma (`lemma:fan2`): given a path decomposition `L'` of
`G' = G \ {s(u, v₀)}` where `v₀` is the endpoint of `p₀` and every neighbor `w` of `u` in `G'`
is the endpoint of some path-end `q`, we can transform `L'` into a path decomposition `L` of `G`
that moves the endpoint at `p₀` from `v₀` to `u` and preserves all other path-ends. -/
theorem lemma_fan2 [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v₀ : V}
    (hadj_uv₀ : G.Adj u v₀) {t : ℕ} {L' : Fin t → List V}
    (hL' : IsPathDecomp (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}) L')
    (p₀ : Fin t × Bool) (hp₀ : endVert L' p₀ = some v₀)
    (hq : ∀ w, (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).Adj u w →
      ∃ q : Fin t × Bool, endVert L' q = some w) :
    ∃ (L : Fin t → List V) (σ : Equiv.Perm (Fin t × Bool)),
      IsPathDecomp G L ∧
      endVert L (σ p₀) = some u ∧
      ∀ p ≠ p₀, endVert L (σ p) = endVert L' p := by
  classical
  let G' := G \ SimpleGraph.fromEdgeSet {s(u, v₀)}
  let A := G'.neighborFinset u
  have hv₀_not_mem : v₀ ∉ A := by
    rw [mem_neighborFinset, ← mem_edgeSet, mem_edgeSet_sdiff_singleton]
    intro h
    exact h.2 rfl
  have hp₀_dir : DirNeighbor (L' p₀.1) p₀.2 u A :=
    dirNeighbor_of_isChain (hL'.isChain p₀.1) p₀.2 u
  have hq_A : ∀ w ∈ A, ∃ q : Fin t × Bool, endVert L' q = some w ∧ DirNeighbor (L' q.1) q.2 u A := by
    intro w hw
    rw [mem_neighborFinset] at hw
    obtain ⟨q, hq_end⟩ := hq w hw
    exact ⟨q, hq_end, dirNeighbor_of_isChain (hL'.isChain q.1) q.2 u⟩
  exact lemma_fan2_aux A.card A rfl u hadj_uv₀ hv₀_not_mem hL' p₀ hp₀ hp₀_dir hq_A

lemma adj_sdiff_singleton_iff {G : SimpleGraph V} (u v₀ x y : V) :
    (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v₀) := by
  rw [← mem_edgeSet, mem_edgeSet_sdiff_singleton, mem_edgeSet]

open scoped Classical in
lemma neighborFinset_sdiff_singleton_left [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v₀ : V} :
    (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).neighborFinset u =
      (G.neighborFinset u).erase v₀ := by
  ext w
  rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset, adj_sdiff_singleton_iff]
  constructor
  · rintro ⟨hadj, hne⟩
    refine ⟨?_, hadj⟩
    rintro rfl
    exact hne rfl
  · rintro ⟨hne, hadj⟩
    refine ⟨hadj, ?_⟩
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, h⟩
    · exact hne rfl
    · exact hadj.ne h.symm

open scoped Classical in
lemma degree_sdiff_singleton_left [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v₀ : V} (hadj : G.Adj u v₀) :
    G.degree u = (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree u + 1 := by
  simp only [SimpleGraph.degree, neighborFinset_sdiff_singleton_left]
  have hmem : v₀ ∈ G.neighborFinset u := by rwa [mem_neighborFinset]
  exact (Finset.card_erase_add_one hmem).symm

open scoped Classical in
lemma degree_sdiff_singleton_right [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v₀ : V} (hadj : G.Adj u v₀) :
    G.degree v₀ = (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v₀ + 1 := by
  have heq : (s(u, v₀) : Sym2 V) = s(v₀, u) := Sym2.eq_swap
  have hnf : (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).neighborFinset v₀ =
      (G.neighborFinset v₀).erase u := by
    ext w
    rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset, adj_sdiff_singleton_iff, heq]
    constructor
    · rintro ⟨hadj', hne⟩
      refine ⟨?_, hadj'⟩
      rintro rfl
      exact hne rfl
    · rintro ⟨hne, hadj'⟩
      refine ⟨hadj', ?_⟩
      intro heq'
      rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨_, rfl⟩ | ⟨rfl, h⟩
      · exact hne rfl
      · exact hadj'.ne h.symm
  simp only [SimpleGraph.degree, hnf]
  have hmem : u ∈ G.neighborFinset v₀ := by
    rw [mem_neighborFinset]
    exact hadj.symm
  exact (Finset.card_erase_add_one hmem).symm

open scoped Classical in
lemma degree_sdiff_singleton_of_ne [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v₀ w : V} (hwu : w ≠ u) (hwv₀ : w ≠ v₀) :
    (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree w = G.degree w := by
  simp only [SimpleGraph.degree]
  congr 1
  ext z
  rw [mem_neighborFinset, mem_neighborFinset, adj_sdiff_singleton_iff]
  refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, ?_⟩⟩
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hwu rfl
  · exact hwv₀ rfl

open scoped Classical in
lemma card_edgeFinset_sdiff_singleton [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v₀ : V} (hadj : G.Adj u v₀) :
    G.edgeFinset.card = (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).edgeFinset.card + 1 := by
  have heq : (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).edgeFinset =
      G.edgeFinset.erase s(u, v₀) := by
    ext e
    rw [mem_edgeFinset, Finset.mem_erase, mem_edgeFinset, mem_edgeSet_sdiff_singleton, and_comm]
  rw [heq]
  have hmem : s(u, v₀) ∈ G.edgeFinset := by rwa [mem_edgeFinset, mem_edgeSet]
  exact (Finset.card_erase_add_one hmem).symm

/-- Weight of a vertex degree for path-end counting: `0` for isolated vertices, `1` for odd-degree
vertices, and `2` for positive even-degree vertices. -/
def endWeight (d : ℕ) : ℕ :=
  if d = 0 then 0 else if d % 2 = 1 then 1 else 2

lemma endWeight_le_two (d : ℕ) : endWeight d ≤ 2 := by
  unfold endWeight; split_ifs <;> omega

lemma endWeight_zero : endWeight 0 = 0 := rfl

lemma endWeight_succ_of_zero_or_odd {d : ℕ} (h : d = 0 ∨ d % 2 = 1) :
    endWeight (d + 1) = endWeight d + 1 := by
  unfold endWeight
  rcases h with rfl | hodd
  · rfl
  · have h2 : ¬ (d + 1) % 2 = 1 := by omega
    have h3 : d ≠ 0 := by omega
    simp [h2, h3, hodd]

lemma endWeight_succ_of_pos_even {d : ℕ} (hpos : 0 < d) (heven : d % 2 = 0) :
    endWeight (d + 1) + 1 = endWeight d := by
  unfold endWeight
  have h2 : (d + 1) % 2 = 1 := by omega
  have h3 : d ≠ 0 := by omega
  have h4 : ¬ d % 2 = 1 := by omega
  simp [h2, h3, h4]

/-- Adding a new 1-edge path `[u, v₀]` to a path decomposition of `G \ {s(u, v₀)}`. -/
lemma isPathDecomp_snoc [DecidableEq V] {G : SimpleGraph V} {u v₀ : V}
    (hadj_uv₀ : G.Adj u v₀) {t : ℕ} {L' : Fin t → List V}
    (hL' : IsPathDecomp (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}) L') :
    let L : Fin (t + 1) → List V := Fin.snoc L' [u, v₀]
    IsPathDecomp G L ∧
      endVert L (Fin.last t, false) = some u ∧
      endVert L (Fin.last t, true) = some v₀ ∧
      (∀ (k : Fin t) (b : Bool), endVert L (k.castSucc, b) = endVert L' (k, b)) := by
  intro L
  have hnot_consec : ∀ k, ¬ IsConsecPair (L' k) s(u, v₀) := by
    intro k hc
    have hmem : s(u, v₀) ∈ (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).edgeSet :=
      (hL'.hadj s(u, v₀)).mpr ⟨k, hc⟩
    rw [mem_edgeSet_sdiff_singleton] at hmem
    exact hmem.2 rfl
  have hconsec_pair : ∀ e, IsConsecPair [u, v₀] e ↔ e = s(u, v₀) := by
    intro e
    constructor
    · rintro ⟨j, hj, rfl⟩
      simp only [List.length_cons, List.length_nil] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      rfl
    · rintro rfl
      exact ⟨0, by simp, rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k
    refine Fin.lastCases ?_ ?_ k
    · simp [L, Fin.snoc_last]
    · intro i
      simp only [L, Fin.snoc_castSucc]
      exact hL'.hlen i
  · intro k
    refine Fin.lastCases ?_ ?_ k
    · simp [L, Fin.snoc_last, hadj_uv₀.ne]
    · intro i
      simp only [L, Fin.snoc_castSucc]
      exact hL'.hnodup i
  · intro e
    constructor
    · intro he
      by_cases heq : e = s(u, v₀)
      · subst heq
        refine ⟨Fin.last t, ?_⟩
        simp [L, Fin.snoc_last, hconsec_pair]
      · have he' : e ∈ (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).edgeSet :=
          (mem_edgeSet_sdiff_singleton _ _).mpr ⟨he, heq⟩
        obtain ⟨k, hk⟩ := (hL'.hadj e).mp he'
        refine ⟨k.castSucc, ?_⟩
        simpa [L, Fin.snoc_castSucc] using hk
    · rintro ⟨k, hk⟩
      revert hk
      refine Fin.lastCases ?_ ?_ k
      · simp only [L, Fin.snoc_last, hconsec_pair]
        rintro rfl
        rwa [mem_edgeSet]
      · intro i hi
        simp only [L, Fin.snoc_castSucc] at hi
        exact ((mem_edgeSet_sdiff_singleton _ _).mp ((hL'.hadj e).mpr ⟨i, hi⟩)).1
  · intro k₁ k₂ e h₁ h₂
    revert h₁ h₂
    refine Fin.lastCases ?_ (fun i₁ ↦ ?_) k₁ <;> refine Fin.lastCases ?_ (fun i₂ ↦ ?_) k₂
    · intro _ _; rfl
    · simp only [L, Fin.snoc_last, Fin.snoc_castSucc, hconsec_pair]
      rintro rfl h₂
      exact absurd h₂ (hnot_consec i₂)
    · simp only [L, Fin.snoc_last, Fin.snoc_castSucc, hconsec_pair]
      rintro h₁ rfl
      exact absurd h₁ (hnot_consec i₁)
    · simp only [L, Fin.snoc_castSucc]
      intro h₁ h₂
      exact congrArg Fin.castSucc (hL'.hdisj i₁ i₂ e h₁ h₂)
  · simp [L, endVert, Fin.snoc_last]
  · simp [L, endVert, Fin.snoc_last]
  · intro k b
    simp [L, endVert, Fin.snoc_castSucc]

/-- Invariant stating that every odd-degree vertex has at least 1 path-end in `L` and every
positive even-degree vertex has at least 2 distinct path-ends in `L`. -/
def HasValidEnds [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (L : Fin t → List V) : Prop :=
  (∀ w, G.degree w % 2 = 1 → ∃ p, endVert L p = some w) ∧
  (∀ w, G.degree w % 2 = 0 → 0 < G.degree w →
    ∃ p₁ p₂, p₁ ≠ p₂ ∧ endVert L p₁ = some w ∧ endVert L p₂ = some w)

lemma HasValidEnds.exists_endVert_of_degree_pos [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} {L : Fin t → List V} (h : HasValidEnds G L)
    {w : V} (hw : 0 < G.degree w) :
    ∃ p, endVert L p = some w := by
  rcases Nat.mod_two_eq_zero_or_one (G.degree w) with heven | hodd
  · obtain ⟨p₁, _, _, hp₁, _⟩ := h.2 w heven hw
    exact ⟨p₁, hp₁⟩
  · exact h.1 w hodd

open scoped Classical in
lemma sum_endWeight_sdiff_singleton [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v₀ : V} (hadj : G.Adj u v₀) :
    let G' := G \ SimpleGraph.fromEdgeSet {s(u, v₀)}
    (∑ v : V, endWeight (G.degree v)) + endWeight (G'.degree u) + endWeight (G'.degree v₀) =
      (∑ v : V, endWeight (G'.degree v)) + endWeight (G.degree u) + endWeight (G.degree v₀) := by
  intro G'
  have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  have hv₀_mem : v₀ ∈ (Finset.univ.erase u : Finset V) :=
    Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ v₀⟩
  have hsum_G : ∑ v : V, endWeight (G.degree v) =
      endWeight (G.degree u) + (endWeight (G.degree v₀) +
        ∑ v ∈ (Finset.univ.erase u).erase v₀, endWeight (G.degree v)) := by
    rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hv₀_mem]
  have hsum_G' : ∑ v : V, endWeight (G'.degree v) =
      endWeight (G'.degree u) + (endWeight (G'.degree v₀) +
        ∑ v ∈ (Finset.univ.erase u).erase v₀, endWeight (G'.degree v)) := by
    rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hv₀_mem]
  have hrest : ∑ v ∈ (Finset.univ.erase u).erase v₀, endWeight (G'.degree v) =
      ∑ v ∈ (Finset.univ.erase u).erase v₀, endWeight (G.degree v) := by
    refine Finset.sum_congr rfl (fun w hw ↦ ?_)
    rw [Finset.mem_erase, Finset.mem_erase] at hw
    rw [degree_sdiff_singleton_of_ne hw.2.1 hw.1]
  omega

open scoped Classical in
/-- Unified step lemma: given a path decomposition `L'` of `G' = G \ {s(u, v₀)}` satisfying
`HasValidEnds G' L'` where `G'.degree u = 0 ∨ G'.degree u % 2 = 1`, we obtain a path decomposition
`L` of `G` satisfying `HasValidEnds G L` and `2 * t ≤ ∑ v, endWeight (G.degree v)`. -/
lemma exists_isPathDecomp_of_sdiff_singleton [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v₀ : V} (hadj_uv₀ : G.Adj u v₀)
    (hu : (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree u = 0 ∨
      (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree u % 2 = 1)
    {t' : ℕ} {L' : Fin t' → List V}
    (hL' : IsPathDecomp (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}) L')
    (hvalid' : HasValidEnds (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}) L')
    (ht' : 2 * t' ≤ ∑ v : V, endWeight ((G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v)) :
    ∃ (t : ℕ) (L : Fin t → List V),
      IsPathDecomp G L ∧ HasValidEnds G L ∧ 2 * t ≤ ∑ v : V, endWeight (G.degree v) := by
  have hdeg_u : G.degree u = (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree u + 1 :=
    degree_sdiff_singleton_left hadj_uv₀
  have hdeg_v₀ : G.degree v₀ = (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v₀ + 1 :=
    degree_sdiff_singleton_right hadj_uv₀
  have hsum_eq := sum_endWeight_sdiff_singleton hadj_uv₀
  dsimp only at hsum_eq
  have hw_u : endWeight (G.degree u) =
      endWeight ((G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree u) + 1 := by
    rw [hdeg_u]
    exact endWeight_succ_of_zero_or_odd hu
  by_cases hv₀ : (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v₀ = 0 ∨
      (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v₀ % 2 = 1
  · have hw_v₀ : endWeight (G.degree v₀) =
        endWeight ((G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v₀) + 1 := by
      rw [hdeg_v₀]
      exact endWeight_succ_of_zero_or_odd hv₀
    obtain ⟨hL, hend_u, hend_v₀, hend_cast⟩ := isPathDecomp_snoc hadj_uv₀ hL'
    let L : Fin (t' + 1) → List V := Fin.snoc L' [u, v₀]
    refine ⟨t' + 1, L, hL, ⟨?_, ?_⟩, by omega⟩
    · intro w hw_odd
      by_cases hwu : w = u
      · subst hwu
        exact ⟨(Fin.last t', false), hend_u⟩
      · by_cases hwv₀ : w = v₀
        · subst hwv₀
          exact ⟨(Fin.last t', true), hend_v₀⟩
        · have hw' : (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree w % 2 = 1 := by
            rwa [degree_sdiff_singleton_of_ne hwu hwv₀]
          obtain ⟨⟨k, b⟩, hk⟩ := hvalid'.1 w hw'
          exact ⟨(k.castSucc, b), by rw [hend_cast, hk]⟩
    · intro w hw_even hw_pos
      by_cases hwu : w = u
      · subst hwu
        have hu_odd' : (G \ SimpleGraph.fromEdgeSet {s(w, v₀)}).degree w % 2 = 1 := by omega
        obtain ⟨⟨k₁, b₁⟩, hk₁⟩ := hvalid'.1 w hu_odd'
        refine ⟨(k₁.castSucc, b₁), (Fin.last t', false), ?_, by rw [hend_cast, hk₁], hend_u⟩
        intro heq
        exact Fin.castSucc_ne_last k₁ (Prod.ext_iff.mp heq).1
      · by_cases hwv₀ : w = v₀
        · subst hwv₀
          have hv₀_odd' : (G \ SimpleGraph.fromEdgeSet {s(u, w)}).degree w % 2 = 1 := by omega
          obtain ⟨⟨k₁, b₁⟩, hk₁⟩ := hvalid'.1 w hv₀_odd'
          refine ⟨(k₁.castSucc, b₁), (Fin.last t', true), ?_, by rw [hend_cast, hk₁], hend_v₀⟩
          intro heq
          exact Fin.castSucc_ne_last k₁ (Prod.ext_iff.mp heq).1
        · have hw_deg : (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree w = G.degree w :=
            degree_sdiff_singleton_of_ne hwu hwv₀
          obtain ⟨⟨k₁, b₁⟩, ⟨k₂, b₂⟩, hne, hk₁, hk₂⟩ :=
            hvalid'.2 w (by omega) (by omega)
          refine ⟨(k₁.castSucc, b₁), (k₂.castSucc, b₂), ?_,
            by rw [hend_cast, hk₁], by rw [hend_cast, hk₂]⟩
          intro heq
          apply hne
          exact Prod.ext (Fin.castSucc_inj.mp (Prod.ext_iff.mp heq).1) (Prod.ext_iff.mp heq).2
  · have hv₀_pos : 0 < (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v₀ := by
      rcases Nat.eq_zero_or_pos ((G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v₀) with h0 | hpos
      · exact absurd (Or.inl h0) hv₀
      · exact hpos
    have hv₀_even : (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v₀ % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one ((G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v₀) with heven | hodd
      · exact heven
      · exact absurd (Or.inr hodd) hv₀
    have hw_v₀ : endWeight (G.degree v₀) + 1 =
        endWeight ((G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v₀) := by
      rw [hdeg_v₀]
      exact endWeight_succ_of_pos_even hv₀_pos hv₀_even
    obtain ⟨p₀, p₂, hp₀_ne_p₂, hp₀_end, hp₂_end⟩ := hvalid'.2 v₀ hv₀_even hv₀_pos
    have hq : ∀ w, (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).Adj u w →
        ∃ q : Fin t' × Bool, endVert L' q = some w := by
      intro w hadj_uw
      have hw_pos : 0 < (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree w := by
        rw [SimpleGraph.degree, Finset.card_pos]
        exact ⟨u, by rw [mem_neighborFinset]; exact hadj_uw.symm⟩
      exact hvalid'.exists_endVert_of_degree_pos hw_pos
    obtain ⟨L, σ, hL, hσ_p₀, hσ_other⟩ := lemma_fan2 hadj_uv₀ hL' p₀ hp₀_end hq
    refine ⟨t', L, hL, ⟨?_, ?_⟩, by omega⟩
    · intro w hw_odd
      by_cases hwu : w = u
      · subst hwu
        exact ⟨σ p₀, hσ_p₀⟩
      · by_cases hwv₀ : w = v₀
        · subst hwv₀
          exact ⟨σ p₂, by rw [hσ_other p₂ hp₀_ne_p₂.symm, hp₂_end]⟩
        · have hw' : (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree w % 2 = 1 := by
            rwa [degree_sdiff_singleton_of_ne hwu hwv₀]
          obtain ⟨p, hp⟩ := hvalid'.1 w hw'
          have hp_ne : p ≠ p₀ := by
            intro rfl
            rw [hp₀_end, Option.some.injEq] at hp
            exact hwv₀ hp.symm
          exact ⟨σ p, by rw [hσ_other p hp_ne, hp]⟩
    · intro w hw_even hw_pos
      by_cases hwu : w = u
      · subst hwu
        have hu_odd' : (G \ SimpleGraph.fromEdgeSet {s(w, v₀)}).degree w % 2 = 1 := by omega
        obtain ⟨p₁, hp₁⟩ := hvalid'.1 w hu_odd'
        have hp₁_ne : p₁ ≠ p₀ := by
          intro rfl
          rw [hp₀_end, Option.some.injEq] at hp₁
          exact hadj_uv₀.ne hp₁.symm
        refine ⟨σ p₀, σ p₁, fun h ↦ hp₁_ne.symm (σ.injective h), hσ_p₀,
          by rw [hσ_other p₁ hp₁_ne, hp₁]⟩
      · by_cases hwv₀ : w = v₀
        · subst hwv₀
          omega
        · have hw_deg : (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree w = G.degree w :=
            degree_sdiff_singleton_of_ne hwu hwv₀
          obtain ⟨p₁, p₂', hne, hp₁, hp₂'⟩ := hvalid'.2 w (by omega) (by omega)
          have hp₁_ne : p₁ ≠ p₀ := by
            intro rfl
            rw [hp₀_end, Option.some.injEq] at hp₁
            exact hwv₀ hp₁.symm
          have hp₂'_ne : p₂' ≠ p₀ := by
            intro rfl
            rw [hp₀_end, Option.some.injEq] at hp₂'
            exact hwv₀ hp₂'.symm
          refine ⟨σ p₁, σ p₂', fun h ↦ hne (σ.injective h),
            by rw [hσ_other p₁ hp₁_ne, hp₁], by rw [hσ_other p₂' hp₂'_ne, hp₂']⟩

open scoped Classical in
lemma exists_edge_of_odd_vertex [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    {x y : V} (hxy : ∀ v : V, G.degree v % 2 = 1 → v = x ∨ v = y)
    (hx : G.degree x % 2 = 1) :
    ∃ u v₀ x' y' : V,
      G.Adj u v₀ ∧
      ((G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree u = 0 ∨
        (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree u % 2 = 1) ∧
      (∀ v : V, (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v % 2 = 1 → v = x' ∨ v = y') := by
  by_cases hex : ∃ u, G.Adj u x ∧ G.degree u % 2 = 0
  · obtain ⟨u, hadj_ux, hu_even⟩ := hex
    have hdeg_u := degree_sdiff_singleton_left hadj_ux
    have hdeg_x := degree_sdiff_singleton_right hadj_ux
    refine ⟨u, x, u, y, hadj_ux, Or.inr (by omega), ?_⟩
    intro v hv_odd
    by_cases hvu : v = u
    · exact Or.inl hvu
    · by_cases hvx : v = x
      · subst hvx
        omega
      · rw [degree_sdiff_singleton_of_ne hvu hvx] at hv_odd
        rcases hxy v hv_odd with rfl | rfl
        · exact absurd rfl hvx
        · exact Or.inr rfl
  · push Not at hex
    have hx_pos : 0 < G.degree x := by omega
    rw [SimpleGraph.degree, Finset.card_pos] at hx_pos
    obtain ⟨w₀, hw₀⟩ := hx_pos
    rw [mem_neighborFinset] at hw₀
    have hall_y : ∀ w, G.Adj x w → w = y := by
      intro w hadj_xw
      have hw_odd : G.degree w % 2 = 1 := by
        have h := hex w hadj_xw.symm
        omega
      rcases hxy w hw_odd with rfl | rfl
      · exact absurd rfl hadj_xw.ne
      · rfl
    have hw₀_eq : w₀ = y := hall_y w₀ hw₀
    subst hw₀_eq
    have hy_odd : G.degree w₀ % 2 = 1 := by
      have h := hex w₀ hw₀.symm
      omega
    have hdeg_x0 : (G \ SimpleGraph.fromEdgeSet {s(x, w₀)}).degree x = 0 := by
      rw [SimpleGraph.degree, neighborFinset_sdiff_singleton_left, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [Finset.mem_erase, mem_neighborFinset] at hw
      exact hw.1 (hall_y w hw.2)
    have hdeg_y := degree_sdiff_singleton_right hw₀
    refine ⟨x, w₀, x, w₀, hw₀, Or.inl hdeg_x0, ?_⟩
    intro v hv_odd
    by_cases hvx : v = x
    · exact Or.inl hvx
    · by_cases hvy : v = w₀
      · exact Or.inr hvy
      · rw [degree_sdiff_singleton_of_ne hvx hvy] at hv_odd
        exact hxy v hv_odd

open scoped Classical in
lemma exists_edge_of_almost_even [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hpos : 0 < G.edgeFinset.card) (x y : V)
    (hxy : ∀ v : V, G.degree v % 2 = 1 → v = x ∨ v = y) :
    ∃ u v₀ x' y' : V,
      G.Adj u v₀ ∧
      ((G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree u = 0 ∨
        (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree u % 2 = 1) ∧
      (∀ v : V, (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).degree v % 2 = 1 → v = x' ∨ v = y') := by
  rcases Nat.mod_two_eq_zero_or_one (G.degree x) with hx_even | hx_odd
  · rcases Nat.mod_two_eq_zero_or_one (G.degree y) with hy_even | hy_odd
    · have hall_even : ∀ v : V, G.degree v % 2 = 0 := by
        intro v
        rcases Nat.mod_two_eq_zero_or_one (G.degree v) with hv_even | hv_odd
        · exact hv_even
        · rcases hxy v hv_odd with rfl | rfl <;> omega
      rw [Finset.card_pos] at hpos
      obtain ⟨e, he⟩ := hpos
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v₀ =>
        rw [mem_edgeSet] at he
        have hdeg_u := degree_sdiff_singleton_left he
        have hdeg_v₀ := degree_sdiff_singleton_right he
        have hu_even := hall_even u
        refine ⟨u, v₀, u, v₀, he, Or.inr (by omega), ?_⟩
        intro v hv_odd
        by_cases hvu : v = u
        · exact Or.inl hvu
        · by_cases hvv₀ : v = v₀
          · exact Or.inr hvv₀
          · rw [degree_sdiff_singleton_of_ne hvu hvv₀, hall_even v] at hv_odd
            omega
    · have hyx : ∀ v : V, G.degree v % 2 = 1 → v = y ∨ v = x :=
        fun v hv ↦ (hxy v hv).symm
      exact exists_edge_of_odd_vertex hyx hy_odd
  · exact exists_edge_of_odd_vertex hxy hx_odd

open scoped Classical in
lemma exists_isPathDecomp_of_almost_even_aux [Fintype V] [DecidableEq V] (m : ℕ) :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (_ : G.edgeFinset.card = m)
      (x y : V) (_ : ∀ v : V, G.degree v % 2 = 1 → v = x ∨ v = y),
      ∃ (t : ℕ) (L : Fin t → List V),
        IsPathDecomp G L ∧ HasValidEnds G L ∧ 2 * t ≤ ∑ v : V, endWeight (G.degree v) := by
  induction m with
  | zero =>
    intro G _ hcard x y _
    have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp hcard
    have hdeg_zero : ∀ w : V, G.degree w = 0 := by
      intro w
      rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_neighborFinset, ← mem_edgeSet, ← mem_edgeFinset, hempty] at hz
      exact Finset.notMem_empty _ hz
    refine ⟨0, Fin.elim0, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, Nat.zero_le _⟩
    · intro k; exact k.elim0
    · intro k; exact k.elim0
    · intro e
      constructor
      · intro he
        rw [← mem_edgeFinset, hempty] at he
        exact absurd he (Finset.notMem_empty e)
      · rintro ⟨k, _⟩
        exact k.elim0
    · intro k₁; exact k₁.elim0
    · intro w hw_odd
      rw [hdeg_zero w] at hw_odd
      omega
    · intro w _ hw_pos
      rw [hdeg_zero w] at hw_pos
      omega
  | succ m ih =>
    intro G _ hcard x y hxy
    obtain ⟨u, v₀, x', y', hadj_uv₀, hu_deg, hxy'⟩ :=
      exists_edge_of_almost_even (by omega) x y hxy
    have hcard_sdiff := card_edgeFinset_sdiff_singleton hadj_uv₀
    have hcard' : (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}).edgeFinset.card = m := by omega
    obtain ⟨t', L', hL', hvalid', ht'⟩ :=
      ih (G \ SimpleGraph.fromEdgeSet {s(u, v₀)}) (by convert hcard') x' y' hxy'
    exact exists_isPathDecomp_of_sdiff_singleton hadj_uv₀ hu_deg hL' hvalid' ht'

open scoped Classical in
/-- Every graph `G` with all even degrees whose non-isolated vertices lie in `S` admits an
edge-disjoint path decomposition into at most `S.card` simple paths. -/
theorem exists_isPathDecomp_of_even [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (heven : ∀ v : V, Even (G.degree v)) (S : Finset V)
    (hS : ∀ v : V, v ∉ S → G.degree v = 0) :
    ∃ (t : ℕ) (L : Fin t → List V), t ≤ S.card ∧ IsPathDecomp G L := by
  by_cases hne : (Finset.univ : Finset V).Nonempty
  · obtain ⟨x₀, _⟩ := hne
    have hxy : ∀ v : V, G.degree v % 2 = 1 → v = x₀ ∨ v = x₀ := by
      intro v hv_odd
      obtain ⟨k, hk⟩ := heven v
      omega
    obtain ⟨t, L, hL, _, ht⟩ :=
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
    exact ⟨t, L, by omega, hL⟩
  · have huniv : (Finset.univ : Finset V) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨0, Fin.elim0, Nat.zero_le _, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro k; exact k.elim0
    · intro k; exact k.elim0
    · intro e
      induction e using Sym2.ind with
      | _ u _ =>
        have : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
        rw [huniv] at this
        exact absurd this (Finset.notMem_empty u)
    · intro k₁; exact k₁.elim0

open scoped Classical in
/-- Every graph `G` whose non-isolated vertices lie in `S` decomposes into an acyclic subgraph
`F ≤ G` and at most `S.card` edge-disjoint simple paths in `G \ F`. -/
theorem exists_isAcyclic_and_isPathDecomp_sdiff [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (hS : ∀ v : V, v ∉ S → G.degree v = 0) :
    ∃ (F : SimpleGraph V) (t : ℕ) (L : Fin t → List V),
      F ≤ G ∧ F.IsAcyclic ∧ t ≤ S.card ∧ IsPathDecomp (G \ F) L := by
  obtain ⟨F, hFG, hF_acyc, heven⟩ := exists_isAcyclic_le_and_even_sdiff G
  have hS' : ∀ v : V, v ∉ S → (G \ F).degree v = 0 := by
    intro v hvS
    have hdeg := degree_sdiff_add_degree hFG v
    have hG0 := hS v hvS
    omega
  obtain ⟨t, L, ht, hL⟩ := exists_isPathDecomp_of_even (G \ F) heven S hS'
  exact ⟨F, t, L, hFG, hF_acyc, ht, hL⟩

end Erdos184
