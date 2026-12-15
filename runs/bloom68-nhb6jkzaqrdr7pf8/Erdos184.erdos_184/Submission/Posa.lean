import Submission.Basic

/-!
# Pósa's Rotation-Extension Lemma and Sparse Graph Decomposition
-/

open SimpleGraph

namespace Erdos184

variable {V : Type*}

/-- Construct a walk from a non-empty list of vertices that forms a chain in `G`. -/
def walkOfChain {G : SimpleGraph V} :
    ∀ (l : List V) (hl : l ≠ []) (_ : l.IsChain (fun a b ↦ G.Adj a b)),
      { p : G.Walk (l.head hl) (l.getLast hl) // p.support = l }
  | [], hl, _ => absurd rfl hl
  | [_a], _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: t, _, hchain =>
    have hab : G.Adj a b := (List.isChain_cons_cons.mp hchain).1
    have hchain' : (b :: t).IsChain (fun x y ↦ G.Adj x y) := (List.isChain_cons_cons.mp hchain).2
    let ⟨p, hp⟩ := walkOfChain (b :: t) (List.cons_ne_nil b t) hchain'
    ⟨Walk.cons hab p, congrArg (a :: ·) hp⟩

lemma isPath_walkOfChain {G : SimpleGraph V} {l : List V} (hl : l ≠ [])
    (hchain : l.IsChain (fun a b ↦ G.Adj a b)) (hnodup : l.Nodup) :
    (walkOfChain l hl hchain).1.IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [(walkOfChain l hl hchain).2]
  exact hnodup

lemma length_walkOfChain {G : SimpleGraph V} {l : List V} (hl : l ≠ [])
    (hchain : l.IsChain (fun a b ↦ G.Adj a b)) :
    (walkOfChain l hl hchain).1.length + 1 = l.length := by
  rw [← Walk.length_support, (walkOfChain l hl hchain).2]

/-- If a `Nodup` `G.Adj`-chain `l` has length at least 3 and its head and last vertex are adjacent,
it forms a simple cycle in `G` with support `l`. -/
lemma exists_isCycle_of_isChain_nodup {G : SimpleGraph V} {l : List V} (hl : l ≠ [])
    (hchain : l.IsChain (fun a b ↦ G.Adj a b)) (hnodup : l.Nodup)
    (hlen : 3 ≤ l.length) (hadj : G.Adj (l.head hl) (l.getLast hl)) :
    ∃ c : G.Walk (l.head hl) (l.head hl),
      c.IsCycle ∧ c.length = l.length ∧ ∀ z ∈ l, z ∈ c.support := by
  let p := (walkOfChain l hl hchain).1
  have hp : p.support = l := (walkOfChain l hl hchain).2
  have hp_path : p.IsPath := isPath_walkOfChain hl hchain hnodup
  have hplen : p.length + 1 = l.length := length_walkOfChain hl hchain
  let c : G.Walk (l.head hl) (l.head hl) := Walk.cons hadj p.reverse
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨by simp [c, hp_path.reverse], ?_⟩
    simp only [c, Walk.length_cons, Walk.length_reverse]
    omega
  · simp only [c, Walk.length_cons, Walk.length_reverse]
    omega
  · intro z hz
    simp only [c, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse, hp]
    exact Or.inr hz

/-- Pósa rotation of a vertex list `l` at index `i`: keep `l.take (i + 1)` and reverse
`l.drop (i + 1)`. -/
def posaRotate (l : List V) (i : ℕ) : List V :=
  l.take (i + 1) ++ (l.drop (i + 1)).reverse

lemma posaRotate_perm (l : List V) (i : ℕ) : (posaRotate l i).Perm l := by
  unfold posaRotate
  exact ((List.Perm.refl _).append (List.reverse_perm _)).trans
    (List.Perm.of_eq (List.take_append_drop (i + 1) l))

@[simp]
lemma length_posaRotate (l : List V) (i : ℕ) : (posaRotate l i).length = l.length :=
  (posaRotate_perm l i).length_eq

lemma nodup_posaRotate {l : List V} (hl : l.Nodup) (i : ℕ) : (posaRotate l i).Nodup :=
  (posaRotate_perm l i).nodup_iff.mpr hl

lemma toFinset_posaRotate [DecidableEq V] (l : List V) (i : ℕ) :
    (posaRotate l i).toFinset = l.toFinset := by
  ext x
  simp [(posaRotate_perm l i).mem_iff]

lemma posaRotate_ne_nil {l : List V} (hl : l ≠ []) (i : ℕ) : posaRotate l i ≠ [] := by
  intro h
  have hlen := length_posaRotate l i
  rw [h, List.length_nil] at hlen
  exact hl (List.eq_nil_of_length_eq_zero hlen.symm)

lemma getElem_posaRotate_lt (l : List V) (i k : ℕ) (hk : k ≤ i) (hk_len : k < l.length) :
    (posaRotate l i)[k]'(by rw [length_posaRotate]; exact hk_len) = l[k] := by
  unfold posaRotate
  rw [List.getElem_append_left (by simp; omega)]
  simp

lemma getElem_posaRotate_gt (l : List V) (i k : ℕ) (hk : i < k) (hk_len : k < l.length) :
    (posaRotate l i)[k]'(by rw [length_posaRotate]; exact hk_len) =
      l[l.length - 1 - (k - (i + 1))]'(by omega) := by
  unfold posaRotate
  have htake_len : (l.take (i + 1)).length = i + 1 := by simp; omega
  rw [List.getElem_append_right (by omega)]
  simp only [List.getElem_reverse, List.length_drop, List.getElem_drop, htake_len]
  congr 1
  omega

lemma head_posaRotate (l : List V) (hl : l ≠ []) (i : ℕ) :
    (posaRotate l i).head (posaRotate_ne_nil hl i) = l.head hl := by
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hl
  rw [← List.getElem_zero (by rw [length_posaRotate]; exact hlen),
    ← List.getElem_zero hlen]
  exact getElem_posaRotate_lt l i 0 (Nat.zero_le i) hlen

lemma getLast_posaRotate (l : List V) (hl : l ≠ []) (i : ℕ) (hi : i + 1 < l.length) :
    (posaRotate l i).getLast (posaRotate_ne_nil hl i) = l[i + 1] := by
  have hlen : (posaRotate l i).length = l.length := length_posaRotate l i
  rw [List.getLast_eq_getElem]
  have hgt := getElem_posaRotate_gt l i (l.length - 1) (by omega) (by omega)
  simp only [hlen]
  rw [hgt]
  congr 1
  omega

lemma isChain_posaRotate {G : SimpleGraph V} {l : List V} (hl : l ≠ [])
    (hchain : l.IsChain (fun a b ↦ G.Adj a b)) (i : ℕ) (hi : i + 1 < l.length)
    (hadj : G.Adj (l.getLast hl) l[i]) :
    (posaRotate l i).IsChain (fun a b ↦ G.Adj a b) := by
  rw [List.isChain_iff_getElem] at hchain ⊢
  intro k hk
  rw [length_posaRotate] at hk
  rcases lt_trichotomy k i with hlt | rfl | hgt
  · rw [getElem_posaRotate_lt l i k (by omega) (by omega),
      getElem_posaRotate_lt l i (k + 1) (by omega) (by omega)]
    exact hchain k hk
  · rw [getElem_posaRotate_lt l k k (by omega) (by omega),
      getElem_posaRotate_gt l k (k + 1) (by omega) (by omega)]
    have hlast : l[l.length - 1 - (k + 1 - (k + 1))] = l.getLast hl := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    rw [hlast]
    exact hadj.symm
  · rw [getElem_posaRotate_gt l i k (by omega) (by omega),
      getElem_posaRotate_gt l i (k + 1) (by omega) (by omega)]
    let m := l.length - 1 - (k + 1 - (i + 1))
    have hm : m + 1 < l.length := by omega
    have h1 : l.length - 1 - (k - (i + 1)) = m + 1 := by omega
    have h2 : l.length - 1 - (k + 1 - (i + 1)) = m := rfl
    simp only [h1, h2]
    exact (hchain m hm).symm

/-- Predicate that `e : Sym2 V` is an unordered consecutive pair in `l`. -/
def IsConsecPair (l : List V) (e : Sym2 V) : Prop :=
  ∃ j : ℕ, ∃ hj : j + 1 < l.length, e = s(l[j], l[j + 1])

lemma isConsecPair_posaRotate {l : List V} (hl : l ≠ []) (i : ℕ) (hi : i + 1 < l.length)
    {e : Sym2 V} (he : IsConsecPair (posaRotate l i) e) :
    IsConsecPair l e ∨ e = s(l[i], l.getLast hl) := by
  rcases he with ⟨k, hk, rfl⟩
  rw [length_posaRotate] at hk
  rcases lt_trichotomy k i with hlt | rfl | hgt
  · left
    rw [getElem_posaRotate_lt l i k (by omega) (by omega),
      getElem_posaRotate_lt l i (k + 1) (by omega) (by omega)]
    exact ⟨k, hk, rfl⟩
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
    exact ⟨m, hm, Sym2.eq_swap⟩

/-- Given a reference chain `l₀` and a vertex set `S`, the set of neighbors of `S` along `l₀`. -/
def chainNeighbors [DecidableEq V] (l₀ : List V) (S : Finset V) : Finset V :=
  S.biUnion (fun s ↦ {l₀.getD (l₀.idxOf s - 1) s, l₀.getD (l₀.idxOf s + 1) s})

lemma chainNeighbors_mono [DecidableEq V] (l₀ : List V) {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    chainNeighbors l₀ S₁ ⊆ chainNeighbors l₀ S₂ := by
  intro x hx
  rw [chainNeighbors, Finset.mem_biUnion] at hx ⊢
  rcases hx with ⟨s, hs, hx⟩
  exact ⟨s, h hs, hx⟩

lemma card_chainNeighbors_le [DecidableEq V] (l₀ : List V) (S : Finset V) :
    (chainNeighbors l₀ S).card ≤ 2 * S.card := by
  refine (Finset.card_biUnion_le).trans ?_
  have hle : ∑ s ∈ S, ({l₀.getD (l₀.idxOf s - 1) s, l₀.getD (l₀.idxOf s + 1) s} : Finset V).card ≤
      ∑ _s ∈ S, 2 := by
    refine Finset.sum_le_sum (fun s _ ↦ Finset.card_le_two)
  simpa [mul_comm] using hle

lemma mem_chainNeighbors_of_isConsecPair [DecidableEq V] {l₀ : List V} (hl₀_nodup : l₀.Nodup)
    {S : Finset V} {w s : V} (hs : s ∈ S) (hconsec : IsConsecPair l₀ s(w, s)) :
    w ∈ chainNeighbors l₀ S := by
  rcases hconsec with ⟨j, hj, heq⟩
  rw [Sym2.eq_iff] at heq
  rw [chainNeighbors, Finset.mem_biUnion]
  refine ⟨s, hs, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    have hidx : l₀.idxOf l₀[j + 1] = j + 1 := List.Nodup.idxOf_getElem hl₀_nodup (j + 1) hj
    rw [hidx, Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by omega)]
  · right
    have hidx : l₀.idxOf l₀[j] = j := List.Nodup.idxOf_getElem hl₀_nodup j (by omega)
    rw [hidx, List.getD_eq_getElem _ _ hj]

lemma take_posaRotate_of_le (l : List V) (i m : ℕ) (hi : i < l.length) (hm : m ≤ i + 1) :
    (posaRotate l i).take m = l.take m := by
  unfold posaRotate
  rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left hm]

lemma mem_drop_toFinset_of_take_eq [DecidableEq V] {l l₀ : List V} (hl_nodup : l.Nodup)
    (heq_finset : l.toFinset = l₀.toFinset) (m k : ℕ) (hm : m ≤ k) (hk : k < l.length)
    (htake : l.take m = l₀.take m) :
    l[k] ∈ (l₀.drop m).toFinset := by
  have hmem_l₀ : l[k] ∈ l₀ := by
    rw [← List.mem_toFinset, ← heq_finset, List.mem_toFinset]
    exact List.getElem_mem hk
  rw [ ← List.take_append_drop m l₀, List.mem_append] at hmem_l₀
  rcases hmem_l₀ with htake_mem | hdrop_mem
  · rw [← htake, List.mem_take_iff_getElem] at htake_mem
    rcases htake_mem with ⟨j, hj_lt, hj_eq⟩
    have hjeq : j = k := (List.Nodup.getElem_inj_iff hl_nodup).mp hj_eq
    omega
  · exact List.mem_toFinset.mpr hdrop_mem

lemma isChain_append_singleton {G : SimpleGraph V} {l : List V} (hl : l ≠ [])
    (hchain : l.IsChain (fun a b ↦ G.Adj a b)) {w : V} (hadj : G.Adj (l.getLast hl) w) :
    (l ++ [w]).IsChain (fun a b ↦ G.Adj a b) := by
  refine List.IsChain.append hchain (List.isChain_singleton w) ?_
  intro x hx y hy
  rw [List.getLast?_eq_some_getLast hl, Option.mem_def, Option.some.injEq] at hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  subst hx hy
  exact hadj

lemma exists_isCycle_drop_of_adj_getLast {G : SimpleGraph V} {l : List V} (hl : l ≠ [])
    (hchain : l.IsChain (fun a b ↦ G.Adj a b)) (hnodup : l.Nodup)
    {i : ℕ} (hi : i < l.length) (hlen : 3 ≤ l.length - i) (hadj : G.Adj (l.getLast hl) l[i]) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = l.length - i := by
  let l' := l.drop i
  have hl'_len : l'.length = l.length - i := List.length_drop
  have hl' : l' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hchain' : l'.IsChain (fun a b ↦ G.Adj a b) := hchain.drop i
  have hnodup' : l'.Nodup := hnodup.drop
  have hhead' : l'.head hl' = l[i] := List.head_drop hl'
  have hlast' : l'.getLast hl' = l.getLast hl := List.getLast_drop hl'
  have hadj' : G.Adj (l'.head hl') (l'.getLast hl') := by
    rw [hhead', hlast']
    exact hadj.symm
  obtain ⟨c, hc, hclen, _⟩ := exists_isCycle_of_isChain_nodup hl' hchain' hnodup' (by omega) hadj'
  exact ⟨l'.head hl', c, hc, by omega⟩

open scoped Classical in
/-- **Pósa's Rotation-Extension Closure Lemma**:
If `G ≠ ⊥` has circumference at most `t` (`1 ≤ t`), then there exist finite sets `S ⊆ U` of
vertices such that `S.Nonempty`, `U.card ≤ 3 * S.card`, `U.card ≤ t + 1`, and every vertex in `S`
has positive degree in `G` and all its `G`-neighbors in `U`. -/
lemma exists_posa_closure [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hne : G ≠ ⊥)
    {t : ℕ} (ht : 1 ≤ t) (hcirc : ∀ (u : V) (c : G.Walk u u), c.IsCycle → c.length ≤ t) :
    ∃ (S U : Finset V),
      S.Nonempty ∧
      S ⊆ U ∧
      U.card ≤ 3 * S.card ∧
      U.card ≤ t + 1 ∧
      ∀ x ∈ S, 0 < G.degree x ∧ ∀ y, G.Adj x y → y ∈ U := by
  have hex : ∃ u' v', G.Adj u' v' := by
    by_contra! h
    apply hne
    ext u v
    simp [h u v]
  rcases hex with ⟨u', v', hadj'⟩
  have : Nonempty V := ⟨u'⟩
  obtain ⟨u₀, v₀, p₀, hp₀, hmax_p₀⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  let l₀ := p₀.support
  have hl₀ : l₀ ≠ [] := p₀.support_ne_nil
  have hl₀_nodup : l₀.Nodup := hp₀.support_nodup
  have hl₀_chain : l₀.IsChain (fun a b ↦ G.Adj a b) := Walk.isChain_adj_support p₀
  have hl₀_len : 2 ≤ l₀.length := by
    have hp' : (Walk.cons hadj' Walk.nil).IsPath :=
      Walk.IsPath.cons (by simp) (by simp [hadj'.ne])
    have hle := hmax_p₀ u' v' (Walk.cons hadj' Walk.nil) hp'
    have hlen_supp : l₀.length = p₀.length + 1 := Walk.length_support p₀
    simp only [Walk.length_cons, Walk.length_nil] at hle
    omega
  have hmax_l₀ : ∀ l : List V, l.IsChain (fun a b ↦ G.Adj a b) → l.Nodup → l.length ≤ l₀.length := by
    intro l hch hnd
    by_cases hl : l = []
    · subst hl; simp
    · have hpath := isPath_walkOfChain hl hch hnd
      have hplen := length_walkOfChain hl hch
      have hle := hmax_p₀ _ _ _ hpath
      have hlen_supp : l₀.length = p₀.length + 1 := Walk.length_support p₀
      omega
  let m₀ := l₀.length - (t + 1)
  let W₀ := (l₀.drop m₀).toFinset
  have hW₀_card : W₀.card ≤ t + 1 := by
    have h1 : W₀.card ≤ (l₀.drop m₀).length := List.toFinset_card_le (l₀.drop m₀)
    rw [List.length_drop] at h1
    omega
  let Valid (S : Finset V) (v : V) (l : List V) : Prop :=
    ∃ hl : l ≠ [],
      l.IsChain (fun a b ↦ G.Adj a b) ∧
      l.Nodup ∧
      l.toFinset = l₀.toFinset ∧
      l.getLast hl = v ∧
      l.take m₀ = l₀.take m₀ ∧
      ∀ e : Sym2 V, IsConsecPair l e →
        IsConsecPair l₀ e ∨ ∀ z ∈ e, z ∈ S ∪ chainNeighbors l₀ S
  have hadj_prop : ∀ {S : Finset V} {v : V} {l : List V}, Valid S v l →
      0 < G.degree v ∧
      ∀ w, G.Adj v w →
        ∃ i : ℕ, ∃ hi : i + 1 < l.length, l[i] = w ∧ m₀ ≤ i ∧ w ∈ W₀ := by
    intro S v l ⟨hl, hch, hnd, hfin, hlast, htake, _⟩
    have hlen_eq : l.length = l₀.length := by
      rw [← List.toFinset_card_of_nodup hnd, hfin, List.toFinset_card_of_nodup hl₀_nodup]
    refine ⟨?_, ?_⟩
    · rw [degree_pos_iff_exists_adj]
      have hch_get := List.isChain_iff_getElem.mp hch (l.length - 2) (by omega)
      have hlast_eq : l[l.length - 2 + 1]'(by omega) = v := by
        rw [← hlast, List.getLast_eq_getElem]
        congr 1
        omega
      rw [hlast_eq] at hch_get
      exact ⟨l[l.length - 2]'(by omega), hch_get.symm⟩
    · intro w hadj
      have hw_mem : w ∈ l := by
        by_contra hnot
        have hch' : (l ++ [w]).IsChain (fun a b ↦ G.Adj a b) := by
          apply isChain_append_singleton hl hch
          rwa [hlast]
        have hnd' : (l ++ [w]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton w, fun x hx y hy hxy ↦ ?_⟩
          simp only [List.mem_singleton] at hy
          subst hy hxy
          exact hnot hx
        have hle := hmax_l₀ (l ++ [w]) hch' hnd'
        simp [hlen_eq] at hle
      let i := l.idxOf w
      have hi_lt : i < l.length := List.idxOf_lt_length_of_mem hw_mem
      have hli : l[i] = w := List.getElem_idxOf hi_lt
      have hi_ne : i ≠ l.length - 1 := by
        intro heq
        have hw_eq : w = v := by
          rw [← hli, ← hlast, List.getLast_eq_getElem]
          congr 1
        subst hw_eq
        exact G.loopless.irrefl w hadj
      have hm₀_le : m₀ ≤ i := by
        by_cases hi2 : i = l.length - 2
        · omega
        · have h3 : 3 ≤ l.length - i := by omega
          have hadj_i : G.Adj (l.getLast hl) l[i] := by rwa [hlast, hli]
          obtain ⟨u_c, c, hc, hclen⟩ := exists_isCycle_drop_of_adj_getLast hl hch hnd hi_lt h3 hadj_i
          have hle_t := hcirc u_c c hc
          omega
      have hw_W₀ : w ∈ W₀ := by
        rw [← hli]
        exact mem_drop_toFinset_of_take_eq hnd hfin m₀ i hm₀_le hi_lt htake
      exact ⟨i, by omega, hli, hm₀_le, hw_W₀⟩
  suffices ∀ k (S : Finset V), l₀.length - S.card = k →
      S.Nonempty → S ⊆ W₀ → (∀ v ∈ S, ∃ l, Valid S v l) →
      ∃ (S' U : Finset V),
        S'.Nonempty ∧ S' ⊆ U ∧ U.card ≤ 3 * S'.card ∧ U.card ≤ t + 1 ∧
        ∀ x ∈ S', 0 < G.degree x ∧ ∀ y, G.Adj x y → y ∈ U by
    let S₀ : Finset V := {l₀.getLast hl₀}
    have hS₀_sub : S₀ ⊆ W₀ := by
      intro x hx
      simp only [S₀, Finset.mem_singleton] at hx
      subst hx
      rw [List.getLast_eq_getElem]
      exact mem_drop_toFinset_of_take_eq hl₀_nodup rfl m₀ (l₀.length - 1) (by omega) (by omega) rfl
    have hS₀_val : ∀ v ∈ S₀, ∃ l, Valid S₀ v l := by
      intro v hv
      simp only [S₀, Finset.mem_singleton] at hv
      subst hv
      exact ⟨l₀, hl₀, hl₀_chain, hl₀_nodup, rfl, rfl, rfl, fun e he ↦ Or.inl he⟩
    exact this _ S₀ rfl (Finset.singleton_nonempty _) hS₀_sub hS₀_val
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hk hS_ne hS_sub hS_val
    by_cases hclosed : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ S ∪ chainNeighbors l₀ S
    · let U := (S ∪ chainNeighbors l₀ S) ∩ W₀
      refine ⟨S, U, hS_ne, ?_, ?_, ?_, ?_⟩
      · intro x hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, hS_sub hx⟩
      · have hsub1 : U ⊆ S ∪ chainNeighbors l₀ S := Finset.inter_subset_left
        have h1 : U.card ≤ (S ∪ chainNeighbors l₀ S).card := Finset.card_le_card hsub1
        have h2 : (S ∪ chainNeighbors l₀ S).card ≤ S.card + (chainNeighbors l₀ S).card :=
          Finset.card_union_le _ _
        have h3 := card_chainNeighbors_le l₀ S
        omega
      · exact (Finset.card_le_card Finset.inter_subset_right).trans hW₀_card
      · intro x hx
        obtain ⟨l, hl_val⟩ := hS_val x hx
        obtain ⟨hdeg, hneis⟩ := hadj_prop hl_val
        refine ⟨hdeg, fun y hadj ↦ ?_⟩
        obtain ⟨_, _, _, _, hy_W₀⟩ := hneis y hadj
        exact Finset.mem_inter.mpr ⟨hclosed x hx y hadj, hy_W₀⟩
    · push Not at hclosed
      rcases hclosed with ⟨v, hv_S, w, hadj, hw_not⟩
      obtain ⟨l, hl_val⟩ := hS_val v hv_S
      obtain ⟨_, hneis⟩ := hadj_prop hl_val
      obtain ⟨i, hi_lt, hli, hm₀_le, _⟩ := hneis w hadj
      rcases hl_val with ⟨hl, hch, hnd, hfin, hlast, htake, hconsec⟩
      have hlen_eq : l.length = l₀.length := by
        rw [← List.toFinset_card_of_nodup hnd, hfin, List.toFinset_card_of_nodup hl₀_nodup]
      have hpair : IsConsecPair l s(l[i], l[i + 1]) := ⟨i, hi_lt, rfl⟩
      have hpair_l₀ : IsConsecPair l₀ s(w, l[i + 1]) := by
        rw [← hli]
        rcases hconsec _ hpair with h1 | h2
        · exact h1
        · exfalso
          apply hw_not
          rw [← hli]
          exact h2 l[i] (Sym2.mem_mk_left _ _)
      have hnext_not_S : l[i + 1] ∉ S := by
        intro hmem
        apply hw_not
        exact Finset.mem_union_right _ (mem_chainNeighbors_of_isConsecPair hl₀_nodup hmem hpair_l₀)
      let S' := insert l[i + 1] S
      have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hnext_not_S
      have hS'_sub : S' ⊆ W₀ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx_S
        · exact mem_drop_toFinset_of_take_eq hnd hfin m₀ (i + 1) (by omega) hi_lt htake
        · exact hS_sub hx_S
      have hW₀_le_len : S'.card ≤ l₀.length := by
        have hsub_l₀ : S' ⊆ l₀.toFinset :=
          hS'_sub.trans (by intro x hx; rw [List.mem_toFinset] at hx ⊢; exact List.mem_of_mem_drop hx)
        exact (Finset.card_le_card hsub_l₀).trans (List.toFinset_card_le l₀)
      have hw_in_S' : w ∈ S' ∪ chainNeighbors l₀ S' := by
        refine Finset.mem_union_right _ ?_
        exact mem_chainNeighbors_of_isConsecPair hl₀_nodup (Finset.mem_insert_self _ _) hpair_l₀
      have hmono_S' : S ∪ chainNeighbors l₀ S ⊆ S' ∪ chainNeighbors l₀ S' := by
        have hsub : S ⊆ S' := Finset.subset_insert _ _
        exact Finset.union_subset_union hsub (chainNeighbors_mono l₀ hsub)
      have hS'_val : ∀ u ∈ S', ∃ l', Valid S' u l' := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu_S
        · refine ⟨posaRotate l i, posaRotate_ne_nil hl i, ?_, nodup_posaRotate hnd i,
            (toFinset_posaRotate l i).trans hfin, getLast_posaRotate l hl i hi_lt, ?_, ?_⟩
          · apply isChain_posaRotate hl hch i hi_lt
            rwa [hlast, hli]
          · rw [take_posaRotate_of_le l i m₀ (by omega) (by omega), htake]
          · intro e he
            rcases isConsecPair_posaRotate hl i hi_lt he with he_l | rfl
            · rcases hconsec e he_l with he_l₀ | he_S
              · exact Or.inl he_l₀
              · exact Or.inr (fun z hz ↦ hmono_S' (he_S z hz))
            · right
              intro z hz
              rw [hli, hlast] at hz
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact hw_in_S'
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hv_S)
        · obtain ⟨l_u, hlu, hch_u, hnd_u, hfin_u, hlast_u, htake_u, hconsec_u⟩ := hS_val u hu_S
          refine ⟨l_u, hlu, hch_u, hnd_u, hfin_u, hlast_u, htake_u, fun e he ↦ ?_⟩
          rcases hconsec_u e he with he_l₀ | he_S
          · exact Or.inl he_l₀
          · exact Or.inr (fun z hz ↦ hmono_S' (he_S z hz))
      exact ih (l₀.length - S'.card) (by omega) S' rfl (Finset.insert_nonempty _ _) hS'_sub hS'_val

open scoped Classical in
/-- **Sparse Graph Cycle Length Lemma (Lemma 4.3 of Conlon-Fox-Sudakov)**:
If `G` on `n` vertices with `m` edges satisfies
`(∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 2 ≤ Γ * U.card ^ 3` for all `U : Finset V`,
and `9 * Γ * n < m`, then `G` contains a simple cycle `c` of length `L` satisfying
`m ^ 2 ≤ 18 * Γ * n ^ 2 * L`. -/
lemma exists_isCycle_of_sparse [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Γ : ℕ}
    (hsparse : ∀ U : Finset V, (∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 2 ≤ Γ * U.card ^ 3)
    (hm : 9 * Γ * Fintype.card V < G.edgeFinset.card) :
    ∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧ G.edgeFinset.card ^ 2 ≤ 18 * Γ * (Fintype.card V) ^ 2 * c.length := by
  let n := Fintype.card V
  let m := G.edgeFinset.card
  have hn_pos : 0 < n := by
    by_contra h0
    have hcard0 : Fintype.card V = 0 := by omega
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
    have hm0 : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    rw [hm0, Finset.card_empty] at hm
    omega
  let d := (m - 1) / n
  have hdn_lt : d * n < m := by
    have hpos : 0 < m := by omega
    have hdiv : d * n ≤ m - 1 := Nat.div_mul_le_self (m - 1) n
    omega
  have hm_le_dn : m ≤ (d + 1) * n := by
    have hpos : 0 < m := by omega
    have hlt : m - 1 < d * n + n := Nat.lt_div_mul_add hn_pos (a := m - 1)
    calc m ≤ (m - 1) + 1 := by omega
      _ ≤ d * n + n := hlt
      _ = (d + 1) * n := by ring
  obtain ⟨H, hHG, hHne, hHdeg⟩ :=
    exists_le_and_forall_degree_gt_of_mul_card_lt (S := Finset.univ)
      (fun v _ ↦ Finset.mem_univ v) (by simpa [n, m] using hdn_lt)
  by_contra! hno_cycle
  let t := m ^ 2 / (18 * Γ * n ^ 2)
  have hΓ_pos : 0 < Γ := by
    by_contra hΓ0
    have hΓ_eq : Γ = 0 := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < G.edgeFinset.card)
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := mem_edgeFinset.mp he
      have hspec := hsparse {a, b}
      rw [hΓ_eq, zero_mul] at hspec
      have hsum0 : ∑ x ∈ ({a, b} : Finset V), (G.neighborFinset x ∩ {a, b}).card = 0 := by
        nlinarith
      rw [Finset.sum_eq_zero_iff] at hsum0
      have ha : a ∈ ({a, b} : Finset V) := by simp
      have hcard0 := hsum0 a ha
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hcard0
      exact hcard0 b (by simp [hadj])
  have ht2 : 2 ≤ t := by
    dsimp [t]
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have h1 : 9 * Γ * n < m := hm
    calc 2 * (18 * Γ * n ^ 2)
      _ = 36 * (1 * Γ) * n ^ 2 := by ring
      _ ≤ 81 * (Γ * Γ) * n ^ 2 := by gcongr <;> omega
      _ = (9 * Γ * n) ^ 2 := by ring
      _ ≤ m ^ 2 := Nat.pow_le_pow_left (le_of_lt h1) 2
  have ht_pos : 1 ≤ t := by omega
  have hcirc : ∀ (u : V) (c : H.Walk u u), c.IsCycle → c.length ≤ t := by
    intro u c hc
    have hlt := hno_cycle u (c.mapLe hHG) (hc.mapLe hHG)
    rw [Walk.length_mapLe] at hlt
    dsimp [t]
    rw [Nat.le_div_iff_mul_le (by positivity)]
    dsimp [n, m]
    linarith
  obtain ⟨S, U, hS_ne, hSU, hU_le_3S, hU_le_t, hS_prop⟩ := exists_posa_closure hHne ht_pos hcirc
  have hS_pos : 0 < S.card := Finset.Nonempty.card_pos hS_ne
  have hU_pos : 0 < U.card := Nat.lt_of_lt_of_le hS_pos (Finset.card_le_card hSU)
  have hsum_ge : S.card * (d + 1) ≤ ∑ x ∈ U, (G.neighborFinset x ∩ U).card := by
    have h1 : ∑ _x ∈ S, (d + 1) ≤ ∑ x ∈ S, (G.neighborFinset x ∩ U).card := by
      refine Finset.sum_le_sum (fun x hx ↦ ?_)
      obtain ⟨hx_pos, hx_sub⟩ := hS_prop x hx
      have hx_deg : d + 1 ≤ H.degree x := hHdeg x hx_pos
      have hsub_neis : H.neighborFinset x ⊆ G.neighborFinset x ∩ U := by
        intro y hy
        rw [mem_neighborFinset] at hy
        rw [Finset.mem_inter, mem_neighborFinset]
        exact ⟨hHG hy, hx_sub y hy⟩
      rw [← card_neighborFinset_eq_degree] at hx_deg
      exact hx_deg.trans (Finset.card_le_card hsub_neis)
    have h2 : ∑ x ∈ S, (G.neighborFinset x ∩ U).card ≤ ∑ x ∈ U, (G.neighborFinset x ∩ U).card :=
      Finset.sum_le_sum_of_subset hSU
    simpa using h1.trans h2
  have hU_mul : U.card * (d + 1) ≤ 3 * ∑ x ∈ U, (G.neighborFinset x ∩ U).card := by
    calc U.card * (d + 1)
      _ ≤ (3 * S.card) * (d + 1) := Nat.mul_le_mul_right (d + 1) hU_le_3S
      _ = 3 * (S.card * (d + 1)) := by ring
      _ ≤ 3 * ∑ x ∈ U, (G.neighborFinset x ∩ U).card := Nat.mul_le_mul_left 3 hsum_ge
  have hsq : U.card ^ 2 * (d + 1) ^ 2 ≤ 9 * Γ * U.card ^ 3 := by
    calc U.card ^ 2 * (d + 1) ^ 2
      _ = (U.card * (d + 1)) ^ 2 := by ring
      _ ≤ (3 * ∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 2 := Nat.pow_le_pow_left hU_mul 2
      _ = 9 * (∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 2 := by ring
      _ ≤ 9 * (Γ * U.card ^ 3) := Nat.mul_le_mul_left 9 (hsparse U)
      _ = 9 * Γ * U.card ^ 3 := by ring
  have hd_sq : (d + 1) ^ 2 ≤ 9 * Γ * U.card := by
    have hsq' : U.card ^ 2 * (d + 1) ^ 2 ≤ U.card ^ 2 * (9 * Γ * U.card) := by
      calc U.card ^ 2 * (d + 1) ^ 2 ≤ 9 * Γ * U.card ^ 3 := hsq
      _ = U.card ^ 2 * (9 * Γ * U.card) := by ring
    exact Nat.le_of_mul_le_mul_left hsq' (by positivity)
  have hm_sq : m ^ 2 ≤ 9 * Γ * n ^ 2 * (t + 1) := by
    calc m ^ 2
      _ ≤ ((d + 1) * n) ^ 2 := Nat.pow_le_pow_left hm_le_dn 2
      _ = (d + 1) ^ 2 * n ^ 2 := by ring
      _ ≤ (9 * Γ * U.card) * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hd_sq
      _ ≤ (9 * Γ * (t + 1)) * n ^ 2 := by
        gcongr
      _ = 9 * Γ * n ^ 2 * (t + 1) := by ring
  have ht_mul : t * (18 * Γ * n ^ 2) ≤ m ^ 2 := Nat.div_mul_le_self (m ^ 2) (18 * Γ * n ^ 2)
  have hlt_t : 9 * Γ * n ^ 2 * (t + 1) < t * (18 * Γ * n ^ 2) := by
    calc 9 * Γ * n ^ 2 * (t + 1)
      _ < 9 * Γ * n ^ 2 * (2 * t) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = t * (18 * Γ * n ^ 2) := by ring
  omega

lemma div_lt_div_of_sq_le_mul {A m L : ℕ} (hL_pos : 0 < L) (hL_lt : L < m)
    (hsq : m ^ 2 ≤ A * L) :
    A / m + 1 ≤ A / (m - L) := by
  let q := A / m
  have hA_pos : 0 < A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    rw [hA0, zero_mul] at hsq
    have hm_pos : 0 < m := by omega
    nlinarith
  have hlt_mul : A < (q + 1) * m := by
    have h := Nat.lt_div_mul_add (a := A) (by omega : 0 < m)
    dsimp [q]
    linarith
  have hm_lt : m * A < (q + 1) * L * A := by
    calc m * A
      _ < m * ((q + 1) * m) := Nat.mul_lt_mul_of_pos_left hlt_mul (by omega)
      _ = (q + 1) * m ^ 2 := by ring
      _ ≤ (q + 1) * (A * L) := Nat.mul_le_mul_left (q + 1) hsq
      _ = (q + 1) * L * A := by ring
  have hm_le_qL : m ≤ (q + 1) * L := le_of_lt (Nat.lt_of_mul_lt_mul_right hm_lt)
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hqm : q * m ≤ A := Nat.div_mul_le_self A m
  have h1 : (q + 1) * m ≤ A + m := by linarith
  have h2 : (q + 1) * (m - L) + (q + 1) * L = (q + 1) * m := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  change (q + 1) * (m - L) ≤ A
  linarith

open scoped Classical in
/-- **Sparse Graph Decomposition Theorem (Corollary 4.4 `bcor` of Conlon-Fox-Sudakov)**:
If `G` on `n` vertices satisfies `(∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 2 ≤ Γ * U.card ^ 3`
for all `U : Finset V`, then `G` decomposes into at most `(18 * Γ + 1) * n` cycles and edges. -/
lemma exists_decomposition_of_sparse [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Γ : ℕ}
    (hsparse : ∀ U : Finset V, (∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 2 ≤ Γ * U.card ^ 3) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition G D ∧
      D.card ≤ (18 * Γ + 1) * Fintype.card V := by
  suffices ∀ m (G : SimpleGraph V), G.edgeFinset.card = m →
      (∀ U : Finset V, (∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 2 ≤ Γ * U.card ^ 3) →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        D.card ≤ 18 * Γ * Fintype.card V +
          (Fintype.card V - (18 * Γ * (Fintype.card V) ^ 2) / max m 1) by
    obtain ⟨D, hc, hd, hcard⟩ := this _ G rfl hsparse
    refine ⟨D, hc, hd, ?_⟩
    have hsub :
        Fintype.card V - (18 * Γ * (Fintype.card V) ^ 2) / max G.edgeFinset.card 1 ≤
          Fintype.card V := Nat.sub_le _ _
    linarith
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G hm hsparse
    let n := Fintype.card V
    by_cases hle : m ≤ 18 * Γ * n
    · obtain ⟨D, hc, hd, hcard⟩ := exists_decomposition_edges G
      refine ⟨D, hc, hd, ?_⟩
      rw [hm] at hcard
      change D.card ≤ 18 * Γ * n + (n - (18 * Γ * n ^ 2) / max m 1)
      linarith
    · have hgt : 18 * Γ * n < m := Nat.lt_of_not_ge hle
      have hm9 : 9 * Γ * n < G.edgeFinset.card := by
        rw [hm]
        linarith
      obtain ⟨u, c, hc_cyc, hc_len⟩ := exists_isCycle_of_sparse hsparse hm9
      let C := Subgraph.spanningCoe c.toSubgraph
      have hCG : C ≤ G := Subgraph.spanningCoe_le c.toSubgraph
      have hC_card : C.edgeFinset.card = c.length :=
        card_edgeFinset_spanningCoe_toSubgraph_of_isTrail hc_cyc.isTrail
      have hL_pos : 0 < c.length := by linarith [hc_cyc.three_le_length]
      have hsdiff_add := card_edgeFinset_sdiff_add_card_edgeFinset hCG
      rw [hm, hC_card] at hsdiff_add
      have hL_le_m : c.length ≤ m := by omega
      have hm' : (G \ C).edgeFinset.card = m - c.length := by
        convert Nat.eq_sub_of_add_eq hsdiff_add
      have hdiv_lt_n : (18 * Γ * n ^ 2) / m < n := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        calc 18 * Γ * n ^ 2 = (18 * Γ * n) * n := by ring
        _ < m * n := Nat.mul_lt_mul_of_pos_right hgt (by
          by_contra hn0
          have hcard0 : Fintype.card V = 0 := by omega
          have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
          have hm0 : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
          rw [hm0, Finset.card_empty] at hm
          omega)
        _ = n * m := by ring
      have hmax_m : max m 1 = m := Nat.max_eq_left (by omega)
      by_cases hL_eq : c.length = m
      · obtain ⟨D', hc', hd', hcard'⟩ := exists_decomposition_edges (G \ C)
        obtain ⟨D, hc, hd, hcard⟩ :=
          exists_decomposition_insert_sdiff c.toSubgraph (isCycleOrEdge_toSubgraph_of_isCycle hc_cyc)
            hc' hd'
        refine ⟨D, hc, hd, ?_⟩
        have hD'_zero : D'.card = 0 := by
          have hcard'_le : D'.card ≤ m - c.length := by
            refine hcard'.trans ?_
            convert hm'.le
          omega
        change D.card ≤ 18 * Γ * n + (n - (18 * Γ * n ^ 2) / max m 1)
        rw [hmax_m]
        omega
      · have hL_lt : c.length < m := by omega
        have hsparse' :
            ∀ U : Finset V, (∑ x ∈ U, ((G \ C).neighborFinset x ∩ U).card) ^ 2 ≤ Γ * U.card ^ 3 := by
          intro U
          have hsum_le :
              ∑ x ∈ U, ((G \ C).neighborFinset x ∩ U).card ≤
                ∑ x ∈ U, (G.neighborFinset x ∩ U).card := by
            refine Finset.sum_le_sum (fun x _ ↦ Finset.card_le_card (fun y hy ↦ ?_))
            rw [Finset.mem_inter, mem_neighborFinset] at hy ⊢
            exact ⟨(sdiff_le : G \ C ≤ G) hy.1, hy.2⟩
          exact (Nat.pow_le_pow_left hsum_le 2).trans (hsparse U)
        obtain ⟨D', hc', hd', hcard'⟩ :=
          ih (m - c.length) (by omega) (G \ C) (by convert hm') (by convert hsparse')
        obtain ⟨D, hc, hd, hcard⟩ :=
          exists_decomposition_insert_sdiff c.toSubgraph (isCycleOrEdge_toSubgraph_of_isCycle hc_cyc)
            hc' hd'
        refine ⟨D, hc, hd, ?_⟩
        change D.card ≤ 18 * Γ * n + (n - (18 * Γ * n ^ 2) / max m 1)
        change D'.card ≤ 18 * Γ * n + (n - (18 * Γ * n ^ 2) / max (m - c.length) 1) at hcard'
        rw [hmax_m]
        have hmax_sub : max (m - c.length) 1 = m - c.length := Nat.max_eq_left (by omega)
        rw [hmax_sub] at hcard'
        rw [hm] at hc_len
        have hstep : (18 * Γ * n ^ 2) / m + 1 ≤ (18 * Γ * n ^ 2) / (m - c.length) :=
          div_lt_div_of_sq_le_mul hL_pos hL_lt hc_len
        omega

open scoped Classical in
/-- Exponent `5/3` version of `exists_isCycle_of_sparse`: if every subset `U` satisfies
`(∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 3 ≤ Γ * U.card ^ 5` and `108 * Γ * n < m`, then `G`
contains a simple cycle `c` of length `L` with `m ^ 3 ≤ 108 * Γ * n ^ 3 * L ^ 2`. -/
lemma exists_isCycle_of_sparse_five_thirds [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Γ : ℕ}
    (hsparse : ∀ U : Finset V, (∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 3 ≤ Γ * U.card ^ 5)
    (hm : 108 * Γ * Fintype.card V < G.edgeFinset.card) :
    ∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧ G.edgeFinset.card ^ 3 ≤ 108 * Γ * (Fintype.card V) ^ 3 * c.length ^ 2 := by
  let n := Fintype.card V
  let m := G.edgeFinset.card
  have hn_pos : 0 < n := by
    by_contra h0
    have hcard0 : Fintype.card V = 0 := by omega
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
    have hm0 : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    rw [hm0, Finset.card_empty] at hm
    omega
  let d := (m - 1) / n
  have hdn_lt : d * n < m := by
    have hpos : 0 < m := by omega
    have hdiv : d * n ≤ m - 1 := Nat.div_mul_le_self (m - 1) n
    omega
  have hm_le_dn : m ≤ (d + 1) * n := by
    have hpos : 0 < m := by omega
    have hlt : m - 1 < d * n + n := Nat.lt_div_mul_add hn_pos (a := m - 1)
    calc m ≤ (m - 1) + 1 := by omega
      _ ≤ d * n + n := hlt
      _ = (d + 1) * n := by ring
  obtain ⟨H, hHG, hHne, hHdeg⟩ :=
    exists_le_and_forall_degree_gt_of_mul_card_lt (S := Finset.univ)
      (fun v _ ↦ Finset.mem_univ v) (by simpa [n, m] using hdn_lt)
  by_contra! hno_cycle
  let t := Nat.sqrt (m ^ 3 / (108 * Γ * n ^ 3))
  have hΓ_pos : 0 < Γ := by
    by_contra hΓ0
    have hΓ_eq : Γ = 0 := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < G.edgeFinset.card)
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := mem_edgeFinset.mp he
      have hspec := hsparse {a, b}
      rw [hΓ_eq, zero_mul] at hspec
      have hsum0 : ∑ x ∈ ({a, b} : Finset V), (G.neighborFinset x ∩ {a, b}).card = 0 := by
        have hpow : (∑ x ∈ ({a, b} : Finset V), (G.neighborFinset x ∩ {a, b}).card) ^ 3 ≤ 0 ^ 3 :=
          hspec
        exact Nat.le_zero.mp ((Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp hpow)
      rw [Finset.sum_eq_zero_iff] at hsum0
      have ha : a ∈ ({a, b} : Finset V) := by simp
      have hcard0 := hsum0 a ha
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hcard0
      exact hcard0 b (by simp [hadj])
  have ht2 : 2 ≤ t := by
    dsimp [t]
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by positivity)]
    have h1 : 108 * Γ * n < m := hm
    calc 2 * 2 * (108 * Γ * n ^ 3)
      _ = 4 * 108 * (1 * 1 * Γ) * n ^ 3 := by ring
      _ ≤ 108 * 108 * (108 * Γ * Γ * Γ) * n ^ 3 := by gcongr <;> omega
      _ = (108 * Γ * n) ^ 3 := by ring
      _ ≤ m ^ 3 := Nat.pow_le_pow_left (le_of_lt h1) 3
  have ht_pos : 1 ≤ t := by omega
  have hcirc : ∀ (u : V) (c : H.Walk u u), c.IsCycle → c.length ≤ t := by
    intro u c hc
    have hlt := hno_cycle u (c.mapLe hHG) (hc.mapLe hHG)
    rw [Walk.length_mapLe] at hlt
    dsimp [t]
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by positivity)]
    dsimp [n, m]
    linarith
  obtain ⟨S, U, hS_ne, hSU, hU_le_3S, hU_le_t, hS_prop⟩ := exists_posa_closure hHne ht_pos hcirc
  have hS_pos : 0 < S.card := Finset.Nonempty.card_pos hS_ne
  have hU_pos : 0 < U.card := Nat.lt_of_lt_of_le hS_pos (Finset.card_le_card hSU)
  have hsum_ge : S.card * (d + 1) ≤ ∑ x ∈ U, (G.neighborFinset x ∩ U).card := by
    have h1 : ∑ _x ∈ S, (d + 1) ≤ ∑ x ∈ S, (G.neighborFinset x ∩ U).card := by
      refine Finset.sum_le_sum (fun x hx ↦ ?_)
      obtain ⟨hx_pos, hx_sub⟩ := hS_prop x hx
      have hx_deg : d + 1 ≤ H.degree x := hHdeg x hx_pos
      have hsub_neis : H.neighborFinset x ⊆ G.neighborFinset x ∩ U := by
        intro y hy
        rw [mem_neighborFinset] at hy
        rw [Finset.mem_inter, mem_neighborFinset]
        exact ⟨hHG hy, hx_sub y hy⟩
      rw [← card_neighborFinset_eq_degree] at hx_deg
      exact hx_deg.trans (Finset.card_le_card hsub_neis)
    have h2 : ∑ x ∈ S, (G.neighborFinset x ∩ U).card ≤ ∑ x ∈ U, (G.neighborFinset x ∩ U).card :=
      Finset.sum_le_sum_of_subset hSU
    simpa using h1.trans h2
  have hU_mul : U.card * (d + 1) ≤ 3 * ∑ x ∈ U, (G.neighborFinset x ∩ U).card := by
    calc U.card * (d + 1)
      _ ≤ (3 * S.card) * (d + 1) := Nat.mul_le_mul_right (d + 1) hU_le_3S
      _ = 3 * (S.card * (d + 1)) := by ring
      _ ≤ 3 * ∑ x ∈ U, (G.neighborFinset x ∩ U).card := Nat.mul_le_mul_left 3 hsum_ge
  have hcube : U.card ^ 3 * (d + 1) ^ 3 ≤ U.card ^ 3 * (27 * Γ * U.card ^ 2) := by
    calc U.card ^ 3 * (d + 1) ^ 3
      _ = (U.card * (d + 1)) ^ 3 := by ring
      _ ≤ (3 * ∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 3 := Nat.pow_le_pow_left hU_mul 3
      _ = 27 * (∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 3 := by ring
      _ ≤ 27 * (Γ * U.card ^ 5) := Nat.mul_le_mul_left 27 (hsparse U)
      _ = U.card ^ 3 * (27 * Γ * U.card ^ 2) := by ring
  have hd_cube : (d + 1) ^ 3 ≤ 27 * Γ * U.card ^ 2 :=
    Nat.le_of_mul_le_mul_left hcube (by positivity)
  have hm_cube : m ^ 3 ≤ 27 * Γ * n ^ 3 * (t + 1) ^ 2 := by
    calc m ^ 3
      _ ≤ ((d + 1) * n) ^ 3 := Nat.pow_le_pow_left hm_le_dn 3
      _ = (d + 1) ^ 3 * n ^ 3 := by ring
      _ ≤ (27 * Γ * U.card ^ 2) * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) hd_cube
      _ ≤ (27 * Γ * (t + 1) ^ 2) * n ^ 3 := by gcongr
      _ = 27 * Γ * n ^ 3 * (t + 1) ^ 2 := by ring
  have ht_sq : t ^ 2 ≤ m ^ 3 / (108 * Γ * n ^ 3) := by
    dsimp [t]
    rw [sq]
    exact Nat.sqrt_le _
  have ht_mul : t ^ 2 * (108 * Γ * n ^ 3) ≤ m ^ 3 :=
    (Nat.le_div_iff_mul_le (by positivity)).mp ht_sq
  have hlt_t : 27 * Γ * n ^ 3 * (t + 1) ^ 2 < t ^ 2 * (108 * Γ * n ^ 3) := by
    have ht_ineq : (t + 1) ^ 2 < 4 * t ^ 2 := by nlinarith
    calc 27 * Γ * n ^ 3 * (t + 1) ^ 2
      _ < 27 * Γ * n ^ 3 * (4 * t ^ 2) :=
        Nat.mul_lt_mul_of_pos_left ht_ineq (by positivity)
      _ = t ^ 2 * (108 * Γ * n ^ 3) := by ring
  omega

lemma sqrt_div_lt_sqrt_div_of_cube_le_mul_sq {A m L : ℕ} (hL_pos : 0 < L) (hL_lt : L < m)
    (hcube : m ^ 3 ≤ A * L ^ 2) :
    Nat.sqrt (4 * A / m) + 1 ≤ Nat.sqrt (4 * A / (m - L)) := by
  let q := Nat.sqrt (4 * A / m)
  have hA_pos : 0 < A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    rw [hA0, zero_mul] at hcube
    have hm_pos : 0 < m := by omega
    have : 0 < m ^ 3 := by positivity
    omega
  have hq_le : q ^ 2 * m ≤ 4 * A := by
    apply (Nat.le_div_iff_mul_le (by omega)).mp
    dsimp [q]
    rw [sq]
    exact Nat.sqrt_le _
  have hq_lt : 4 * A < (q + 1) ^ 2 * m := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mp
    dsimp [q]
    rw [sq]
    exact Nat.lt_succ_sqrt _
  have hA_sq : A * ((2 * q + 1) * m) ^ 2 ≤ A * ((q + 1) ^ 2 * L) ^ 2 := by
    have h2q : (2 * q + 1) ^ 2 ≤ 4 * (q + 1) ^ 2 := by nlinarith
    calc A * ((2 * q + 1) * m) ^ 2
      _ = (2 * q + 1) ^ 2 * (A * m ^ 2) := by ring
      _ ≤ 4 * (q + 1) ^ 2 * (A * m ^ 2) := Nat.mul_le_mul_right _ h2q
      _ = (q + 1) ^ 2 * (4 * A) * m ^ 2 := by ring
      _ ≤ (q + 1) ^ 2 * ((q + 1) ^ 2 * m) * m ^ 2 := by
        gcongr
      _ = (q + 1) ^ 4 * m ^ 3 := by ring
      _ ≤ (q + 1) ^ 4 * (A * L ^ 2) := Nat.mul_le_mul_left _ hcube
      _ = A * ((q + 1) ^ 2 * L) ^ 2 := by ring
  have hsq_le : ((2 * q + 1) * m) ^ 2 ≤ ((q + 1) ^ 2 * L) ^ 2 :=
    Nat.le_of_mul_le_mul_left hA_sq hA_pos
  have hlin_le : (2 * q + 1) * m ≤ (q + 1) ^ 2 * L :=
    (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq_le
  rw [Nat.le_sqrt, ← sq, Nat.le_div_iff_mul_le (by omega)]
  have hsplit : (q + 1) ^ 2 * (m - L) + (q + 1) ^ 2 * L = q ^ 2 * m + (2 * q + 1) * m := by
    calc (q + 1) ^ 2 * (m - L) + (q + 1) ^ 2 * L
      _ = (q + 1) ^ 2 * (m - L + L) := by ring
      _ = (q + 1) ^ 2 * m := by rw [Nat.sub_add_cancel (by omega)]
      _ = q ^ 2 * m + (2 * q + 1) * m := by ring
  change (q + 1) ^ 2 * (m - L) ≤ 4 * A
  linarith

open scoped Classical in
/-- Exponent `5/3` version of `exists_decomposition_of_sparse`:
If `G` on `n` vertices satisfies `(∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 3 ≤ Γ * U.card ^ 5`
for all `U : Finset V`, then `G` decomposes into at most `(432 * Γ + 1) * n` cycles and edges. -/
lemma exists_decomposition_of_sparse_five_thirds [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {Γ : ℕ}
    (hsparse : ∀ U : Finset V, (∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 3 ≤ Γ * U.card ^ 5) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition G D ∧
      D.card ≤ (432 * Γ + 1) * Fintype.card V := by
  suffices ∀ m (G : SimpleGraph V), G.edgeFinset.card = m →
      (∀ U : Finset V, (∑ x ∈ U, (G.neighborFinset x ∩ U).card) ^ 3 ≤ Γ * U.card ^ 5) →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        D.card ≤ 432 * Γ * Fintype.card V +
          (Fintype.card V - Nat.sqrt ((4 * (108 * Γ * (Fintype.card V) ^ 3)) / max m 1)) by
    obtain ⟨D, hc, hd, hcard⟩ := this _ G rfl hsparse
    refine ⟨D, hc, hd, ?_⟩
    have hsub :
        Fintype.card V -
          Nat.sqrt ((4 * (108 * Γ * (Fintype.card V) ^ 3)) / max G.edgeFinset.card 1) ≤
          Fintype.card V := Nat.sub_le _ _
    linarith
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G hm hsparse
    let n := Fintype.card V
    by_cases hle : m ≤ 432 * Γ * n
    · obtain ⟨D, hc, hd, hcard⟩ := exists_decomposition_edges G
      refine ⟨D, hc, hd, ?_⟩
      rw [hm] at hcard
      change D.card ≤ 432 * Γ * n + (n - Nat.sqrt ((4 * (108 * Γ * n ^ 3)) / max m 1))
      linarith
    · have hgt : 432 * Γ * n < m := Nat.lt_of_not_ge hle
      have hm108 : 108 * Γ * n < G.edgeFinset.card := by
        rw [hm]
        linarith
      obtain ⟨u, c, hc_cyc, hc_len⟩ := exists_isCycle_of_sparse_five_thirds hsparse hm108
      let C := Subgraph.spanningCoe c.toSubgraph
      have hCG : C ≤ G := Subgraph.spanningCoe_le c.toSubgraph
      have hC_card : C.edgeFinset.card = c.length :=
        card_edgeFinset_spanningCoe_toSubgraph_of_isTrail hc_cyc.isTrail
      have hL_pos : 0 < c.length := by linarith [hc_cyc.three_le_length]
      have hsdiff_add := card_edgeFinset_sdiff_add_card_edgeFinset hCG
      rw [hm, hC_card] at hsdiff_add
      have hL_le_m : c.length ≤ m := by omega
      have hm' : (G \ C).edgeFinset.card = m - c.length := by
        convert Nat.eq_sub_of_add_eq hsdiff_add
      have hn_pos : 0 < n := by
        by_contra hn0
        have hcard0 : Fintype.card V = 0 := by omega
        have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
        have hm0 : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
        rw [hm0, Finset.card_empty] at hm
        omega
      have hsqrt_lt_n : Nat.sqrt ((4 * (108 * Γ * n ^ 3)) / m) < n := by
        rw [Nat.sqrt_lt', Nat.div_lt_iff_lt_mul (by omega)]
        calc 4 * (108 * Γ * n ^ 3) = (432 * Γ * n) * n ^ 2 := by ring
          _ < m * n ^ 2 := Nat.mul_lt_mul_of_pos_right hgt (by positivity)
          _ = n ^ 2 * m := by ring
      have hmax_m : max m 1 = m := Nat.max_eq_left (by omega)
      by_cases hL_eq : c.length = m
      · obtain ⟨D', hc', hd', hcard'⟩ := exists_decomposition_edges (G \ C)
        obtain ⟨D, hc, hd, hcard⟩ :=
          exists_decomposition_insert_sdiff c.toSubgraph (isCycleOrEdge_toSubgraph_of_isCycle hc_cyc)
            hc' hd'
        refine ⟨D, hc, hd, ?_⟩
        have hD'_zero : D'.card = 0 := by
          have hcard'_le : D'.card ≤ m - c.length := by
            refine hcard'.trans ?_
            convert hm'.le
          omega
        change D.card ≤ 432 * Γ * n + (n - Nat.sqrt ((4 * (108 * Γ * n ^ 3)) / max m 1))
        rw [hmax_m]
        omega
      · have hL_lt : c.length < m := by omega
        have hsparse' :
            ∀ U : Finset V, (∑ x ∈ U, ((G \ C).neighborFinset x ∩ U).card) ^ 3 ≤ Γ * U.card ^ 5 := by
          intro U
          have hsum_le :
              ∑ x ∈ U, ((G \ C).neighborFinset x ∩ U).card ≤
                ∑ x ∈ U, (G.neighborFinset x ∩ U).card := by
            refine Finset.sum_le_sum (fun x _ ↦ Finset.card_le_card (fun y hy ↦ ?_))
            rw [Finset.mem_inter, mem_neighborFinset] at hy ⊢
            exact ⟨(sdiff_le : G \ C ≤ G) hy.1, hy.2⟩
          exact (Nat.pow_le_pow_left hsum_le 3).trans (hsparse U)
        obtain ⟨D', hc', hd', hcard'⟩ :=
          ih (m - c.length) (by omega) (G \ C) (by convert hm') (by convert hsparse')
        obtain ⟨D, hc, hd, hcard⟩ :=
          exists_decomposition_insert_sdiff c.toSubgraph (isCycleOrEdge_toSubgraph_of_isCycle hc_cyc)
            hc' hd'
        refine ⟨D, hc, hd, ?_⟩
        change D.card ≤ 432 * Γ * n + (n - Nat.sqrt ((4 * (108 * Γ * n ^ 3)) / max m 1))
        change D'.card ≤ 432 * Γ * n +
          (n - Nat.sqrt ((4 * (108 * Γ * n ^ 3)) / max (m - c.length) 1)) at hcard'
        rw [hmax_m]
        have hmax_sub : max (m - c.length) 1 = m - c.length := Nat.max_eq_left (by omega)
        rw [hmax_sub] at hcard'
        rw [hm] at hc_len
        have hstep :
            Nat.sqrt ((4 * (108 * Γ * n ^ 3)) / m) + 1 ≤
              Nat.sqrt ((4 * (108 * Γ * n ^ 3)) / (m - c.length)) :=
          sqrt_div_lt_sqrt_div_of_cube_le_mul_sq hL_pos hL_lt hc_len
        omega

end Erdos184
