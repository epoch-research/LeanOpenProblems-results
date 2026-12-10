import FormalConjecturesUtil

/-! # A weighted Pósa rotation lemma -/

open SimpleGraph
open scoped Classical

namespace EG
namespace Posa

variable {V : Type*} {G : SimpleGraph V} {P : List V}

/-- The movable endpoint is at the head of the list. A rotation at `b` reverses
exactly the prefix preceding `b`. This also allows the harmless one-vertex reversal. -/
private inductive Reach (G : SimpleGraph V) (P : List V) : List V → Prop
  | start : Reach G P P
  | turn {p : List V} {b : V} {t : List V} (hp : p ≠ []) :
      Reach G P (p ++ b :: t) → G.Adj (p.head hp) b → Reach G P (p.reverse ++ b :: t)

private theorem reach_perm {q : List V} (h : Reach G P q) : q.Perm P := by
  induction h with
  | start => rfl
  | @turn p b t hp h hab ih => exact ((List.reverse_perm p).append_right _).trans ih

private theorem turn_chain {R : V → V → Prop} (sym : ∀ {a b}, R a b → R b a)
    {p : List V} {b : V} {t : List V} (hp : p ≠ [])
    (h : (p ++ b :: t).IsChain R) (hab : R (p.head hp) b) :
    (p.reverse ++ b :: t).IsChain R := by
  apply (List.isChain_reverse.mpr (h.left_of_append.imp fun _ _ hr => sym hr)).append
    h.right_of_append
  simpa [List.head?_eq_some_head hp] using hab

private theorem reach_chain {q : List V} (hP : P.IsChain G.Adj) (h : Reach G P q) :
    q.IsChain G.Adj := by
  induction h with
  | start => exact hP
  | turn hp h hab ih => exact turn_chain (R := G.Adj) (fun h => h.symm) hp ih hab

private theorem longest [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ P : List V, P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj ∧
      ∀ q : List V, q.Nodup → q.IsChain G.Adj → q.length ≤ P.length := by
  let A (n : ℕ) := ∃ q : List V, q.Nodup ∧ q.IsChain G.Adj ∧ q.length = n
  let x : V := Classical.arbitrary V
  have h₁ : A 1 := ⟨[x], by simp, .singleton _, rfl⟩
  have hb : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨P, hn, hc, he⟩ := Nat.findGreatest_spec hb h₁
  have hpos : 1 ≤ P.length := he ▸ Nat.le_findGreatest hb h₁
  refine ⟨P, fun e => by simp [e] at hpos, hn, hc, fun q hq cq => ?_⟩
  rw [he]
  exact Nat.le_findGreatest hq.length_le_card (show A q.length from ⟨q, hq, cq, rfl⟩)

/-- Include the original predecessor and successor of each endpoint. -/
private theorem small_hull (P : List V) (hn : P.Nodup) (S : Finset V) :
    ∃ H : Finset V, S ⊆ H ∧ H.card ≤ 3 * S.card ∧
      P.IsChain (fun a b => (a ∈ S → b ∈ H) ∧ (b ∈ S → a ∈ H)) := by
  let nxt (x : V) := P[P.idxOf x + 1]?.getD x
  let prv (x : V) := P[P.idxOf x - 1]?.getD x
  let H := S ∪ S.image nxt ∪ S.image prv
  refine ⟨H, fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx), ?_, ?_⟩
  · dsimp [H]
    have h₁ := Finset.card_union_le (S ∪ S.image nxt) (S.image prv)
    have h₂ := Finset.card_union_le S (S.image nxt)
    have h₃ := Finset.card_image_le (s := S) (f := nxt)
    have h₄ := Finset.card_image_le (s := S) (f := prv)
    omega
  · rw [List.isChain_iff_getElem]
    intro i hi
    constructor
    · intro h
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨_, h, ?_⟩
      simp [nxt, hn.idxOf_getElem, hi]
    · intro h
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨_, h, ?_⟩
      simp [prv, hn.idxOf_getElem, show i < P.length by omega]

private noncomputable def ends [Fintype V] (G : SimpleGraph V) (P : List V) : Finset V :=
  Finset.univ.filter fun v => ∃ q, Reach G P q ∧ v ∈ q.head?

private theorem mem_ends [Fintype V] {v : V} :
    v ∈ ends G P ↔ ∃ q, Reach G P q ∧ v ∈ q.head? := by simp [ends]

private theorem pivot_mem [Fintype V] {p : List V} {b : V} {t : List V} (hp : p ≠ [])
    (hq : Reach G P (p ++ b :: t)) (hab : G.Adj (p.head hp) b) :
    p.getLast hp ∈ ends G P := by
  apply mem_ends.mpr
  refine ⟨_, .turn hp hq hab, ?_⟩
  simp [List.getLast?_eq_some_getLast hp]

/-- On every rotated path, an edge incident to a reachable endpoint stays in
`H`: the new pivot edge replaces an edge incident to the *new* endpoint. -/
private theorem hull_chain [Fintype V] {H : Finset V} (hsub : ends G P ⊆ H)
    (hP : P.IsChain (fun a b => (a ∈ ends G P → b ∈ H) ∧ (b ∈ ends G P → a ∈ H)))
    {q : List V} (hr : Reach G P q) :
    q.IsChain (fun a b => (a ∈ ends G P → b ∈ H) ∧ (b ∈ ends G P → a ∈ H)) := by
  induction hr with
  | start => exact hP
  | @turn p b t hp hq hab ih =>
    apply turn_chain (fun h => h.symm) hp ih
    have hb := ih.rel_getLast_head_of_append hp (List.cons_ne_nil _ _)
    refine ⟨fun _ => hb.1 (pivot_mem hp hq hab), fun _ => hsub ?_⟩
    exact mem_ends.mpr ⟨_, hq, by simp [List.head?_eq_some_head hp]⟩

private theorem hull_neighbors [Fintype V] {H : Finset V} (hn : P.Nodup) (hc : P.IsChain G.Adj)
    (hmax : ∀ q : List V, q.Nodup → q.IsChain G.Adj → q.length ≤ P.length)
    (hsub : ends G P ⊆ H)
    (hP : P.IsChain (fun a b => (a ∈ ends G P → b ∈ H) ∧ (b ∈ ends G P → a ∈ H))) :
    ∀ v ∈ ends G P, G.neighborFinset v ⊆ H := by
  intro v hv b hb
  have hadj := (G.mem_neighborFinset v b).mp hb
  obtain ⟨q, hq, hvq⟩ := mem_ends.mp hv
  have hperm := reach_perm hq
  have cq := reach_chain hc hq
  have hbq : b ∈ q := by
    by_contra he
    have hbc : (b :: q).IsChain G.Adj := cq.cons (by
      intro x hx
      have : x = v := Option.some.inj (hx.symm.trans hvq)
      exact this ▸ hadj.symm)
    have hl := hmax (b :: q) (List.nodup_cons.mpr ⟨he, hperm.nodup_iff.mpr hn⟩) hbc
    simp [hperm.length_eq] at hl
  obtain ⟨p, t, rfl⟩ := List.append_of_mem hbq
  have hp : p ≠ [] := by
    rintro rfl
    have : b = v := by simpa using hvq
    exact hadj.ne this.symm
  have he : p.head hp = v := by simpa [List.head?_eq_some_head hp] using hvq
  have hr := pivot_mem hp hq (he ▸ hadj)
  exact ((hull_chain hsub hP hq).rel_getLast_head_of_append hp (List.cons_ne_nil _ _)).1 hr

/-- The path along a nontrivially reversed prefix and its pivot closes up with
one edge. Its length condition excludes the double traversal of a single edge. -/
private theorem pivot_cycle {p : List V} {b : V} {t : List V} (hp : p ≠ [])
    (hab : G.Adj (p.head hp) b) (hn : (p ++ b :: t).Nodup) (hc : (p ++ b :: t).IsChain G.Adj)
    (hl : 2 ≤ p.length) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ p.toFinset ⊆ c.support.toFinset := by
  let l := p ++ [b]
  have hne : l ≠ [] := by simp [l]
  have hn' : (l ++ t).Nodup := by simpa [l, List.append_assoc] using hn
  have hc' : (l ++ t).IsChain G.Adj := by simpa [l, List.append_assoc] using hc
  have close : G.Adj (l.getLast hne) (l.head hne) := by simpa [l, hp] using hab.symm
  let c := Walk.cons close (Walk.ofSupport l hne hc'.left_of_append)
  refine ⟨_, c, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa [c, Walk.isPath_def] using hn'.of_append_left
  · simpa [c, l] using hl
  · intro x hx
    have hxl : x ∈ l := List.mem_append_left _ (List.mem_toFinset.mp hx)
    simp [c, hxl]

/-- Take the largest prefix length ever reversed. All paths preserve the set
of vertices in this window. Either the window is trivial, or a rotation
attaining the largest length gives a simple cycle covering it. -/
private theorem ends_cover [Fintype V] (hne : P ≠ []) (hn : P.Nodup) (hc : P.IsChain G.Adj) :
    (∃ v, ends G P ⊆ {v}) ∨ (∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ends G P ⊆ c.support.toFinset) := by
  let A (n : ℕ) := n = 1 ∨ ∃ (p : List V) (b : V) (t : List V) (hp : p ≠ []),
    Reach G P (p ++ b :: t) ∧ G.Adj (p.head hp) b ∧ p.length = n
  let k := Nat.findGreatest A P.length
  have h₁ : A 1 := Or.inl rfl
  have hb : 1 ≤ P.length := List.length_pos_iff.mpr hne
  have hk : 1 ≤ k := Nat.le_findGreatest hb h₁
  have hbound {p : List V} {b : V} {t : List V} (hp : p ≠ [])
      (hr : Reach G P (p ++ b :: t)) (h : G.Adj (p.head hp) b) : p.length ≤ k := by
    have hl := (reach_perm hr).length_eq
    simp only [List.length_append, List.length_cons] at hl
    apply Nat.le_findGreatest (by omega : p.length ≤ P.length)
    exact Or.inr ⟨p, b, t, hp, hr, h, rfl⟩
  have win {q : List V} (hr : Reach G P q) : (q.take k).Perm (P.take k) := by
    induction hr with
    | start => rfl
    | @turn p b t hp hq hab ih =>
      have hle := hbound hp hq hab
      have hrle : p.reverse.length ≤ k := by simpa using hle
      refine .trans ?_ ih
      simp only [List.take_append, List.take_of_length_le hrle, List.take_of_length_le hle,
        List.length_reverse]
      exact (List.reverse_perm p).append_right _
  have hE : ends G P ⊆ (P.take k).toFinset := by
    intro v hv
    obtain ⟨q, hr, hhead⟩ := mem_ends.mp hv
    apply List.mem_toFinset.mpr ∘ (win hr).mem_iff.mp
    apply List.mem_of_mem_head?
    simpa [List.head?_take, show k ≠ 0 by omega] using hhead
  by_cases htriv : k = 1
  · left
    refine ⟨P.head hne, hE.trans ?_⟩
    rw [htriv]
    cases P with
    | nil => exact (hne rfl).elim
    | cons a s => simp
  · right
    obtain h | ⟨p, b, t, hp, hr, hab, he⟩ := (Nat.findGreatest_spec hb h₁ : A k)
    · exact (htriv h).elim
    have hl : 2 ≤ p.length := by omega
    obtain ⟨v, c, hcyc, hcover⟩ := pivot_cycle hp hab ((reach_perm hr).nodup_iff.mpr hn)
      (reach_chain hc hr) hl
    refine ⟨v, c, hcyc, hE.trans ?_⟩
    have eq := List.toFinset_eq_of_perm _ _ (win hr)
    have e : (p ++ b :: t).take k = p := by
      rw [← (show p.length = k from he), List.take_append_length]
    rw [← eq, e]
    exact hcover

end Posa

/-- If all cycles have weight less than one, a nonempty light set has its full
neighborhood inside a set of at most four times its cardinality. -/
theorem weighted_posa {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1)
    (light : ∀ (v : V) (p : G.Walk v v), p.IsCycle → (∑ x ∈ p.support.toFinset, w x) < 1) :
    ∃ S H : Finset V, S.Nonempty ∧ S ⊆ H ∧ H.card ≤ 4*S.card ∧
      (∀ v∈S, G.neighborFinset v ⊆ H) ∧ (∑ v ∈ S, w v) ≤ 2 := by
  obtain ⟨P, hne, hn, hc, hmax⟩ := Posa.longest G
  let S := Posa.ends G P
  obtain ⟨H, hsub, hcard, hchain⟩ := Posa.small_hull P hn S
  refine ⟨S, H, ⟨P.head hne, Posa.mem_ends.mpr ⟨_, .start, List.head_mem_head? hne⟩⟩,
    hsub, by omega, Posa.hull_neighbors hn hc hmax hsub hchain, ?_⟩
  have mono {T : Finset V} (h : S ⊆ T) : (∑ v ∈ S, w v) ≤ ∑ v ∈ T, w v :=
    Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ => (hw v).1)
  obtain ⟨v, hv⟩ | ⟨v, c, hcyc, hv⟩ := Posa.ends_cover hne hn hc
  · have h : (∑ x ∈ S, w x) ≤ w v := by simpa using mono hv
    linarith [(hw v).2]
  · linarith [mono hv, light v c hcyc]

end EG
