import Submission.Common

/-! Joining the rich links. A leg records just the private *interior* of an oriented
path. Fresh junctions and previous interiors are charged to an explicit finite budget. -/

namespace E571.RichLinks
open Finset SimpleGraph

variable {V : Type} {G : SimpleGraph V}

structure Leg (G : SimpleGraph V) (n : ℕ) (a b : V) (Z : Finset V) (l : List V) : Prop where
  len : l.length+1 = n
  nd : l.Nodup
  avoid : ∀ x ∈ l, x ∉ Z
  chain : (a :: (l ++ [b])).IsChain G.Adj

theorem reverse_chain {a b : V} {l : List V} (h : (a :: (l ++ [b])).IsChain G.Adj) :
    (b :: (l.reverse ++ [a])).IsChain G.Adj := by
  have hp := (List.isChain_reverse (R := G.Adj)).mpr (h.imp fun _ _ hx ↦ hx.symm)
  simpa using hp

theorem Leg.reverse {n : ℕ} {a b : V} {Z : Finset V} {l : List V} (p : Leg G n a b Z l) :
    Leg G n b a Z l.reverse :=
  ⟨by simpa using p.len, by simpa using p.nd, fun x hx ↦ p.avoid x (by simpa using hx),
    reverse_chain p.chain⟩

private theorem one_link [Fintype V] {j M : ℕ} (hj : 0 < j) {a b : V}
    (hr : Rich G j M a b) (Z : Finset V) (hZ : Z.card ≤ M) :
    ∃ l, Leg G j a b Z l := by
  classical
  obtain ⟨p,hp,he,havoid⟩ := hr.2.2 Z hZ
  obtain ⟨hl,hn,hc⟩ : PathOn G j p := (mem_filter.mp hp).2
  cases p with
  | nil => simp at hl
  | cons x t =>
    have hx : x = a := by simpa using he.1
    subst x
    cases t with
    | nil => simp at hl; omega
    | cons x t =>
      have he' : (x :: t).getLast? = some b := he.2
      have eq := List.dropLast_append_getLast? (l := x :: t) b he'
      refine ⟨(x :: t).dropLast, ⟨?_, ?_, havoid, ?_⟩⟩
      · have := congrArg List.length eq
        simp only [List.length_append, List.length_cons, List.length_nil] at this hl
        omega
      · apply List.Nodup.of_append_left (l₂ := [b]); rw [eq]; exact (List.nodup_cons.mp hn).2
      · rw [eq]; exact hc

/-- The far endpoint after `n` rich links, starting on the `Y` side. -/
def bin (R Y : Finset V) (n : ℕ) : Finset V := if n%2 = 0 then Y else R

private theorem step [Fintype V] {j M : ℕ} (hj : 0 < j) {R Y : Finset V}
    (hr : ∀ x ∈ R, ∀ y ∈ Y, Rich G j M x y) {n : ℕ} {a b : V}
    (ha : a ∈ bin R Y n) (hb : b ∈ bin R Y (n+1)) (Z : Finset V) (hZ : Z.card ≤ M) :
    ∃ l, Leg G j a b Z l := by
  by_cases h : n%2 = 0
  · have h' : (n+1)%2 ≠ 0 := by omega
    simp [bin, h, h'] at ha hb
    obtain ⟨l,hp⟩ := one_link hj (hr b hb a ha) Z hZ
    exact ⟨_,hp.reverse⟩
  · have h' : (n+1)%2 = 0 := by omega
    simp [bin,h,h'] at ha hb
    exact one_link hj (hr a ha b hb) Z hZ

/-- The `n` links can be chosen in order, including their private alternating junctions.
`C` is a collision budget independent of the multiplicity threshold `M`. -/
theorem long_leg [Fintype V] {j M C : ℕ} (hj : 0 < j) {R Y : Finset V}
    (hr : ∀ x ∈ R, ∀ y ∈ Y, Rich G j M x y) (hm : C ≤ M) (hR : C < R.card) (hY : C < Y.card)
    {a : V} (ha : a ∈ Y) {n : ℕ} (hn : 0 < n) {b : V} (hb : b ∈ bin R Y n)
    (Z : Finset V) (hZ : Z.card+n*(j+2) ≤ C) : ∃ l, Leg G (n*j) a b Z l := by
  classical
  induction n generalizing Z b with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_mul] at hZ ⊢
    have hzM : Z.card ≤ M := by omega
    by_cases hn' : n = 0
    · subst n
      simpa using step hj hr (n := 0) (by simpa [bin] using ha) hb Z hzM
    have hbin : Z.card < (bin R Y n).card := by unfold bin; split <;> omega
    obtain ⟨z,hzb,hz⟩ := exists_mem_notMem_of_card_lt_card hbin
    let Z' := insert z Z
    have hz' : Z'.card ≤ Z.card+1 := card_insert_le ..
    obtain ⟨l,hp⟩ := ih (by omega) hzb Z' (by omega)
    let U := Z' ∪ l.toFinset
    have hU : U.card ≤ M := by
      have hu := card_union_le Z' l.toFinset
      have hl := l.toFinset_card_le
      have h := hp.len
      rw [Nat.mul_add] at hZ
      change (Z' ∪ l.toFinset).card ≤ M
      omega
    obtain ⟨w,hq⟩ := step hj hr hzb hb U hU
    have hpz : z ∉ l := fun hx ↦ hp.avoid z hx (mem_insert_self ..)
    have hqz : z ∉ w := fun hx ↦ hq.avoid z hx (mem_union_left _ (mem_insert_self ..))
    have hd : ∀ x ∈ l, ∀ y ∈ w, x ≠ y := by
      rintro x hx y hy rfl
      exact hq.avoid _ hy (mem_union_right _ (List.mem_toFinset.mpr hx))
    refine ⟨l ++ z :: w, ⟨?_, ?_, ?_, ?_⟩⟩
    · simp only [List.length_append, List.length_cons]
      have := hp.len; have := hq.len; omega
    · refine List.nodup_append.mpr ⟨hp.nd,List.nodup_cons.mpr ⟨hqz,hq.nd⟩,?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact fun he ↦ hpz (he ▸ hx)
      · exact hd x hx y h
    · intro x hx
      rcases List.mem_append.mp hx with hl | hw
      · exact fun h ↦ hp.avoid _ hl (mem_insert_of_mem h)
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact hz
        · exact fun h ↦ hq.avoid _ hw (mem_union_left _ (mem_insert_of_mem h))
    · rw [List.append_assoc, List.cons_append, List.isChain_cons_split]
      exact ⟨hp.chain,hq.chain⟩

/-- Choose legs for all edges, forbidding the frame and every earlier interior. -/
theorem family {E : Type} [Fintype E] (a b : E → V) (n : ℕ) (Z : Finset V)
    (make : ∀ e (U : Finset V), U.card ≤ Z.card + Fintype.card E * (n-1) →
      ∃ l, Leg G n (a e) (b e) U l) :
    ∃ p : E → List V, (∀ e, Leg G n (a e) (b e) Z (p e)) ∧
      ∀ e f, e ≠ f → (p e).Disjoint (p f) := by
  classical
  have aux (S : Finset E) : ∃ p : E → List V, (∀ e ∈ S, Leg G n (a e) (b e) Z (p e)) ∧
      ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (p e).Disjoint (p f) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ [], by simp, by simp⟩
    | @insert e S he ih =>
      obtain ⟨p,hp,hd⟩ := ih
      let T := S.biUnion fun f ↦ (p f).toFinset
      have hc : T.card ≤ Fintype.card E * (n-1) := by
        apply (card_biUnion_le_card_mul S _ (n-1) ?_).trans (Nat.mul_le_mul_right _ (card_le_univ S))
        intro f hf
        have := (hp f hf).len
        exact (p f).toFinset_card_le.trans (by omega)
      obtain ⟨q,hq⟩ := make e (Z ∪ T) ((card_union_le ..).trans (Nat.add_le_add_left hc _))
      have hdq (f) (hf : f ∈ S) : q.Disjoint (p f) := by
        apply List.disjoint_left.mpr
        intro x hx hy
        exact hq.avoid _ hx (mem_union_right _ (mem_biUnion.mpr ⟨f,hf,List.mem_toFinset.mpr hy⟩))
      refine ⟨Function.update p e q, ?_, ?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · rw [Function.update_self]
          exact { hq with avoid := fun x hx h ↦ hq.avoid x hx (mem_union_left _ h) }
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hf he)]; exact hp f hf
      · intro f hf g hg hfg
        rcases mem_insert.mp hf with rfl | hf₀ <;> rcases mem_insert.mp hg with rfl | hg₀
        · exact (hfg rfl).elim
        · rw [Function.update_self, Function.update_of_ne hfg.symm]; exact hdq _ hg₀
        · rw [Function.update_self, Function.update_of_ne hfg]; exact (hdq _ hf₀).symm
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hf₀ he),
            Function.update_of_ne (ne_of_mem_of_not_mem hg₀ he)]; exact hd _ hf₀ _ hg₀ hfg
  obtain ⟨p,hp,hd⟩ := aux univ
  exact ⟨p, fun e ↦ hp e (mem_univ _), fun e f ↦ hd e (mem_univ _) f (mem_univ _)⟩

end E571.RichLinks
