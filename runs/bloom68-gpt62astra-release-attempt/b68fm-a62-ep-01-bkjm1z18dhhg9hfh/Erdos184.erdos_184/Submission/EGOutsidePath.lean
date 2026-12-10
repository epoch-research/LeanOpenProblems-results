import Submission.EGPacking

/-!
# Short exterior excursions

Walks are used to define balls. To book a walk between distinct terminals,
first erase loops and then stop at the first subsequent terminal. The resulting
leg has no interior terminal, and neither operation increases its length.
-/

namespace EG.Exterior

open Finset

structure Excursion (S W : Finset ℕ) (F : Edges) (d : ℕ) (l : Leg) : Prop where
  nodup : l.word.Nodup
  inside : ∀ x ∈ l.word, x ∈ S
  edges : ∀ e ∈ l.edges, e ∈ F
  short : l.mid.length + 1 ≤ d
  start : l.a ∈ W
  finish : l.b ∈ W
  interior : ∀ x ∈ l.mid, x ∉ W

theorem Excursion.mono {S T W : Finset ℕ} {F G : Edges} {d : ℕ} {l : Leg}
    (h : Excursion S W F d l) (hs : S ⊆ T) (hf : F ⊆ G) : Excursion T W G d l :=
  ⟨h.nodup, fun x hx => hs (h.inside x hx), fun e he => hf (h.edges e he),
    h.short, h.start, h.finish, h.interior⟩

theorem Excursion.word_bound {S W : Finset ℕ} {F : Edges} {d : ℕ} {l : Leg}
    (h : Excursion S W F d l) : l.word.length ≤ d + 1 := by simpa [Leg.word] using Nat.succ_le_succ h.short

/-- The residual graph on `S`, with all other natural numbers isolated. -/
def graph (S : Finset ℕ) (F : Edges) : SimpleGraph ℕ where
  Adj x y := s(x,y) ∈ F ∧ x ∈ S ∧ y ∈ S ∧ x ≠ y
  symm := ⟨fun _ _ ⟨he, hx, hy, hn⟩ => ⟨Sym2.eq_swap ▸ he, hy, hx, hn.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.2 rfl⟩

private theorem walk_inside {S : Finset ℕ} {F : Edges} {a b : ℕ} (w : (graph S F).Walk a b)
    (ha : a ∈ S) : ∀ x ∈ w.support, x ∈ S := by
  induction w with
  | nil => simpa using ha
  | cons he w ih => exact List.forall_mem_cons.mpr ⟨ha, ih he.2.2.1⟩

private theorem chain_inside {S : Finset ℕ} {F : Edges} {w : List ℕ} (hc : w.IsChain (graph S F).Adj) :
    ∀ e ∈ chainEdges w, e ∈ F := by
  induction w using List.twoStepInduction with
  | nil => simp [chainEdges]
  | singleton x => simp [chainEdges]
  | cons_cons x y t _ ih => exact List.forall_mem_cons.mpr ⟨hc.rel.1, ih y hc.of_cons⟩

private theorem split_terminal {W : Finset ℕ} {t : List ℕ} (h : ∃ b ∈ t, b ∈ W) :
    ∃ u c v, t = u ++ c :: v ∧ c ∈ W ∧ ∀ x ∈ u, x ∉ W := by
  induction t with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : a ∈ W
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · obtain ⟨b, hb, hbW⟩ := h
      obtain ⟨u, c, v, rfl, hc, hu⟩ := ih ⟨b, (List.mem_cons.mp hb).resolve_left (fun e => ha (e ▸ hbW)), hbW⟩
      exact ⟨a :: u, c, v, rfl, hc, List.forall_mem_cons.mpr ⟨ha, hu⟩⟩

theorem excursion_of_walk {S W : Finset ℕ} {F : Edges} {a b d : ℕ} (ha : a ∈ S)
    (haW : a ∈ W) (hbW : b ∈ W) (hne : a ≠ b) (w : (graph S F).Walk a b) (hlen : w.length ≤ d) :
    ∃ l, Excursion S W F d l := by
  let p := w.bypass
  have ht : b ∈ p.support.tail := (List.mem_cons.mp (p.cons_tail_support ▸ p.end_mem_support)).resolve_left hne.symm
  obtain ⟨u, c, v, hsplit, hc, hu⟩ := split_terminal ⟨b, ht, hbW⟩
  have hs : p.support = a :: (u ++ c :: v) := p.cons_tail_support.symm.trans (congrArg _ hsplit)
  let l : Leg := ⟨a, u, c⟩
  have hpre : l.word <+: p.support := ⟨v, by simp [l, Leg.word, hs, List.append_assoc]⟩
  have hchain := p.isChain_adj_support
  rw [hs] at hchain
  have hlength := hpre.length_le.trans_eq p.length_support
  have hd : p.length ≤ d := w.length_bypass_le_length.trans hlen
  refine ⟨l, (show Excursion S W F d l from ⟨w.bypass_isPath.support_nodup.sublist hpre.sublist,
    fun x hx => walk_inside p ha x (hpre.subset hx), chain_inside (List.isChain_cons_split.mp hchain).1,
    ?_, haW, hc, hu⟩)⟩
  simp only [l, Leg.word, List.length_cons, List.length_append] at hlength ⊢
  omega

end EG.Exterior
