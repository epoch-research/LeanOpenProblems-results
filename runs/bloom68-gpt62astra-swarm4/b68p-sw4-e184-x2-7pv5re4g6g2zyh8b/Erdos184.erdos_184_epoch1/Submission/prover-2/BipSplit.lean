import Submission.TurnWords

/-! # Counting simple pieces of bipartite transition words

`Erdos184.Turns.exists_bip_split` splits the cycles of a successor permutation into
aligned, source-simple words, without using more words than the original descent budget.
-/

namespace Erdos184.Turns

variable {E V : Type*} [LinearOrder V]

/-- A turn `(a,z)` costs one when its two-step walk descends in vertex order. -/
def descentCost (s t : E → V) (a z : E) : ℕ := if t z < s a then 1 else 0

private theorem descentCost_swap (s t : E → V) (a d x y : E) :
    descentCost s t a y + descentCost s t d x ≤
      descentCost s t a x + descentCost s t d y + 1 := by
  unfold descentCost
  split_ifs <;> first | decide | (exfalso; order)

namespace Word

/-- Every departure has a cyclic successor, which is itself an entry of the word. -/
private theorem exists_turn_of_mem (w : Word E) {a : E} (ha : a ∈ w.entries) :
    ∃ z ∈ w.entries, (a, z) ∈ w.turns := by
  have hfst : w.turns.map Prod.fst = w.entries := by
    rw [turns_eq_zip, List.map_fst_zip (by simp)]
  rw [← hfst] at ha
  obtain ⟨⟨a', z⟩, hturn, rfl⟩ := List.mem_map.mp ha
  exact ⟨z, List.mem_rotate.mp (List.of_mem_zip (w.turns_eq_zip ▸ hturn)).2, hturn⟩

/-- Within the shore of any given departure, a maximal source gives a descending turn. -/
private theorem exists_descent_on_shore (s t : E → V) (b : V → Bool)
    (hb : ∀ e, b (s e) ≠ b (t e)) (hnoback : ∀ a z, t a = s z → s a ≠ t z)
    (w : Word E) (hw : w.Aligned s t) (u : E) (hu : u ∈ w.entries) :
    ∃ r ∈ w.turns, b (s r.1) = b (s u) ∧ t r.2 < s r.1 := by
  classical
  let A := w.entries.toFinset.filter fun a => b (s a) = b (s u)
  have memA (a : E) : a ∈ A ↔ a ∈ w.entries ∧ b (s a) = b (s u) := by simp [A]
  obtain ⟨a, ha, hmax⟩ := A.exists_max_image s ⟨u, (memA u).2 ⟨hu, rfl⟩⟩
  obtain ⟨ha, hshore⟩ := (memA a).1 ha
  obtain ⟨z, hz, haz⟩ := exists_turn_of_mem w ha
  obtain ⟨d, hd, hzd⟩ := exists_turn_of_mem w hz
  have h₁ : t a = s z := hw (a, z) haz
  have h₂ : t z = s d := hw (z, d) hzd
  -- Two successive changes of Bool shore return to the original shore.
  have hda : b (s d) = b (s a) :=
    (Bool.eq_not_of_ne ((h₂ ▸ hb z).symm)).trans (Bool.eq_not_of_ne (h₁ ▸ hb a)).symm
  have hle : t z ≤ s a := h₂ ▸ hmax d ((memA d).2 ⟨hd, hda.trans hshore⟩)
  exact ⟨(a, z), haz, hshore, lt_of_le_of_ne hle (hnoback a z h₁).symm⟩

/-- Every aligned word in a bipartite instance without backtracking costs at least two:
one descent starts on each shore. The word need not be simple. -/
theorem two_le_cost_of_bipartite (s t : E → V) (b : V → Bool)
    (hb : ∀ e, b (s e) ≠ b (t e)) (hnoback : ∀ a z, t a = s z → s a ≠ t z)
    (w : Word E) (hw : w.Aligned s t) : 2 ≤ w.cost (descentCost s t) := by
  classical
  have hstart : w.start ∈ w.entries := List.mem_cons_self
  obtain ⟨v, hv, hturn⟩ := exists_turn_of_mem w hstart
  have hne : b (s w.start) ≠ b (s v) := (hw (w.start, v) hturn : t w.start = s v) ▸ hb w.start
  obtain ⟨p, hp, hsp, hdp⟩ := exists_descent_on_shore s t b hb hnoback w hw _ hstart
  obtain ⟨q, hq, hsq, hdq⟩ := exists_descent_on_shore s t b hb hnoback w hw _ hv
  have hqp : q ≠ p := by
    rintro rfl
    exact hne (hsp.symm.trans hsq)
  let c := Function.uncurry (descentCost s t)
  have hq' : c q ≤ ((w.turns.erase p).map c).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := c) ((List.mem_erase_of_ne hqp).2 hq))
  change 2 ≤ (w.turns.map c).sum
  rw [((List.perm_cons_erase hp).map c).sum_eq, List.map_cons, List.sum_cons]
  have hp_one : c p = 1 := if_pos hdp
  have hq_one : c q = 1 := if_pos hdq
  omega

/-- The split costs at most one extra descent per extra piece, but every piece
requires at least two descents. Thus the original cost pays for all the pieces. -/
private theorem split_count (s t : E → V) (b : V → Bool)
    (hb : ∀ e, b (s e) ≠ b (t e)) (hnoback : ∀ a z, t a = s z → s a ≠ t z)
    (w : Word E) (hw : w.Aligned s t) :
    ∃ P : List (Word E), (P.flatMap entries).Perm w.entries ∧
      (∀ p ∈ P, p.Aligned s t ∧ p.Simple s) ∧ P.length ≤ w.cost (descentCost s t) := by
  let c := descentCost s t
  obtain ⟨P, _, hperm, hP, hcost⟩ := split s t c 1
    (fun a d x y _ _ _ => descentCost_swap s t a d x y) w hw
  refine ⟨P, hperm, hP, ?_⟩
  have htwo := (P.map (cost c)).card_nsmul_le_sum 2 (by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
    exact two_le_cost_of_bipartite s t b hb hnoback p (hP p hp).1)
  simp only [List.length_map, Nat.nsmul_eq_mul] at htwo
  simp only [one_mul] at hcost
  change P.length ≤ w.cost c
  omega

end Word

/-- Concatenate the splits, charging each original turn to its departure entry. -/
private theorem split_cycle_list (f : E → E) (s t : E → V) (b : V → Bool)
    (hb : ∀ e, b (s e) ≠ b (t e)) (hnoback : ∀ a z, t a = s z → s a ≠ t z)
    (hf : ∀ e, t e = s (f e)) (W : List (Word E))
    (hW : ∀ w ∈ W, w.turns = w.entries.map (fun a => (a, f a))) :
    ∃ P : List (Word E), (P.flatMap Word.entries).Perm (W.flatMap Word.entries) ∧
      (∀ p ∈ P, p.Aligned s t ∧ p.Simple s) ∧
      P.length ≤ ((W.flatMap Word.entries).map fun e => descentCost s t e (f e)).sum := by
  induction W with
  | nil => exact ⟨[], by simp⟩
  | cons w W ih =>
    have hturns := hW w List.mem_cons_self
    have hw : w.Aligned s t := by
      intro r hr
      rw [hturns] at hr
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
      exact hf a
    obtain ⟨P, hpermP, hP, hlenP⟩ := Word.split_count s t b hb hnoback w hw
    obtain ⟨Q, hpermQ, hQ, hlenQ⟩ := ih fun u hu => hW u (List.mem_cons_of_mem _ hu)
    refine ⟨P ++ Q, ?_, ?_, ?_⟩
    · simpa only [List.flatMap_append, List.flatMap_cons] using hpermP.append hpermQ
    · intro p hp
      exact (List.mem_append.mp hp).elim (hP p) (hQ p)
    · have hwCost : w.cost (descentCost s t) =
          (w.entries.map fun e => descentCost s t e (f e)).sum := by
        simp [Word.cost, hturns, List.map_map, Function.comp_def]
      rw [hwCost] at hlenP
      simpa only [List.length_append, List.flatMap_cons, List.map_append, List.sum_append]
        using Nat.add_le_add hlenP hlenQ

/-- Cover all edges once with aligned, source-simple words. The number of words
is at most the given bound on the descent cost of the initial successor permutation. -/
theorem exists_bip_split [Fintype E] (f : Equiv.Perm E) (s t : E → V) (b : V → Bool)
    (hb : ∀ e, b (s e) ≠ b (t e)) (hnoback : ∀ a z, t a = s z → s a ≠ t z)
    (hf : ∀ e, t e = s (f e)) {B : ℕ}
    (H : (∑ e : E, (if t (f e) < s e then 1 else 0 : ℕ)) ≤ B) :
    ∃ P : List (Word E), (P.flatMap Word.entries).Perm Finset.univ.toList ∧
      (∀ p ∈ P, p.Aligned s t ∧ p.Simple s) ∧ P.length ≤ B := by
  obtain ⟨W, hcover, hturns⟩ := Word.cycles f
  obtain ⟨P, hperm, hP, hlen⟩ := split_cycle_list f s t b hb hnoback hf W hturns
  refine ⟨P, hperm.trans hcover, hP, hlen.trans ?_⟩
  rw [(hcover.map _).sum_eq, Finset.sum_map_toList]
  exact H

end Erdos184.Turns
