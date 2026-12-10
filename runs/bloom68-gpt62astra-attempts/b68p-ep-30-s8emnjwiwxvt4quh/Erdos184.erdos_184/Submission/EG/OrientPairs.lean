import Submission.EG.CutDefs
import Submission.EG.Init

/-! # Neighbor pairings and orientations of darts -/

namespace EG184.Orient
open SimpleGraph
variable {α V : Type*}

/-- Read both slots of each pair, without changing their order. -/
def slots (P : List (α × α)) : List α := P.flatMap fun p => [p.1, p.2]

@[simp] theorem slots_nil : slots ([] : List (α × α)) = [] := rfl
@[simp] theorem slots_cons (p : α × α) (P : List (α × α)) :
    slots (p :: P) = p.1 :: p.2 :: slots P := rfl
@[simp] theorem slots_append (P Q : List (α × α)) : slots (P ++ Q) = slots P ++ slots Q :=
  List.flatMap_append ..

@[simp] theorem length_slots (P : List (α × α)) : (slots P).length = 2 * P.length := by
  induction P with
  | nil => rfl
  | cons p P ih => simp [ih, Nat.mul_succ]

theorem mem_slots {w : α} {P : List (α × α)} :
    w ∈ slots P ↔ ∃ p ∈ P, w = p.1 ∨ w = p.2 := by simp [slots]

/-- Pair successive entries starting at the beginning of the list. -/
def pairs : List α → List (α × α)
  | a :: b :: t => (a,b) :: pairs t
  | _ => []

/-- At most one final entry is left over. -/
def lastLoose : List α → List α
  | _ :: _ :: t => lastLoose t
  | t => t

theorem slots_pairs : ∀ t : List α, slots (pairs t) ++ lastLoose t = t
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by simp [pairs, lastLoose, slots_pairs t]

theorem lastLoose_length : ∀ t : List α, (lastLoose t).length ≤ 1
  | [] => Nat.zero_le _
  | [_] => le_rfl
  | _ :: _ :: t => lastLoose_length t

theorem slots_pairs_even (t : List α) (h : Even t.length) : slots (pairs t) = t := by
  obtain ⟨k, hk⟩ := h
  have he := congrArg List.length (slots_pairs t)
  simp only [List.length_append, length_slots] at he
  have hb := lastLoose_length t
  have hz : (lastLoose t).length = 0 := by omega
  simpa only [List.length_eq_zero_iff.mp hz, List.append_nil] using slots_pairs t

/-- Look up the other entry of a pair. The default is never used on covered darts. -/
private def mate [DecidableEq α] : List (α × α) → α → α
  | [], w => w
  | p :: P, w => if w = p.1 then p.2 else if w = p.2 then p.1 else mate P w

private theorem mate_pair [DecidableEq α] {P : List (α × α)}
    (hn : (slots P).Nodup) {p : α × α} (hp : p ∈ P) :
    mate P p.1 = p.2 ∧ mate P p.2 = p.1 ∧ p.1 ≠ p.2 := by
  induction P with
  | nil => simp at hp
  | cons q P ih =>
    simp only [slots_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    rcases hn with ⟨⟨hne,h₁⟩,h₂,hn⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [mate, hne, Ne.symm hne]
    · have hfst := mem_slots.mpr ⟨p, hp, Or.inl rfl⟩
      have hsnd := mem_slots.mpr ⟨p, hp, Or.inr rfl⟩
      have ne (w) (hw : w ∈ slots P) : w ≠ q.1 ∧ w ≠ q.2 := by
        exact ⟨fun e => h₁ (e ▸ hw), fun e => h₂ (e ▸ hw)⟩
      simpa [mate, (ne _ hfst).1, (ne _ hfst).2, (ne _ hsnd).1, (ne _ hsnd).2] using ih hn hp

open Classical in
/-- Orient all darts so that reversal flips the color, as does exchanging the
slots of any vertex pair. Exact multiset coverage ensures a genuine matching. -/
theorem orient_lists [Fintype V] (G : SimpleGraph V) (P : V → List (V × V))
    (hP : ∀ v, (slots (P v) : Multiset V) = (G.neighborFinset v).val) :
    ∃ d : V → V → Bool, (∀ u v, G.Adj u v → d v u = !(d u v)) ∧
      ∀ u p, p ∈ P u → d u p.1 ≠ d u p.2 := by
  classical
  have hn (u) : (slots (P u)).Nodup := by
    change Multiset.Nodup (slots (P u) : Multiset V)
    rw [hP]; exact Finset.nodup _
  have hm (u w) : w ∈ slots (P u) ↔ G.Adj u w := by
    change w ∈ (slots (P u) : Multiset V) ↔ _
    rw [hP]; exact G.mem_neighborFinset _ _
  have exch (u v) (h : G.Adj u v) :
      G.Adj u (mate (P u) v) ∧ mate (P u) (mate (P u) v) = v ∧ mate (P u) v ≠ v := by
    obtain ⟨p, hp, he⟩ := mem_slots.mp ((hm u v).mpr h)
    obtain ⟨ha, hb, hc⟩ := mate_pair (hn u) hp
    rcases he with rfl | rfl
    · rw [ha, hb]
      exact ⟨(hm ..).mp (mem_slots.mpr ⟨p,hp,Or.inr rfl⟩), rfl, hc.symm⟩
    · rw [hb, ha]
      exact ⟨(hm ..).mp (mem_slots.mpr ⟨p,hp,Or.inl rfl⟩), rfl, hc⟩
  let g (a : G.Dart) : G.Dart := ⟨(a.fst, mate (P a.fst) a.snd), (exch _ _ a.adj).1⟩
  have hg : Function.Involutive g := by
    intro a
    apply Dart.ext
    exact Prod.ext rfl (exch _ _ a.adj).2.1
  have ng (a : G.Dart) : g a ≠ a :=
    fun h => (exch _ _ a.adj).2.2 (congrArg (fun z : G.Dart => z.snd) h)
  obtain ⟨C, hr, hs⟩ := alternating_sides Dart.symm g Dart.symm_involutive hg Dart.symm_ne ng
  let d (u v : V) := if h : G.Adj u v then decide (C ⟨(u,v),h⟩) else false
  have hd (a : G.Dart) : d a.fst a.snd = decide (C a) := by simp [d, a.adj]
  refine ⟨d, ?_, ?_⟩
  · intro u v huv
    let a : G.Dart := ⟨(u,v),huv⟩
    change d a.symm.fst a.symm.snd = !(d a.fst a.snd)
    rw [hd, hd]; simp [hr]
  · intro u p hp
    have ha := (hm ..).mp (mem_slots.mpr ⟨p,hp,Or.inl rfl⟩)
    let a : G.Dart := ⟨(u,p.1),ha⟩
    have hb : (g a).snd = p.2 := (mate_pair (hn u) hp).1
    change d a.fst a.snd ≠ d (g a).fst p.2
    rw [← hb, hd, hd]; simp [hs]

end EG184.Orient
