import Submission.ScannerCode
import Submission.ScannerMoves

/-!
# Counting failed depth-first scans

Reserve a leaf at the marker of a state and embed its neighbor at the root. Use a
single cursor, reading the left list in scan order. For a graft, read up to the
first neighbor, scan the whole child there, then scan the remaining branches at
the original root. Distinctness is automatic because the input never repeats a
vertex. We bound failures without assuming independence of any choices.

* Failure to start costs at most one marker per unmarked word and root.
* Failure in the first child is charged by `down`: keep the unused left input at
  the child, and use the old root as the new marker. The old marker is recovered
  as the first neighbor of the old root on the new right.
* Failure later is charged by `advance`: move the entire completed first branch
  (including skipped vertices) to the right **in scan order**. Replay there is
  unambiguous by `Code.unique`, so this charge, too, is injective.
-/

namespace TreeScanner

open ScannerCount TreeOrder

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Failure means that no successful parser code is a prefix of the available input. -/
def Fails (t : Shape) (s : State G) : Prop :=
  ¬ ∃ c l, s.left = c ++ l ∧ Code G t s.root c

/-- A valid descent, recording that the skipped vertices really were non-neighbors. -/
private def Descends (s d : State G) : Prop :=
  ∃ (p : List V) (w : V) (l : List V) (h : s.left = p ++ w :: l) (e : G.Adj s.root w),
    (∀ x ∈ p, ¬ G.Adj s.root x) ∧ down s p w l h e = d

/-- Moving a complete code to the right, while keeping the root and marker. -/
private def Advances (t : Shape) (s d : State G) : Prop :=
  ∃ (c l : List V) (h : s.left = c ++ l), Code G t s.root c ∧ advance s c l h = d

private theorem descends_inj {s t d : State G} (hs : Descends s d) (ht : Descends t d) : s = t := by
  obtain ⟨p, w, l, hl, he, hp, rfl⟩ := hs
  obtain ⟨q, z, l', hl', he', hq, hh⟩ := ht
  exact down_inj hl hl' he he' hp hq hh.symm

private theorem advances_inj {r : Shape} {s t d : State G} (hs : Advances r s d)
    (ht : Advances r t d) : s = t := by
  obtain ⟨c, l, hl, hc, rfl⟩ := hs
  obtain ⟨c', l', hl', hc', hh⟩ := ht
  have hr : t.root = s.root := by simpa only [advance_root] using congrArg State.root hh
  have hm : t.mark = s.mark := by simpa only [advance_mark] using congrArg State.mark hh
  have hh' : c' ++ t.right = c ++ s.right := congrArg State.right hh
  have hsuf : l' = l := congrArg State.left hh
  rw [hr] at hc'
  obtain rfl := hc'.unique hc hh'
  exact (State.ext hr (by rw [hl, hl', hsuf]) hm (List.append_cancel_left hh')).symm

private theorem first_choice (s : State G) (h : ¬s.FirstFail) :
    ∃ (p : List V) (w : V) (l : List V), s.left = p ++ w :: l ∧ G.Adj s.root w ∧
      ∀ x ∈ p, ¬ G.Adj s.root x := by
  classical
  cases hh : s.left.find? (fun x => decide (G.Adj s.root x)) with
  | none => exact (h (by simpa [State.FirstFail] using List.find?_eq_none.mp hh)).elim
  | some w =>
    obtain ⟨hw, p, l, hl, hp⟩ := List.find?_eq_some_iff_append.mp hh
    exact ⟨p, w, l, hl, by simpa using hw, by simpa using hp⟩

/-- The three possible locations of failure of a graft. -/
private theorem classify (a b : Shape) (s : State G) (bad : Fails (.graft a b) s) :
    s.FirstFail ∨ (∃ d, Descends s d ∧ Fails a d) ∨
      (∃ d, Advances (.graft a .root) s d ∧ Fails b d) := by
  classical
  by_cases h0 : s.FirstFail
  · exact Or.inl h0
  obtain ⟨p, w, l, hl, hw, hp⟩ := first_choice s h0
  let d := down s p w l hl hw
  by_cases h1 : Fails a d
  · exact Or.inr (Or.inl ⟨d, ⟨p, w, l, hl, hw, hp, rfl⟩, h1⟩)
  obtain ⟨ca, l', hl', hc⟩ := not_not.mp h1
  change l = ca ++ l' at hl'
  change Code G a w ca at hc
  let c := p ++ w :: ca
  have hs : s.left = c ++ l' := by simp [hl, hl', c]
  have hbranch : Code G (.graft a .root) s.root c := by
    simpa [c] using Code.graft hp hw hc (Code.root (G := G) s.root)
  let r := advance s c l' hs
  refine Or.inr (Or.inr ⟨r, ⟨c, l', hs, hbranch, rfl⟩, ?_⟩)
  rintro ⟨cb, ll, hb, hc'⟩
  change l' = cb ++ ll at hb
  exact bad ⟨_, ll, by simp [hl, hl', hb], Code.graft hp hw hc hc'⟩

/-- When a charge determines its preimage uniquely, the sources of charges
into any given class cannot outnumber that class. -/
private theorem charge_bound {X Y : Type*} [Finite Y] (r : X → Y → Prop) (p : Y → Prop)
    (inj : ∀ {x x' y}, r x y → r x' y → x = x') :
    Nat.card {x // ∃ y, r x y ∧ p y} ≤ Nat.card {y // p y} := by
  classical
  let f (x : {x // ∃ y, r x y ∧ p y}) : {y // p y} :=
    ⟨x.property.choose, x.property.choose_spec.2⟩
  refine Nat.card_le_card_of_injective f ?_
  intro x x' he
  have h : x.property.choose = x'.property.choose := congrArg Subtype.val he
  exact Subtype.ext (inj (h ▸ x.property.choose_spec.1) x'.property.choose_spec.1)

private theorem recurrence (a b : Shape) :
    Nat.card {s : State G // Fails (.graft a b) s} ≤
      Nat.card {s : State G // s.FirstFail} +
        (Nat.card {s : State G // Fails a s} + Nat.card {s : State G // Fails b s}) := by
  apply le_trans (card_subtype_le_of_cover (classify a b))
  apply Nat.add_le_add_left
  apply le_trans (card_subtype_or_le _ _)
  exact Nat.add_le_add (charge_bound Descends (Fails a) descends_inj)
    (charge_bound (Advances (.graft a .root)) (Fails b) advances_inj)

private theorem vertices_pos (t : Shape) : 0 < t.vertices := by
  induction t <;> simp_all

/-- Failed states cost at most one root-word budget per edge of the scanned shape. -/
theorem failures_le (G : SimpleGraph V) (t : Shape) : Nat.card {s : State G // Fails t s} ≤
    (t.vertices - 1) * (Fintype.card V * (Fintype.card V - 1).factorial) := by
  induction t with
  | root =>
    have : IsEmpty {s : State G // Fails .root s} :=
      ⟨fun ⟨s, h⟩ => h ⟨[], s.left, rfl, Code.root _⟩⟩
    simp
  | graft a b ia ib =>
    have e : (a.graft b).vertices - 1 = 1 + ((a.vertices - 1) + (b.vertices - 1)) := by
      simp only [Shape.vertices]; have := vertices_pos a; have := vertices_pos b; omega
    rw [e, Nat.add_mul, one_mul, Nat.add_mul]
    exact (recurrence a b).trans <| Nat.add_le_add (card_firstFail_le G) (Nat.add_le_add ia ib)

/-- At strict excess density, the `k`-vertex rooted shape fits while leaving
an adjacent marker free. -/
theorem exists_scan (G : SimpleGraph V) [DecidableRel G.Adj] (t : Shape)
    (hd : (t.vertices - 1) * Fintype.card V < 2 * G.edgeFinset.card) :
    ∃ (q : Pattern V) (v : V), q.shape = t ∧ q.labels.Nodup ∧ q.Fits G id ∧
      v ∉ q.labels ∧ G.Adj q.rootLabel v := by
  classical
  have hex : ∃ s : State G, ¬Fails t s := by
    by_contra! h
    have hcard := (Nat.card_congr (Equiv.subtypeUnivEquiv h)).symm.trans_le (failures_le G t)
    rw [card_state] at hcard
    exact (not_lt_of_ge hcard) (by
      simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right hd
        (Nat.factorial_pos (Fintype.card V - 1)))
  obtain ⟨s, hs⟩ := hex
  obtain ⟨c, l, hl, hc⟩ := not_not.mp hs
  obtain ⟨hn, hmark⟩ := nodup_region s hl
  obtain ⟨q, ht, hroot, hnd, hfit, hmem⟩ := hc.realize hn
  exact ⟨q, s.mark, ht, hnd, hfit, fun h => hmark (hmem _ h), hroot ▸ s.adj⟩

end TreeScanner
