import Submission.PathsPivot

/-!
# The one-edge augmentation lemma

This is the path rotation used in Fan's addibility lemma (see the discussion
in *Towards Gallai's path decomposition conjecture*, arXiv:1911.04546).
For a fixed pivot,
a leg gives an arc from its tip to its attachment neighbor. Every neighbor is
used by at most one leg, and the missing edge gives a root with no incoming
arc. Counting slots over the vertices reachable from the root gives a path
that avoids the pivot and can be extended. Following the arcs rotates the
intermediate legs, and then the extension adds the missing edge.
-/

namespace Erdos184.Paths

open SimpleGraph
open scoped BigOperators

universe u i

variable {V : Type u} {G : SimpleGraph V} {v : V} {I : Type i} [Fintype I]

private lemma ends_balance {p q : Piece G} {b : Bool} {y : V}
    (hb : q.endpoint b = y) (hother : ∀ c ≠ b, q.endpoint c = p.endpoint c) :
    q.ends + {p.endpoint b} = p.ends + {y} := by
  cases b
  · have h := hother true (by decide)
    change q.finish = p.finish at h
    change q.start = y at hb
    change ({q.start} + {q.finish} : Multiset V) + {p.start} = {p.start} + {p.finish} + {y}
    rw [h, hb]
    ac_rfl
  · have h := hother false (by decide)
    change q.start = p.start at h
    change q.finish = y at hb
    change ({q.start} + {q.finish} : Multiset V) + {p.finish} = {p.start} + {p.finish} + {y}
    rw [h, hb]
    ac_rfl

private abbrev plain (P : I → PivotPiece G v) : I → Piece G := fun j => (P j).toPiece
private abbrev tip (P : I → PivotPiece G v) (s : I × Bool) : V := ((P s.1).toPiece).endpoint s.2
private noncomputable abbrev attach (P : I → PivotPiece G v) (s : I × Bool) : Option V :=
  (P s.1).first s.2

private def Arc (P : I → PivotPiece G v) (x y : V) : Prop :=
  ∃ s : I × Bool, tip P s = x ∧ attach P s = some y

private def Stop (P : I → PivotPiece G v) (x : V) : Prop :=
  ∃ s : I × Bool, tip P s = x ∧ (P s.1).isOff

omit [Fintype I] in
private lemma arc_adj {P : I → PivotPiece G v} {x y : V} (h : Arc P x y) : G.Adj v y := by
  obtain ⟨s, _, hs⟩ := h
  exact (PivotPiece.first_spec _ hs).1

private lemma no_arc_to_missing {P : I → PivotPiece G v} {x y : V}
    (hm : s(v, y) ∉ edgeBag (plain P)) : ¬Arc P x y := by
  rintro ⟨s, _, hs⟩
  exact hm (mem_edgeBag.mpr ⟨s.1, (PivotPiece.first_spec _ hs).2.1⟩)

private lemma attach_inj {P : I → PivotPiece G v} (hn : (edgeBag (plain P)).Nodup)
    {a b : I × Bool} {y : V} (ha : attach P a = some y) (hb : attach P b = some y) : a = b := by
  rcases a with ⟨a, c⟩
  rcases b with ⟨b, d⟩
  have hab : a = b := unique_of_nodup_edgeBag hn
    (PivotPiece.first_spec _ ha).2.1 (PivotPiece.first_spec _ hb).2.1
  subst b
  exact congrArg (Prod.mk a) ((P a).first_inj ha hb)

/-- Directed chains with their number of arcs, for induction during rotations. -/
private inductive Steps (r : V → V → Prop) : ℕ → V → V → Prop
  | nil (x : V) : Steps r 0 x x
  | cons {n : ℕ} {x y z : V} : r x y → Steps r n y z → Steps r (n + 1) x z

private lemma Steps.snoc {r : V → V → Prop} {n : ℕ} {x y z : V}
    (h : Steps r n x y) (hy : r y z) : Steps r (n + 1) x z := by
  induction h with
  | nil => exact .cons hy (.nil _)
  | cons ha _ ih => exact .cons ha (ih hy)

omit [Fintype I] in
private lemma Steps.adj_target {P : I → PivotPiece G v} {n : ℕ} {x y : V}
    (h : Steps (Arc P) n x y) (hx : G.Adj v x) : G.Adj v y := by
  induction h with
  | nil => exact hx
  | cons hd _ ih => exact ih (arc_adj hd)

private lemma Steps.map_avoiding {r r' : V → V → Prop} {n : ℕ} {x a b : V}
    (h : Steps r n a b) (ha : a ≠ x) (hroot : ∀ t, ¬r t x)
    (hm : ∀ {c d}, c ≠ x → r c d → r' c d) : Steps r' n a b := by
  induction h with
  | nil => exact .nil _
  | @cons n a c d hac _ ih =>
    exact .cons (hm ha hac) (ih (fun h => hroot a (h ▸ hac)))

private lemma exists_stop [Fintype V] (P : I → PivotPiece G v) {x : V} (hx : G.Adj v x)
    (hn : (edgeBag (plain P)).Nodup) (hm : s(v, x) ∉ edgeBag (plain P))
    (hc : (Finset.univ.filter (fun y => endpointCount (plain P) y = 0)).card <
      endpointCount (plain P) x) :
    ∃ n y, Steps (Arc P) n x y ∧ Stop P y := by
  classical
  by_contra! h
  let R : Finset V := Finset.univ.filter (fun y => ∃ n, Steps (Arc P) n x y)
  let Z : Finset V := Finset.univ.filter (fun y => endpointCount (plain P) y = 0)
  let A : Finset (I × Bool) := Finset.univ.filter (fun s => tip P s ∈ R)
  have hR (y : V) : y ∈ R ↔ ∃ n, Steps (Arc P) n x y := by simp [R]
  have hxR : x ∈ R := (hR x).mpr ⟨0, .nil x⟩
  have htarget (s : I × Bool) (hs : s ∈ A) : ∃ y, attach P s = some y := by
    have hsR : tip P s ∈ R := (Finset.mem_filter.mp hs).2
    obtain ⟨n, hs'⟩ := (hR _).mp hsR
    rcases (P s.1).first_or_off s.2 (hs'.adj_target hx).ne.symm with ht | ht
    · exact ht
    · exact (h n _ hs' ⟨s, rfl, ht⟩).elim
  have hcard : A.card ≤ (R.erase x).card := by
    let f (s : I × Bool) := (attach P s).getD x
    have hf (s : I × Bool) (hs : s ∈ A) : attach P s = some (f s) := by
      obtain ⟨y, hy⟩ := htarget s hs
      simp [f, hy]
    apply Finset.card_le_card_of_injOn f
    · intro s hs
      have hs' : s ∈ A := hs
      have ha : Arc P (tip P s) (f s) := ⟨s, rfl, hf s hs'⟩
      have hne : f s ≠ x := by
        intro e
        exact no_arc_to_missing hm (e ▸ ha)
      obtain ⟨n, hp⟩ := (hR _).mp (Finset.mem_filter.mp hs').2
      exact Finset.mem_erase.mpr ⟨hne, (hR _).mpr ⟨n + 1, hp.snoc ha⟩⟩
    · intro a ha b hb hab
      exact attach_inj hn (hf a ha) (hab ▸ hf b hb)
  have hsum : A.card = ∑ y ∈ R, endpointCount (plain P) y := by
    simp_rw [endpointCount_eq_card]
    exact (Finset.sum_card_fiberwise_eq_card_filter Finset.univ R (tip P)).symm
  have hsum' := Finset.sum_erase_add R (endpointCount (plain P)) hxR
  have hrest : (R.erase x).card ≤ (∑ y ∈ R.erase x, endpointCount (plain P) y) + Z.card := by
    let R₀ := (R.erase x).filter (fun y => endpointCount (plain P) y = 0)
    let R₁ := (R.erase x).filter (fun y => endpointCount (plain P) y ≠ 0)
    have h₀ : R₀.card ≤ Z.card := Finset.card_le_card (fun y hy => by
      simpa [Z] using (Finset.mem_filter.mp hy).2)
    have h₁ : R₁.card ≤ ∑ y ∈ R.erase x, endpointCount (plain P) y := by
      calc
        _ = ∑ _ ∈ R₁, (1 : ℕ) := by simp
        _ ≤ ∑ y ∈ R₁, endpointCount (plain P) y :=
          Finset.sum_le_sum (fun y hy => Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hy).2)
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hpart : R₀.card + R₁.card = (R.erase x).card := Finset.card_filter_add_card_filter_not _
    omega
  change Z.card < endpointCount (plain P) x at hc
  omega

private lemma complete_chain (n : ℕ) (P : I → PivotPiece G v) {x z : V}
    (h : Steps (Arc P) n x z) (hz : Stop P z) (hx : G.Adj v x)
    (hn : (edgeBag (plain P)).Nodup) (hm : s(v, x) ∉ edgeBag (plain P)) :
    ∃ Q : I → Piece G, edgeBag Q = edgeBag (plain P) + {s(v, x)} ∧
      endBag Q + {x} = endBag (plain P) + {v} := by
  classical
  induction n generalizing P x z with
  | zero =>
    cases h with
    | nil =>
      obtain ⟨⟨j, b⟩, htip, hoff⟩ := hz
      change ((P j).toPiece).endpoint b = x at htip
      obtain ⟨q, hq, ho, he⟩ := PivotPiece.extend (P j).toPiece b hoff (htip ▸ hx)
      let Q := Function.update (plain P) j q
      have hQ : ∀ l ≠ j, Q l = plain P l := fun l hl => Function.update_of_ne hl _ _
      refine ⟨Q, ?_, ?_⟩
      · rw [← add_zero (edgeBag Q)]
        apply sum_balance (fun l => (plain P l).edges) (fun l => (Q l).edges) j 0 {s(v, x)}
        · intro l hl; rw [hQ l hl]
        · simpa [Q, htip] using he
      · apply sum_balance (fun l => (plain P l).ends) (fun l => (Q l).ends) j {x} {v}
        · intro l hl; rw [hQ l hl]
        · simpa [Q, htip] using ends_balance hq ho
  | succ n ih =>
    cases h with
    | @cons m x y z ha hs =>
      obtain ⟨⟨j, b⟩, htip, hfirst⟩ := ha
      change ((P j).toPiece).endpoint b = x at htip
      obtain ⟨q, hq, hrest, he⟩ := (P j).rotate b hfirst (htip ▸ hx)
      let P' := Function.update P j q
      have hP' : ∀ l ≠ j, P' l = P l := fun l hl => Function.update_of_ne hl _ _
      have he' : edgeBag (plain P') + {s(v, y)} = edgeBag (plain P) + {s(v, x)} := by
        apply sum_balance (fun l => (plain P l).edges) (fun l => (plain P' l).edges) j
        · exact fun l hl => congrArg (fun t : PivotPiece G v => t.toPiece.edges) (hP' l hl)
        · simpa [plain, P', htip] using he
      have hb' : endBag (plain P') + {x} = endBag (plain P) + {y} := by
        apply sum_balance (fun l => (plain P l).ends) (fun l => (plain P' l).ends) j
        · exact fun l hl => congrArg (fun t : PivotPiece G v => t.toPiece.ends) (hP' l hl)
        · simpa [plain, P', htip] using ends_balance hq (fun c hc => (hrest c hc).1)
      have hgood := nodup_of_swap hn hm he'
      have hslots (s : I × Bool) (hne : s ≠ (j, b)) :
          tip P' s = tip P s ∧ attach P' s = attach P s := by
        rcases s with ⟨l, c⟩
        change (P' l).toPiece.endpoint c = (P l).toPiece.endpoint c ∧ (P' l).first c = (P l).first c
        by_cases hl : l = j
        · subst l
          have hc : c ≠ b := fun hc => hne (hc ▸ rfl)
          simpa [P'] using hrest c hc
        · rw [hP' l hl]
          exact ⟨rfl, rfl⟩
      have hyx : y ≠ x := fun e => no_arc_to_missing hm ⟨(j, b), htip, e ▸ hfirst⟩
      have hs' : Steps (Arc P') n y z := by
        apply hs.map_avoiding hyx (fun _ => no_arc_to_missing hm)
        intro a d hax hd
        obtain ⟨s, hsa, hsd⟩ := hd
        have hne : s ≠ (j, b) := by
          rintro rfl
          exact hax (hsa.symm.trans htip)
        exact ⟨s, (hslots s hne).1.trans hsa, (hslots s hne).2.trans hsd⟩
      have hz' : Stop P' z := by
        obtain ⟨s, ht, ho⟩ := hz
        have hne : s.1 ≠ j := by
          intro heq
          exact (PivotPiece.first_spec _ hfirst).2.2 (heq ▸ ho)
        refine ⟨s, ?_, ?_⟩
        · change (P' s.1).toPiece.endpoint s.2 = z
          rw [hP' s.1 hne]
          exact ht
        · rw [hP' s.1 hne]
          exact ho
      obtain ⟨Q, hEQ, hBQ⟩ := ih P' hs' hz' (PivotPiece.first_spec _ hfirst).1 hgood.1 hgood.2
      refine ⟨Q, hEQ.trans he', ?_⟩
      apply add_right_cancel (b := ({y} : Multiset V))
      calc
        _ = (endBag Q + {y}) + {x} := by ac_rfl
        _ = (endBag (plain P') + {v}) + {x} := by rw [hBQ]
        _ = (endBag (plain P') + {x}) + {v} := by ac_rfl
        _ = _ := by rw [hb']; ac_rfl

open scoped Classical in
/-- Add a missing edge, moving one endpoint from `x` to `v`, if `x` has more endpoints
than there are vertices with no endpoints. The number of pieces is unchanged. -/
theorem extend_edge [Fintype V] (P : I → Piece G) {v x : V} (hx : G.Adj v x)
    (hn : (edgeBag P).Nodup) (hm : s(v, x) ∉ edgeBag P)
    (hc : (Finset.univ.filter (fun y => endpointCount P y = 0)).card < endpointCount P x) :
    ∃ Q : I → Piece G, edgeBag Q = edgeBag P + {s(v, x)} ∧
      endBag Q + {x} = endBag P + {v} := by
  classical
  have hex (j : I) : ∃ q : PivotPiece G v, q.toPiece = P j := PivotPiece.exists_toPiece _
  choose W hW using hex
  have hp : plain W = P := funext hW
  rw [← hp] at hn hm hc ⊢
  obtain ⟨n, y, h, hy⟩ := exists_stop W hx hn hm hc
  exact complete_chain n W h hy hx hn hm

end Erdos184.Paths
