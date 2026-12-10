import Submission.Route713.ShadowAPI

/-!
# A strong flat from a safe ordered quadrangle

All common-neighbor identifications below use the local `Clean` certificates of
this quadrangle; no linearity of the host graph is assumed.
-/

namespace Route713.Robust
open SimpleGraph NonFano

variable {V : Type*} {G : SimpleGraph V}

/-! ## The three pairings of four corners

A side is addressed by `(m,b)`: `m` is one of the three partitions into two pairs,
`b` selects one of its sides. The small `decide` proofs below concern only the fixed
four indices, never the host graph.
-/

private abbrev I := Fin 4
private abbrev M := Fin 3
private abbrev S := M × Bool
private def lo (s : S) : I := (if s.2 then ![2,1,1] else ![0,0,0]) s.1
private def hi (s : S) : I := (if s.2 then ![3,3,2] else ![1,2,3]) s.1
private abbrev On (i : I) (s : S) := i = lo s ∨ i = hi s
private abbrev Exhaust (i j k l : I) := ∀ r : I, r = i ∨ r = j ∨ r = k ∨ r = l

private theorem spans_of {u : Corner V} {i j k l : I} (h : Exhaust i j k l) :
    Spans u (u i) (u j) (u k) (u l) := by
  intro r
  rcases h r with h | h | h | h <;> simp [h]

variable {u : Corner V}

private theorem pair_clean (H : Safe G u) {i j : I} (hn : i ≠ j) : Clean G (u i) (u j) := by
  obtain ⟨k,l,h⟩ := (by decide : ∀ i j : I, i ≠ j → ∃ k l, Exhaust i j k l) i j hn
  exact H.pair (spans_of h)

private noncomputable def side (G : SimpleGraph V) (u : Corner V) (s : S) : V :=
  cross G (u (lo s)) (u (hi s))

private theorem on_adj (H : Safe G u) {i : I} {s : S} (h : On i s) : G.Adj (u i) (side G u s) := by
  have hc := cross_spec (pair_clean H ((by decide : ∀ s : S, lo s ≠ hi s) s)).joined
  rcases h with rfl | rfl
  · exact hc.1
  · exact hc.2

private theorem adj_on (H : Safe G u) {i : I} {s : S} (ha : G.Adj (u i) (side G u s)) : On i s := by
  by_contra hn
  have ht := (by decide : ∀ (s : S) (i : I), ¬On i s → ∃ l, Exhaust (lo s) (hi s) i l) s i hn
  obtain ⟨l,hl⟩ := ht
  exact H.triple (spans_of hl) (on_adj H (.inl rfl)).symm (on_adj H (.inr rfl)).symm ha.symm

/-- Distinct sides of the same pairing are opposite. Across pairings they have
one common corner `i`, other endpoints `r` and `k`, and one unused corner `d`. -/
private theorem side_clean (H : Safe G u) {s t : S} (hne : s ≠ t) :
    Clean G (side G u s) (side G u t) := by
  by_cases hm : s.1 = t.1
  · have cov := (by decide : ∀ s t : S, s ≠ t → s.1 = t.1 →
        Exhaust (lo s) (hi s) (lo t) (hi t)) s t hne hm
    exact H.opp (spans_of cov) (on_adj H (.inl rfl)).symm (on_adj H (.inr rfl)).symm
      (on_adj H (.inl rfl)).symm (on_adj H (.inr rfl)).symm
  · obtain ⟨i,r,k,d,his,hrs,hit,hkt,cov⟩ := (by decide : ∀ s t : S, s.1 ≠ t.1 →
        ∃ i r k d : I, On i s ∧ On r s ∧ On i t ∧ On k t ∧ Exhaust i r k d) s t hm
    exact H.adjacent (spans_of cov) (on_adj H his).symm (on_adj H hrs).symm
      (on_adj H hit).symm (on_adj H hkt).symm

private theorem side_inj (H : Safe G u) : Function.Injective (side G u) := by
  intro s t he
  by_contra hst
  exact (side_clean H hst).joined.1 he

private noncomputable def diag (G : SimpleGraph V) (u : Corner V) (m : M) :=
  cross G (side G u (m,false)) (side G u (m,true))

private theorem diag_adj (H : Safe G u) (m : M) (b : Bool) :
    G.Adj (diag G u m) (side G u (m,b)) := by
  have hc := cross_spec (side_clean H (show (m,false) ≠ (m,true) by simp)).joined
  cases b
  · exact hc.1.symm
  · exact hc.2.symm

private theorem corner_ne_diag (H : Safe G u) (i : I) (m : M) : u i ≠ diag G u m := by
  intro he
  have h0 : On i (m,false) := adj_on H (he.symm ▸ diag_adj H m false)
  have h1 : On i (m,true) := adj_on H (he.symm ▸ diag_adj H m true)
  exact (by decide : ∀ (i : I) (m : M), On i (m,false) → ¬On i (m,true)) i m h0 h1

/-- A diagonal point is on no side of a different pairing. -/
private theorem diag_only (H : Safe G u) {m : M} {s : S}
    (ha : G.Adj (diag G u m) (side G u s)) : s.1 = m := by
  by_contra hn
  obtain ⟨i,hs,hm⟩ := (by decide : ∀ (s : S) (m : M), s.1 ≠ m → ∃ i, On i s ∧ On i (m,false)) s m hn
  have hne : s ≠ (m,false) := fun h => hn (congrArg Prod.fst h)
  exact corner_ne_diag H i m ((side_clean H hne).uniq (on_adj H hs).symm (on_adj H hm).symm
    ha.symm (diag_adj H m false).symm)

/-- Four pencil choices suffice: each corner is the unique common neighbor of its row
and column side. This handles *both* diagonal-join failure and diagonal adjacency. -/
private theorem diag_clean (H : Safe G u) {m n : M} (hne : m ≠ n) :
    Clean G (diag G u m) (diag G u n) := by
  apply H.grid _ (diag_adj H m false) (diag_adj H m true) (diag_adj H n false) (diag_adj H n true)
  intro i
  have which := (by decide : ∀ (m : M) (i : I), On i (m,false) ∨ On i (m,true))
  have det {b c : Bool} (h : On i (m,b)) (k : On i (n,c)) :
      u i = cross G (side G u (m,b)) (side G u (n,c)) := by
    have hst : (m,b) ≠ (n,c) := fun e => hne (congrArg Prod.fst e)
    exact (cross_eq (side_clean H hst) (on_adj H h).symm (on_adj H k).symm).symm
  rcases which m i with h | h <;> rcases which n i with k | k
  · exact .inl (det h k)
  · exact .inr (.inl (det h k))
  · exact .inr (.inr (.inl (det h k)))
  · exact .inr (.inr (.inr (det h k)))

/-- For a corner and a diagonal point their shared side is uniquely determined.
Choose the other corner on it, the opposite side, and two corners on that side. -/
private theorem mixed_clean (H : Safe G u) (i : I) (m : M) :
    Clean G (u i) (diag G u m) := by
  obtain ⟨b,j,hi',hj,cov⟩ := (by decide : ∀ (i : I) (m : M), ∃ b j, On i (m,b) ∧ On j (m,b) ∧
    Exhaust i j (lo (m,!b)) (hi (m,!b))) i m
  exact H.mixed (spans_of cov) (on_adj H hi') (diag_adj H m b) (on_adj H hj).symm
    (diag_adj H m (!b)) (on_adj H (.inl rfl)).symm (on_adj H (.inr rfl)).symm

private theorem clean_symm {a b : V} (h : Clean G a b) : Clean G b a := by
  obtain ⟨c, ha, hb⟩ := h.joined.2
  exact ⟨⟨h.joined.1.symm, c, hb, ha⟩, fun e => h.nonadj e.symm, h.uniq.symm⟩

/-! ## Transfer to the fixed ordinary-graph incidence table -/

private def pointId : Point → I ⊕ M
  | .p1 => .inl 0 | .p2 => .inl 1 | .p3 => .inl 2 | .p4 => .inl 3
  | .d1 => .inr 0 | .d2 => .inr 1 | .d3 => .inr 2

private def lineId : Line → S ⊕ Bool
  | .l12 => .inl (0,false) | .l34 => .inl (0,true)
  | .l13 => .inl (1,false) | .l24 => .inl (1,true)
  | .l14 => .inl (2,false) | .l23 => .inl (2,true)
  | .j12 => .inr false | .j13 => .inr true

private theorem pointId_inj : Function.Injective pointId :=
  fun {p q} => (by decide : ∀ p q, pointId p = pointId q → p = q) p q

private theorem lineId_inj : Function.Injective lineId :=
  fun {l k} => (by decide : ∀ l k, lineId l = lineId k → l = k) l k

private def other (b : Bool) : M := if b then 2 else 1

private def mark : I ⊕ M → S ⊕ Bool → Bool
  | .inl i, .inl s => decide (On i s)
  | .inl _, .inr _ => false
  | .inr m, .inl s => decide (s.1 = m)
  | .inr m, .inr b => decide (m = 0 ∨ m = other b)

/-- In a graph free of `NonFano.B`, a safe ordered corner has a Fano completion
with unique common neighbors on distinct point labels and on distinct side labels. -/
theorem strongFlat_of_safe (free : NonFano.B.Free G) (H : Safe G u) : StrongFlat G u := by
  let x : I ⊕ M → V := Sum.elim u (diag G u)
  let j (b : Bool) := cross G (diag G u 0) (diag G u (other b))
  let y : S ⊕ Bool → V := Sum.elim (side G u) j
  let P := x ∘ pointId
  let L := y ∘ lineId
  have hn (b : Bool) : (0 : M) ≠ other b := (by decide : ∀ b, (0 : M) ≠ other b) b
  have hj (b : Bool) : G.Adj (diag G u 0) (j b) ∧ G.Adj (diag G u (other b)) (j b) :=
    cross_spec (diag_clean H (hn b)).joined
  have sep (s : S) (b : Bool) : side G u s ≠ j b := by
    intro e
    have h0 : s.1 = 0 := diag_only H (e.symm ▸ (hj b).1)
    have h1 : s.1 = other b := diag_only H (e.symm ▸ (hj b).2)
    exact hn b (h0.symm.trans h1)
  have hx_clean (a b : I ⊕ M) (hne : a ≠ b) : Clean G (x a) (x b) := by
    rcases a with i | m <;> rcases b with k | n
    · exact pair_clean H (fun e => hne (congrArg Sum.inl e))
    · exact mixed_clean H i n
    · exact clean_symm (mixed_clean H k m)
    · exact diag_clean H (fun e => hne (congrArg Sum.inr e))
  have hxi : Function.Injective x := by
    intro a b he
    by_contra hn'
    exact (hx_clean a b hn').joined.1 he
  have hp : Function.Injective P := hxi.comp pointId_inj
  have hind (a b : I ⊕ M) : ¬ G.Adj (x a) (x b) := by
    by_cases he : a = b
    · subst b; exact G.irrefl
    · exact (hx_clean a b he).nonadj
  have rel (a : I ⊕ M) (b : S ⊕ Bool) (h : mark a b = true) : G.Adj (x a) (y b) := by
    rcases a with i | m <;> rcases b with s | c
    · exact on_adj H (of_decide_eq_true h)
    · exact Bool.noConfusion h
    · obtain ⟨k,b⟩ := s
      obtain rfl : k = m := of_decide_eq_true h
      exact diag_adj H k b
    · rcases (of_decide_eq_true h : m = 0 ∨ m = other c) with rfl | rfl
      · exact (hj c).1
      · exact (hj c).2
  have hI (p l) (h : Inc p l) : G.Adj (P p) (L l) :=
    rel _ _ ((by decide : ∀ p l, Inc p l → mark (pointId p) (lineId l) = true) p l h)
  have classify : ∀ a b : S ⊕ Bool, y a = y b → a = b ∨ a.isRight ∧ b.isRight := by
    rintro (s | a) (t | b) h
    · exact .inl (congrArg Sum.inl (side_inj H h))
    · exact (sep s b h).elim
    · exact (sep t a h.symm).elim
    · exact .inr ⟨rfl,rfl⟩
  have eq_info (l k : Line) (h : L l = L k) : l = k ∨ IsDiag l ∧ IsDiag k := by
    rcases classify _ _ h with he | ⟨ha,hb⟩
    · exact .inl (lineId_inj he)
    · have toDiag (l : Line) : (lineId l).isRight → IsDiag l := by cases l <;> simp [lineId, IsDiag]
      exact .inr ⟨toDiag l ha,toDiag k hb⟩
  refine ⟨P,L,?_,⟨hp,fun a b hab hnd h => (eq_info a b h).elim hab hnd,hI⟩,?_,?_,?_⟩
  · funext i; fin_cases i <;> rfl
  · by_contra unequal
    apply free (isContained_of_independent P L hp _ (fun p q => hind (pointId p) (pointId q)) hI)
    intro l k he
    rcases eq_info l k he with hk | ⟨hl,hk⟩
    · exact hk
    · have opts (l : Line) : IsDiag l → l = .j12 ∨ l = .j13 := by cases l <;> simp [IsDiag]
      rcases opts l hl with rfl | rfl <;> rcases opts k hk with rfl | rfl <;>
        first | rfl | exact (unequal he).elim | exact (unequal he.symm).elim
  · intro p q hpq
    exact (hx_clean (pointId p) (pointId q) (fun he => hpq (pointId_inj he))).uniq
  · intro i k hik hi hk
    have sideId (l : Line) (hl : ¬ IsDiag l) : ∃ s : S, lineId l = .inl s := by
      cases l <;> first | exact ⟨_, rfl⟩ | exact (hl trivial).elim
    obtain ⟨s, hs⟩ := sideId i hi
    obtain ⟨t, ht⟩ := sideId k hk
    have hst : s ≠ t := by
      rintro rfl
      exact hik (lineId_inj (hs.trans ht.symm))
    change Uniq G (y (lineId i)) (y (lineId k))
    rw [hs, ht]
    exact (side_clean H hst).uniq

end Route713.Robust
