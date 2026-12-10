import Submission.Common

/-!
# Pointwise interpolation and multiscale three-coloring

All colors are natural numbers: the two-color palette is `0, 1`, and the
additional color is `2`. No finiteness assumption is imposed on the vertex type.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

set_option maxHeartbeats 400000

/-- The pointwise four-region interpolation, with `t` the level of a vertex. -/
def annularColor (r t a b c : ℕ) : ℕ :=
  if t ≤ r + 1 then c
  else if t = r + 2 then (if a = 1 ∧ b = 0 then 2 else a)
  else if t = r + 3 then (if a = 1 ∧ b = 0 then 2 else b)
  else b

lemma annularColor_lt_three {r t a b c : ℕ}
    (ha : a < 2) (hb : b < 2) (hc : c < 3) :
    annularColor r t a b c < 3 := by
  unfold annularColor
  split_ifs <;> omega

lemma annularColor_eq_inner {r t a b c : ℕ} (h : t ≤ r + 1) :
    annularColor r t a b c = c := by
  simp [annularColor, h]

lemma annularColor_eq_outer {r t a b c : ℕ} (h : r + 4 ≤ t) :
    annularColor r t a b c = b := by
  have h₁ : ¬ t ≤ r + 1 := by omega
  have h₂ : t ≠ r + 2 := by omega
  have h₃ : t ≠ r + 3 := by omega
  simp [annularColor, h₁, h₂, h₃]

/-- The numerical edge table: the two binary states are coordinatewise
complementary, and an edge cannot skip a level. -/
lemma annularColor_ne {r x y ax ay bx byc cx cy : ℕ}
    (hax : ax < 2) (hay : ay < 2) (hbx : bx < 2) (hby : byc < 2)
    (ha : ax ≠ ay) (hb : bx ≠ byc) (hc : cx ≠ cy)
    (hxy : x ≤ y + 1) (hyx : y ≤ x + 1)
    (hcx : r + 1 ≤ x → cx = ax) (hcy : r + 1 ≤ y → cy = ay) :
    annularColor r x ax bx cx ≠ annularColor r y ay byc cy := by
  have hcx' : x < r + 1 ∨ cx = ax := (lt_or_ge x (r + 1)).imp_right hcx
  have hcy' : y < r + 1 ∨ cy = ay := (lt_or_ge y (r + 1)).imp_right hcy
  unfold annularColor
  split_ifs <;> omega

/-- Interpolate between two binary colorings off a deleted edge set. Deleted
edges are retained in the core, where the given proper three-coloring is kept.
The hypotheses and agreement conclusions need hold only on `s`. -/
theorem pointwise_interpolation
    (G : SimpleGraph V) (s : Set V) (T : Set (Sym2 V))
    (r : ℕ) (d a b c : V → ℕ)
    (ha : ValidOn (G.deleteEdges T) s 2 a)
    (hb : ValidOn (G.deleteEdges T) s 2 b)
    (hc : ValidOn G s 3 c)
    (hlip : ∀ ⦃v w⦄, v ∈ s → w ∈ s → G.Adj v w →
      d v ≤ d w + 1 ∧ d w ≤ d v + 1)
    (hzero : ∀ ⦃v w⦄, s(v, w) ∈ T → d v = 0 ∧ d w = 0)
    (hca : ∀ v ∈ s, r + 1 ≤ d v → c v = a v) :
    ∃ c' : V → ℕ, ValidOn G s 3 c' ∧
      (∀ v ∈ s, d v ≤ r + 1 → c' v = c v) ∧
      (∀ v ∈ s, r + 4 ≤ d v → c' v = b v) := by
  refine ⟨fun v => annularColor r (d v) (a v) (b v) (c v), ?_, ?_, ?_⟩
  · constructor
    · intro v
      exact annularColor_lt_three (ha.1 v) (hb.1 v) (hc.1 v)
    · intro v w hv hw hadj
      dsimp only
      by_cases ht : s(v, w) ∈ T
      · obtain ⟨hdv, hdw⟩ := hzero ht
        rw [annularColor_eq_inner (show d v ≤ r + 1 by omega),
          annularColor_eq_inner (show d w ≤ r + 1 by omega)]
        exact hc.2 hv hw hadj
      · have hJ : (G.deleteEdges T).Adj v w := deleteEdges_adj.mpr ⟨hadj, ht⟩
        exact annularColor_ne (ha.1 v) (ha.1 w) (hb.1 v) (hb.1 w)
          (ha.2 hv hw hJ) (hb.2 hv hw hJ) (hc.2 hv hw hadj)
          (hlip hv hw hadj).1 (hlip hv hw hadj).2 (hca v hv) (hca w hw)
  · intro v _ hv
    exact annularColor_eq_inner hv
  · intro v _ hv
    exact annularColor_eq_outer hv

/-- Repair a binary coloring after restoring at most one edge. Only a
level-zero vertex can change color. -/
theorem repair_one_edge
    (G : SimpleGraph V) (s : Set V) (E : Finset (Sym2 V))
    (d b : V → ℕ) (hcard : E.card ≤ 1)
    (hzero : ∀ ⦃v w⦄, s(v, w) ∈ E → d v = 0 ∧ d w = 0)
    (hb : ValidOn (G.deleteEdges (E : Set (Sym2 V))) s 2 b) :
    ∃ c : V → ℕ, ValidOn G s 3 c ∧
      (∀ v ∈ s, 0 < d v → c v = b v) := by
  classical
  by_cases hbad : ∃ v w, v ∈ s ∧ w ∈ s ∧ G.Adj v w ∧ b v = b w
  · obtain ⟨p, q, hp, hq, hpq, hpqb⟩ := hbad
    have hpqE : s(p, q) ∈ E := by
      by_contra hnot
      exact hb.2 hp hq (deleteEdges_adj.mpr ⟨hpq, hnot⟩) hpqb
    refine ⟨fun v => if v = p then 2 else b v, ?_, ?_⟩
    · constructor
      · intro v
        dsimp only
        split_ifs
        · omega
        · have := hb.1 v
          omega
      · intro v w hv hw hadj
        dsimp only
        by_cases hvp : v = p <;> by_cases hwp : w = p
        · exact False.elim (hadj.ne (hvp.trans hwp.symm))
        · simp only [if_pos hvp, if_neg hwp]
          have := hb.1 w
          omega
        · simp only [if_neg hvp, if_pos hwp]
          have := hb.1 v
          omega
        · simp only [if_neg hvp, if_neg hwp]
          apply hb.2 hv hw
          refine deleteEdges_adj.mpr ⟨hadj, ?_⟩
          intro he
          have heq : s(v, w) = s(p, q) :=
            Finset.card_le_one.mp hcard _ he _ hpqE
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
          · exact hvp h
          · exact hwp h
    · intro v _ hd
      have hvp : v ≠ p := by
        intro h
        have hpzero := (hzero hpqE).1
        subst v
        omega
      exact if_neg hvp
  · refine ⟨b, ⟨?_, ?_⟩, ?_⟩
    · intro v
      have := hb.1 v
      omega
    · intro v w hv hw hadj heq
      exact hbad ⟨v, w, hv, hw, hadj, heq⟩
    · intro v _ _
      rfl

/-- Glue a repaired coloring on `s` to a binary coloring elsewhere. All deleted
edges are internal to `s`, and the two colorings agree at the inner endpoint of
every edge crossing its boundary. -/
theorem glue_colorings
    (G : SimpleGraph V) (s t : Set V) (T : Set (Sym2 V)) (a c : V → ℕ)
    (ha : ValidOn (G.deleteEdges T) t 2 a)
    (hc : ValidOn G s 3 c)
    (hend : ∀ ⦃v w⦄, s(v, w) ∈ T → v ∈ s ∧ w ∈ s)
    (hboundary : ∀ ⦃v w⦄, G.Adj v w → v ∈ s → w ∉ s → c v = a v) :
    ∃ c' : V → ℕ, ValidOn G t 3 c' ∧
      (∀ v ∈ s, c' v = c v) ∧ (∀ v ∉ s, c' v = a v) := by
  classical
  refine ⟨fun v => if v ∈ s then c v else a v, ?_, ?_, ?_⟩
  · constructor
    · intro v
      dsimp only
      split_ifs
      · exact hc.1 v
      · have := ha.1 v
        omega
    · intro v w hv hw hadj
      dsimp only
      by_cases hvs : v ∈ s <;> by_cases hws : w ∈ s
      · simp only [if_pos hvs, if_pos hws]
        exact hc.2 hvs hws hadj
      · simp only [if_pos hvs, if_neg hws]
        rw [hboundary hadj hvs hws]
        exact ha.2 hv hw (deleteEdges_adj.mpr ⟨hadj, fun he => hws (hend he).2⟩)
      · simp only [if_neg hvs, if_pos hws]
        rw [hboundary hadj.symm hws hvs]
        exact ha.2 hv hw (deleteEdges_adj.mpr ⟨hadj, fun he => hvs (hend he).1⟩)
      · simp only [if_neg hvs, if_neg hws]
        exact ha.2 hv hw (deleteEdges_adj.mpr ⟨hadj, fun he => hvs (hend he).1⟩)
  · intro v hv
    exact if_pos hv
  · intro v hv
    exact if_neg hv

/-- The radii used in the multiscale collar invariant. -/
def colorRadius (j : ℕ) : ℕ := 6 * j + 4

/-- Every binary coloring at scale `j` can be repaired to a three-coloring of
`G` on `U j`, without changing the prescribed outer collar. -/
theorem multiscale_coloring_invariant
    (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V))
    (U : ℕ → Set V) (d : ℕ → V → ℕ)
    (hE : ∀ j, E j ⊆ E (j + 1))
    (hU : ∀ j, U j ⊆ U (j + 1))
    (hE0 : (E 0).card ≤ 1)
    (hlip : ∀ j ⦃v w⦄, G.Adj v w → d j v ≤ d j w + 1 ∧ d j w ≤ d j v + 1)
    (hprev : ∀ j v, v ∈ U j → d (j + 1) v ≤ colorRadius j)
    (hcross : ∀ j ⦃v w⦄, G.Adj v w → v ∈ U j → w ∉ U j →
      colorRadius j ≤ d j v)
    (hend : ∀ j ⦃v w⦄, s(v, w) ∈ E j →
      v ∈ U j ∧ w ∈ U j ∧ d j v = 0 ∧ d j w = 0)
    (hlocal : ∀ j, ColorOn (G.deleteEdges (E j : Set (Sym2 V))) (U (j + 1)) 2) :
    ∀ j (b : V → ℕ), ValidOn (G.deleteEdges (E j : Set (Sym2 V))) (U j) 2 b →
      ∃ c : V → ℕ, ValidOn G (U j) 3 c ∧
        (∀ v ∈ U j, colorRadius j - 2 ≤ d j v → c v = b v) := by
  intro j
  induction j with
  | zero =>
    intro b hb
    obtain ⟨c, hc, hagree⟩ := repair_one_edge G (U 0) (E 0) (d 0) b hE0
      (fun {_ _} he => ⟨(hend 0 he).2.2.1, (hend 0 he).2.2.2⟩) hb
    refine ⟨c, hc, ?_⟩
    intro v hv hd
    apply hagree v hv
    dsimp only [colorRadius] at hd
    omega
  | succ j ih =>
    intro b hb
    obtain ⟨a, ha⟩ := hlocal j
    obtain ⟨c, hc, hagree⟩ := ih a (ha.mono le_rfl (hU j))
    obtain ⟨c₀, hc₀, _, hout⟩ := glue_colorings G (U j) (U (j + 1))
      (E j : Set (Sym2 V)) a c ha hc
      (fun {_ _} he => ⟨(hend j he).1, (hend j he).2.1⟩)
      (fun {_ _} hadj hv hw => hagree _ hv (by
        have := hcross j hadj hv hw
        omega))
    have hca : ∀ v ∈ U (j + 1), colorRadius j + 1 ≤ d (j + 1) v → c₀ v = a v := by
      intro v _ hd
      apply hout v
      intro hv
      have := hprev j v hv
      omega
    have ha' : ValidOn (G.deleteEdges (E (j + 1) : Set (Sym2 V))) (U (j + 1)) 2 a :=
      ha.mono (G.deleteEdges_anti (fun _ he => hE j he)) Set.Subset.rfl
    obtain ⟨c', hc', _, houter⟩ := pointwise_interpolation G (U (j + 1))
      (E (j + 1) : Set (Sym2 V)) (colorRadius j) (d (j + 1)) a b c₀ ha' hb hc₀
      (fun {_ _} _ _ hadj => hlip (j + 1) hadj)
      (fun {_ _} he => ⟨(hend (j + 1) he).2.2.1, (hend (j + 1) he).2.2.2⟩) hca
    refine ⟨c', hc', ?_⟩
    intro v hv hd
    apply houter v hv
    dsimp only [colorRadius] at hd ⊢
    omega

/-- Abstract multiscale coloring lemma. A global binary coloring after deleting
the edges at any one scale extends, after repair, to a global three-coloring.
Successive inclusions suffice for both monotonicity assumptions. -/
theorem multiscale_coloring
    (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V))
    (U : ℕ → Set V) (d : ℕ → V → ℕ)
    (hE : ∀ j, E j ⊆ E (j + 1))
    (hU : ∀ j, U j ⊆ U (j + 1))
    (hE0 : (E 0).card ≤ 1)
    (hlip : ∀ j ⦃v w⦄, G.Adj v w → d j v ≤ d j w + 1 ∧ d j w ≤ d j v + 1)
    (hprev : ∀ j v, v ∈ U j → d (j + 1) v ≤ colorRadius j)
    (hcross : ∀ j ⦃v w⦄, G.Adj v w → v ∈ U j → w ∉ U j →
      colorRadius j ≤ d j v)
    (hend : ∀ j ⦃v w⦄, s(v, w) ∈ E j →
      v ∈ U j ∧ w ∈ U j ∧ d j v = 0 ∧ d j w = 0)
    (hlocal : ∀ j, ColorOn (G.deleteEdges (E j : Set (Sym2 V))) (U (j + 1)) 2)
    (m : ℕ) (hglobal : ColorOn (G.deleteEdges (E m : Set (Sym2 V))) Set.univ 2) :
    ColorOn G Set.univ 3 := by
  obtain ⟨b, hb⟩ := hglobal
  obtain ⟨c, hc, hagree⟩ := multiscale_coloring_invariant G E U d
    hE hU hE0 hlip hprev hcross hend hlocal m b
    (hb.mono le_rfl (Set.subset_univ _))
  obtain ⟨c', hc', _, _⟩ := glue_colorings G (U m) Set.univ
    (E m : Set (Sym2 V)) b c hb hc
    (fun {_ _} he => ⟨(hend m he).1, (hend m he).2.1⟩)
    (fun {_ _} hadj hv hw => hagree _ hv (by
      have := hcross m hadj hv hw
      omega))
  exact ⟨c', hc'⟩

end Erdos74Proof
