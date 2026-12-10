import Submission.Bounds
import Submission.RadiusWitness
import Submission.Radial
import Submission.ColorPatch

/-!
# A finite obstruction to non-three-colorability

If all sufficiently small restrictions admit cuts with fewer than `t` exceptional
edges, for every `t ≥ 2`, then a tentative two-coloring can be repaired within a
bounded distance of its exceptional edges using one additional color.
-/

namespace Erdos74Counterexample

open SimpleGraph

universe u
variable {V : Type u}

noncomputable section

/-- Absence of all of the bounded finite cut obstructions. -/
def Sparse [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∀ S : Finset V, S.card ≤ threshold t →
    CutBound (onSet G S) (t - 1)

theorem CutBound.mono_left [Fintype V] {G H : SimpleGraph V}
    (hGH : G ≤ H) {k : ℕ} (h : CutBound H k) : CutBound G k := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, (Finset.card_le_card (badEdges_mono hGH p)).trans hp⟩

theorem CutBound.mono [Fintype V] {G : SimpleGraph V} {k l : ℕ}
    (h : CutBound G k) (hkl : k ≤ l) : CutBound G l := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, hp.trans hkl⟩

theorem Sparse.restrict [Fintype V] {G : SimpleGraph V} (hG : Sparse G)
    (U : Finset V) : Sparse (onSet G U) := by
  intro t ht S hS
  apply CutBound.mono_left (G := onSet (onSet G U) S) (H := onSet G S) _ (hG t ht S hS)
  intro v w h
  exact ⟨h.1.1, h.2⟩

/-- In a bounded-radius graph the absence of a finite certificate improves the cut. -/
theorem cutBound_of_sparse_cover [Fintype V] (G : SimpleGraph V) (hG : Sparse G)
    (t : ℕ) (ht : 2 ≤ t) (S : Finset V) (hS : S.card ≤ 2 * t)
    (cover : ∀ v, (∃ w, G.Adj v w) → Near G S (radius t) v) :
    CutBound G (t - 1) := by
  by_contra hnot
  have hlocal : ∀ E : Finset (Sym2 V), E.card < t →
      ∃ T : Finset V, T.card ≤ 1000 * (t + 1) * (radius t + 1) ∧
        ¬ (onSet (G.deleteEdges (E : Set (Sym2 V))) T).Colorable 2 := by
    intro E hE
    apply exists_small_noncolorable_onSet_after_deleteEdges G S (radius t) t cover hS E hE
    intro hcolor
    apply hnot
    exact (cutBound_iff_exists_deleteEdges_colorable G (t - 1)).2
      ⟨E, by omega, hcolor⟩
  obtain ⟨T, hT, hbad⟩ := finite_obstruction_extraction G t
    (1000 * (t + 1) * (radius t + 1)) (by omega) hlocal
  exact hbad (hG t ht T (hT.trans (certificateBound_le_threshold t)))

private theorem colorIncl_ne_two (c : Fin 2) : colorIncl c ≠ (2 : Fin 3) := by
  intro h
  have he := congrArg (fun x : Fin 3 => x.val) h
  change c.val = 2 at he
  have := c.isLt
  omega

/-- A single exceptional edge can be repaired by recoloring one of its endpoints. -/
theorem repair_one_edge [Fintype V] (G : SimpleGraph V) (p : V → Fin 2)
    (hp : (badEdges G p).card ≤ 1) (r : ℕ) :
    ∃ c : V → Fin 3, Proper₃ G c ∧
      ∀ v, ¬ Near G (ends (badEdges G p)) r v → c v = colorIncl (p v) := by
  classical
  by_cases hne : (badEdges G p).Nonempty
  · obtain ⟨e, he⟩ := hne
    induction e using Sym2.inductionOn with
    | hf x y =>
      let c : V → Fin 3 := fun v => if v = x then 2 else colorIncl (p v)
      refine ⟨c, ?_, ?_⟩
      · intro v w hvw
        by_cases hv : v = x
        · subst v
          have hw : w ≠ x := hvw.ne.symm
          simpa [c, hw] using (colorIncl_ne_two (p w)).symm
        · by_cases hw : w = x
          · subst w
            simpa [c, hv] using colorIncl_ne_two (p v)
          · simp only [c, if_neg hv, if_neg hw, ne_eq, colorIncl_eq_iff]
            intro hpvw
            have hbad : s(v,w) ∈ badEdges G p := (mem_badEdges G p v w).2 ⟨hvw, hpvw⟩
            have heq : s(x,y) = s(v,w) := (Finset.card_le_one.mp hp) _ he _ hbad
            have hx : x ∈ s(v,w) := heq ▸ Sym2.mem_mk_left x y
            simp only [Sym2.mem_iff] at hx
            rcases hx with hx | hx
            · exact hv hx.symm
            · exact hw hx.symm
      · intro v hfar
        have hv : v ≠ x := by
          intro h
          subst v
          exact hfar ⟨x, left_mem_ends he, .nil, by simp⟩
        simp [c, hv]
  · refine ⟨fun v => colorIncl (p v), ?_, fun _ _ => rfl⟩
    intro v w hvw heq
    apply hne
    exact ⟨s(v,w), (mem_badEdges G p v w).2 ⟨hvw, colorIncl_injective heq⟩⟩

/-- The localized induction, uniformly for every graph on the finite ambient type. -/
theorem localized_three_coloring [Fintype V] (t : ℕ) :
    ∀ (G : SimpleGraph V), Sparse G → ∀ (p : V → Fin 2), (badEdges G p).card = t →
      ∃ c : V → Fin 3, Proper₃ G c ∧
        ∀ v, ¬ Near G (ends (badEdges G p)) (radius t) v → c v = colorIncl (p v) := by
  classical
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro G hG p ht
    by_cases hsmall : t ≤ 1
    · exact repair_one_edge G p (ht ▸ hsmall) (radius t)
    have ht2 : 2 ≤ t := by omega
    let S := ends (badEdges G p)
    let r := radius t
    let cap := r + 1
    let level := radial G S cap
    let U := radialBall G S cap r
    let H := onSet G U
    have hScard : S.card ≤ 2 * t := by
      dsimp [S]
      simpa [ht] using card_ends_le (badEdges G p)
    have hH : Sparse H := hG.restrict U
    have hcover : ∀ v, (∃ w, H.Adj v w) → Near H S (radius t) v :=
      radialBall_cover G S cap r (by dsimp [cap]; omega)
    obtain ⟨q, hq⟩ := cutBound_of_sparse_cover H hH t ht2 S hScard hcover
    let i := (badEdges H q).card
    have hit : i < t := by dsimp [i]; omega
    obtain ⟨c, hc, hcq⟩ := ih i hit H hH q rfl
    let S' := ends (badEdges H q)
    have hS'card : S'.card ≤ 2 * i := card_ends_le (badEdges H q)
    obtain ⟨a, ha, har, hsep⟩ := exists_annulus_avoiding_of_card_le S' level
      (radius i) r i hS'card (radius_annulus_room hit)
    have hin {v : V} (hv : level v ≤ r) : v ∈ U :=
      (mem_radialBall G S cap r v).2 hv
    have hlevel : ∀ ⦃v w⦄, G.Adj v w →
        level v ≤ level w + 1 ∧ level w ≤ level v + 1 :=
      fun _ _ h => radial_adj_bounds G S cap h
    have hpouter : ∀ ⦃v w⦄, G.Adj v w → a ≤ level v → a ≤ level w → p v ≠ p w := by
      intro v w hvw hv hw heq
      have hvmem : v ∈ S := left_mem_ends ((mem_badEdges G p v w).2 ⟨hvw, heq⟩)
      have hz : level v = 0 := radial_eq_zero_of_mem G S cap hvmem
      omega
    have hqann : ∀ ⦃v w⦄, G.Adj v w →
        a ≤ level v → level v ≤ a + 3 →
        a ≤ level w → level w ≤ a + 3 → q v ≠ q w := by
      intro v w hvw hv hva hw hwa heq
      have hHw : H.Adj v w := ⟨hvw, hin (by omega), hin (by omega)⟩
      have hvmem : v ∈ S' := left_mem_ends ((mem_badEdges H q v w).2 ⟨hHw, heq⟩)
      have hd := hsep v hvmem (level v) hv hva
      simp at hd
    have hcinner : ∀ ⦃v w⦄, G.Adj v w → level v ≤ a → level w ≤ a → c v ≠ c w := by
      intro v w hvw hv hw
      exact hc ⟨hvw, hin (by omega), hin (by omega)⟩
    have hcann : ∀ v, a ≤ level v → level v ≤ a + 3 → c v = colorIncl (q v) := by
      intro v hv hva
      apply hcq v
      apply not_near_of_radial_dist_of_le (onSet_le G U) S S' cap (radius i)
      intro s hs
      exact hsep s hs (level v) hv hva
    obtain ⟨d, hd, hdout⟩ := splice G level p q c a hlevel hpouter hqann hcinner hcann
    refine ⟨d, hd, ?_⟩
    intro v hfar
    apply hdout v
    have hl : r < level v := lt_radial_succ_of_not_near hfar
    omega

/-- Every finite graph with none of the bounded cut obstructions is three-colorable. -/
theorem sparse_colorable_three [Fintype V] (G : SimpleGraph V) (hG : Sparse G) :
    G.Colorable 3 := by
  let p : V → Fin 2 := fun _ => 0
  obtain ⟨c, hc, _⟩ := localized_three_coloring (badEdges G p).card G hG p rfl
  exact ⟨Coloring.mk c (fun h => hc h)⟩

end
end Erdos74Counterexample
