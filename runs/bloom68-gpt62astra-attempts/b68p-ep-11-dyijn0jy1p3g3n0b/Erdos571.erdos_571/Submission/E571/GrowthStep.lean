import Submission.E571.Fiber

/-! # Strict growth of a decorated flag

`Growth.rare_flagEvent_of_growth` gives an explicit threshold: pay the
maximum successor threshold plus the roles of one row. Only after fixing
this budget do we choose a path test for the desired error. The two fiber
bounds can depend on that test; the old ampleness threshold cannot.
-/
noncomputable section
open SimpleGraph Function Finset Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper.Kernel.Growth
variable {K : Kernel} {k : ℕ} {I S : Finset K.A} {v u : K.A} {σ : K.A → K.A}
variable {β : ℝ} {H : HostSeq β} (g : K.Growth I S v u)
include g

/-- The quantitative threshold version. Each child and each successor is
tested at its own threshold on its own frame, without conditioning on the
component found by either selection. -/
theorem rare_flagEvent_of_growth (hk : 2 ≤ k) (hI : K.Region I) (hσ : K.Decoration I σ)
    (hcut : ((S.card - 1 : ℕ) : ℝ) ≤ β * K.sideEdges k S)
    (selection : HasSelection (K.side k S)) (paths : K.PathTests k H S)
    (n : K.GrowthChild S v → ℕ) (lower : ∀ J : K.GrowthChild S v,
      H.Rare (K.GraphOn k (K.frame k J.val id)) (fun i => K.FlagEvent k J.val id (H.G i) (n J)))
    (m : K.GrowthPart S v → ℕ) (higher : ∀ J : K.GrowthPart S v,
      H.Rare (K.GraphOn k (K.frame k (I ∪ J.val) (K.shift σ v u)))
        (fun i => K.FlagEvent k (I ∪ J.val) (K.shift σ v u) (H.G i) (m J))) :
    H.Rare (K.GraphOn k (K.frame k I σ))
      (fun i => K.FlagEvent k I σ (H.G i) (univ.sup m + Nat.card (K.Role k))) := by
  classical
  let L := univ.sup m + Nat.card (K.Role k)
  have budget (J) : m J + Nat.card (K.Role k) ≤ L := Nat.add_le_add_right (le_sup (mem_univ J)) _
  let F := K.GraphOn k (K.frame k I σ)
  let T := K.GraphOn k (K.side k S)
  let E := K.GraphOn k (K.extended k I σ S v u)
  let old (i : ℕ) := K.FlagEvent k I σ (H.G i) L
  have frameTree : F.IsTree := K.frame_isTree (by omega) hI σ
  have sideTree : T.IsTree := K.side_isTree (by omega) g.boundary
  have extTree : E.IsTree := g.extended_isTree hk hI σ
  -- These deletions cost o(1), including the union over *all* possible successors.
  let bad (i : ℕ) (q : ↥(K.extended k I σ S v u) → H.V i) :=
    ¬Injective q ∨ g.ChildEvent n (H.G i) (q ∘ g.sideCopy hk σ) ∨ g.SuccessorEvent hk hσ m (H.G i) q
  have child := H.rare_lift sideTree extTree (g.sideCopy hk σ) (g.rare_any_child H (by omega) n lower)
  have successor := g.rare_any_successor H hk hI hσ m higher
  have rareBad : H.Rare E bad := H.rare_or E (H.rare_noninjective extTree) (H.rare_or E child successor)
  -- Budget the only non-vanishing deletion on the lifted tree, not just on the side.
  apply (H.rare_iff F old).mpr
  intro ε hε
  let A := (H.K : ℝ) ^ (Nat.card ↥(K.extended k I σ S v u) - Nat.card ↥(K.side k S))
  have hA : 0 ≤ A := pow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨B, pathOK, loss, inj, closes⟩ := paths (ε / 2 / (A + 1)) (by positivity)
  let sideOK (i : ℕ) := g.SideKept n (H.G i) (pathOK i)
  let good (i : ℕ) := g.ExtKept hk hσ m L (H.G i) (sideOK i)
  obtain ⟨D, first⟩ := g.exists_firstFiber_bound selection closes n inj
  obtain ⟨C, fibers⟩ := g.exists_envFiber_bound (P := sideOK) (B := B) selection
    (fun i b hb rows pin pass => closes i b hb rows pin (fun j => (pass j).1)) hk hσ m budget first
  have rareGood := g.env_rare H good hk hI C hcut fibers
  have rest := H.rare_or E rareGood rareBad
  -- Add back every deletion. The lower lift bound compares the original old
  -- count to its full preimage, so this comparison loses no mass factor.
  let pathBad (i : ℕ) (q : ↥(K.extended k I σ S v u) → H.V i) := ¬pathOK i (q ∘ g.sideCopy hk σ)
  filter_upwards [loss, (H.rare_iff E _).mp rest (ε / 2) (half_pos hε)] with i hp hr
  have hpath : H.mass E pathBad i < ε / 2 := by
    have lift := (H.mass_lift_bounds sideTree extTree (g.sideCopy hk σ) (fun j f => ¬pathOK j f) i).2
    have cost := (lt_div_iff₀ (show 0 < A + 1 by positivity)).mp hp
    have nn := H.mass_nonneg T (fun j f => ¬pathOK j f) i
    change H.mass E pathBad i ≤ A * _ at lift
    linarith
  have cover (q : E →g H.G i) (ho : old i (q ∘ K.oldFrameCopy k I σ S v u)) :
      (good i q ∨ bad i q) ∨ pathBad i q := by
    by_cases hb : bad i q
    · exact .inl (.inr hb)
    by_cases hp : pathOK i (q ∘ g.sideCopy hk σ)
    · exact .inl (.inl ⟨ho, by_contra fun h => hb (.inl h),
        ⟨hp, fun h => hb (.inr (.inl h))⟩, fun h => hb (.inr (.inr h))⟩)
    · exact .inr hp
  calc
    H.mass F old i ≤ H.mass E (fun j q => old j (q ∘ K.oldFrameCopy k I σ S v u)) i :=
      (H.mass_lift_bounds frameTree extTree (K.oldFrameCopy k I σ S v u) old i).1
    _ ≤ H.mass E (fun j q => (good j q ∨ bad j q) ∨ pathBad j q) i := H.mass_mono E i cover
    _ ≤ H.mass E (fun j q => good j q ∨ bad j q) i + H.mass E pathBad i := H.mass_or_le E _ _ i
    _ < ε := (add_lt_add hr hpath).trans_eq (add_halves ε)

/-- Strict-growth induction step: ordinary smaller-side tests missing the
first cell, and all strictly larger shifted tests through it, suffice for
rarity on the old decorated frame. -/
theorem flagRare_of_growth (hk : 2 ≤ k) (hI : K.Region I) (hσ : K.Decoration I σ)
    (hcut : ((S.card - 1 : ℕ) : ℝ) ≤ β * K.sideEdges k S)
    (selection : HasSelection (K.side k S)) (paths : K.PathTests k H S)
    (lower : ∀ J, K.Region J → J ⊆ S → v ∉ J → K.FlagRare k H J id)
    (higher : ∀ J : K.GrowthPart S v, K.FlagRare k H (I ∪ J.val) (K.shift σ v u)) :
    K.FlagRare k H I σ := by
  classical
  choose m hm using higher
  refine ⟨univ.sup m + Nat.card (K.Role k), ?_⟩
  choose n hn using fun J : K.GrowthChild S v => lower J.val J.prop.1 J.prop.2.1 J.prop.2.2
  exact g.rare_flagEvent_of_growth hk hI hσ hcut selection paths n hn m hm

end Erdos571.Upper.Kernel.Growth
