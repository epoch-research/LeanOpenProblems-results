import Submission.E713.PortPanelsLow
import Submission.E713.PortPoorBudget

/-! # The finite panel estimates

`panelData` packages the absent macro relation and the primaries whose whole
secondary off-diagonal lies in it. This file brings its sharp poor-dart charge,
its bad-weight bound and its omitted-pair bound into a single import. -/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V]

/-- Sharp finite budget. The two sorts of charges at the same unoriented poor edge
are paid *together* by `sharp_poor_budget`; `PoorDarts` counts both orientations.
Only actual edges must have codegree below the macro threshold. -/
theorem panel_mass_le (G : SimpleGraph V) (T k : ℕ) (hT : 16 ≤ T)
    (hedge : ∀ a b, G.Adj a b → C G a b < T) :
    (panelData G T k).mass ≤ 3*PoorDarts G + k*(panelData G T k).A.card := by
  apply sharp_poor_budget G (panelA G T k) k
  rintro ⟨a,b⟩ hp
  obtain ⟨hab,hs,hnlive,_⟩ := mem_panelA.mp hp
  refine ⟨hab,hT.trans hs,fun h => (hedge a b h).not_ge hs,le_of_lt (lt_of_not_ge ?_)⟩
  exact fun he => hnlive (mem_filter.mpr ⟨mem_univ _,hab,hs,he⟩)

/-- Variant with only the per-label macro partner bound in the error term. -/
theorem panel_mass_le_of_near (G : SimpleGraph V) (T k B : ℕ) (hT : 16 ≤ T)
    (hedge : ∀ a b, G.Adj a b → C G a b < T) (hB : ∀ v, (nearF G v T).card ≤ B) :
    (panelData G T k).mass ≤ 3*PoorDarts G + k*(Fintype.card V * B) :=
  (panel_mass_le G T k hT hedge).trans <| Nat.add_le_add_left (Nat.mul_le_mul_left _ (panel_A_card_le G T k B hB)) _

end E713.Port
