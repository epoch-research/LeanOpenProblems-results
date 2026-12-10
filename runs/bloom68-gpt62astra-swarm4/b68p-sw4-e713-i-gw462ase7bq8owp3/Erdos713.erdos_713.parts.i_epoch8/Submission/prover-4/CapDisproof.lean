import Submission.CapMidSequence
import Submission.CapStability
import Submission.CapMidQuotient

/-! # The midpoint obstruction for one fixed bipartite forbidden graph

The midpoint sequence forced by a power law would contain full blowups of
near-peak quotients. Since the blowups are subgraphs of the original hosts,
they too are `H`-free. The quotient order obstruction rules them out.
-/

namespace Cap713
open SimpleGraph Filter

/-- The affine-peak lower coefficient does not persist across all midpoint orders. -/
theorem midpoint_gap : ¬ (∀ c : ℝ, c < Real.sqrt t / 2 → ∀ᶠ k : ℕ in atTop,
    c ≤ (extremalNumber (Mid k) H : ℝ) / (Mid k : ℝ) ^ (3 / 2 : ℝ)) := by
  intro hmid
  obtain ⟨k,G,hn,hfree,hρ,hbar,hop,hh⟩ := prepared_mid_sequence hmid
  obtain ⟨m,Y,f,hlift,hm,hsize,hpeak⟩ :=
    Stability.exists_full_quotient (by decide : 100000 ≤ t) G hn hρ hbar hop hh
  apply no_full_mid_quotient k m Y _ hm hsize hpeak
  intro i hcopy
  apply hfree i (hcopy.trans ?_)
  refine ⟨⟨⟨f i, ?_⟩,(f i).injective⟩⟩
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  exact hlift i x y h a b

end Cap713
