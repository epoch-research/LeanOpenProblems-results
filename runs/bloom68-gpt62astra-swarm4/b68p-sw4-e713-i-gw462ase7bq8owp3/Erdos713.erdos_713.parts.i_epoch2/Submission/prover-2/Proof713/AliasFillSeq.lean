import Submission.Proof713.AliasFill
import Submission.Proof713.AliasMix

/-! The loose branch on a (trimmed) near-extremal sequence. There is no
relative rate hypothesis among the defect, looseness scale, and order. The
finite completion consumes only constant room and a bounded closed-neighborhood
estimate; the latter follows here from the cap already used in `AliasMix`. -/
open Finset Function SimpleGraph Filter
open scoped Classical
noncomputable section
namespace Erdos713.AliasFill
open Alias Erdos713.Seq AliasLow

variable {n : ℕ → ℕ} (G : ∀ k, SimpleGraph (Fin (n k)))
    (hn : Tendsto n atTop atTop)
    (hden : Tendsto (fun k => density (G k)) atTop (nhds (Real.sqrt 2)))
    (hex : Rare (n := n) (fun k => exc (G k) 2) 2)
    (hd : ∀ᶠ k in atTop, ∀ v, ((nbr (G k) v).card : ℝ) ≤ 2*Real.sqrt (n k))

include hn hd in
lemma bRoom_eventually : ∀ᶠ k in atTop, BRoom (G k) := by
  filter_upwards [cap_eventually G hn hd, hn.eventually_ge_atTop (1000*1000)] with k hD hlarge
  apply bRoom_of_degree hD
  have hs : 1000 ≤ (n k).sqrt := Nat.le_sqrt.mpr hlarge
  have hs' := Nat.mul_le_mul_right (n k).sqrt hs
  have hn' := Nat.sqrt_le' (n k)
  simp only [sq] at hn'; simp only [nv,Fintype.card_fin,capD]; omega

include hn hden hex hd

/-- The loose branch can be applied on any subsequence: only indices meeting
the lower mass bound are tested. Every output is a copy of the ordinary graph. -/
theorem copy_when_large {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ k in atTop, η*(n k : ℝ)^2 ≤ (loose (G k) δ : ℝ) → Nonempty (H.Copy (G k)) := by
  filter_upwards [placement_when_large G hn hden hex hd hδ hη 122, bRoom_eventually G hn hd]
    with k hp hroom hm
  obtain ⟨P⟩ := hp hm; exact ⟨copyOfPlacement P le_rfl hroom⟩

theorem copy_eventually {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hm : ∀ᶠ k in atTop, η*(n k : ℝ)^2 ≤ (loose (G k) δ : ℝ)) :
    ∀ᶠ k in atTop, Nonempty (H.Copy (G k)) := hm.mp (copy_when_large G hn hden hex hd hδ hη)

/-- Output directly in the form needed for the critical twin/quotient branch. -/
theorem loose_rare_of_free (hf : ∀ᶠ k in atTop, H.Free (G k)) {δ : ℝ} (hδ : 0 < δ) :
    Rare (n := n) (fun k => loose (G k) δ) 2 := by
  apply tendsto_order.mpr; constructor
  · intro t ht; exact .of_forall (fun _ => ht.trans_le (by positivity))
  · intro η hη
    filter_upwards [copy_when_large G hn hden hex hd hδ hη,hf,hn.eventually_gt_atTop 0]
      with k hc hfree hpos
    have hmass : (loose (G k) δ : ℝ) < η*(n k : ℝ)^2 := lt_of_not_ge (fun hm => hfree (hc hm))
    exact (div_lt_iff₀ (sq_pos_of_pos (by exact_mod_cast hpos : (0 : ℝ) < n k))).mpr hmass

end Erdos713.AliasFill
