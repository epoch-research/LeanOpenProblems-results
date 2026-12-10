import Submission.BaseFinish713Peel
import Submission.BaseFinish713Charge
import Submission.BaseFinish713Gap
import Submission.OneSideExcellent713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Finite base contradiction at the missing orders

For `q = 3·2^j ≥ 10^160`, a common-neighbour-unique graph on **at most** `q²`
vertices with twice-edge count at least `(1-10⁻¹⁵⁰)q³` contains the detector in
its five-slot blowup. Excellence and the lift are both evaluated in the same
peeled graph, not in the induced graph used for the family gap. -/

namespace Erdos713.BaseFinish713
open SimpleGraph Finset PencilCharge OneSide
open scoped Classical

variable {V : Type*} [Fintype V]
local notation "δ" => (1 / 10^150 : ℝ)

/-- Finite missing-order theorem on an arbitrary finite vertex type, allowing isolates. -/
theorem near_core (j : ℕ) (hq : 10^160 ≤ 3*2^j) (B : SimpleGraph V) [Fintype B.edgeSet]
    (hcard : Fintype.card V ≤ (3*2^j)^2) (hu : CodegUnique B)
    (he : (1-δ)*((3:ℝ)*2^j)^3 ≤ 2*(B.edgeFinset.card : ℝ)) :
    Nonempty (OneSide.F.Copy (OneSide.blow B 5)) := by
  let q : ℕ := 3*2^j
  let Q : ℝ := q
  have hQ : 10^160 ≤ Q := by dsimp [Q,q]; exact_mod_cast hq
  have hQ₀ : 0 < Q := by linarith only [hQ]
  have hn : (Fintype.card V : ℝ) ≤ Q^2 := by dsimp [Q,q]; exact_mod_cast hcard
  have he₀ : (1-δ)*Q^3 ≤ 2*(B.edgeFinset.card : ℝ) := by simpa only [Q,q,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat] using he
  -- Remove low positive degrees *before* measuring missing partners.
  obtain ⟨G,hGB,hmin,hcost⟩ := peel_low B 767
  have hG : CodegUnique G := fun _ _ huv _ _ h₁ h₂ h₃ h₄ =>
    hu huv (hGB h₁) (hGB h₂) (hGB h₃) (hGB h₄)
  have hcost' : (B.edgeFinset.card : ℝ) ≤ G.edgeFinset.card + 767*(Fintype.card V : ℝ) := by
    exact_mod_cast hcost
  have hpaid : 2*767*Q^2 ≤ δ*Q^3 := by
    nlinarith only [mul_nonneg (show 0 ≤ δ*Q - 2*767 by linarith only [hQ]) (sq_nonneg Q)]
  have hd : (1-2*δ)*Q^3 ≤ ∑ v, (G.degree v : ℝ) := by
    rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [he₀,hcost',hpaid,hn]
  obtain ⟨hsize,hdeg,hbad⟩ := peeled_estimates G hG hQ hn hd
  -- Keep only excellent labels to locate the 15 old vertices.
  let Y := good G Q
  let C := G.induce (Y : Set V)
  have hCY : Fintype.card (Y : Set V) ≤ (3*2^j)^2 :=
    (Fintype.card_subtype_le (· ∈ (Y : Set V))).trans hcard
  have hC : CodegUnique C := by
    intro u v huv p r hup hvp hur hvr
    exact Subtype.ext (hG (fun h => huv (Subtype.ext h)) hup hvp hur hvr)
  have hc : (1-1/10^40)*Q^3 ≤ 2*(C.edgeFinset.card : ℝ) := by
    have hloss := degree_sum_le_induced G Y
    change (∑ v, (G.degree v : ℝ)) ≤ 2*(C.edgeFinset.card : ℝ) + _ at hloss
    rw [show univ \ Y = bad G Q from sdiff_good G Q] at hloss
    linarith only [hd, hloss, hbad, pow_nonneg hQ₀.le 3]
  have hq' : 10^40 ≤ 3*2^j := (by norm_num : 10^40 ≤ 10^160).trans hq
  obtain ⟨f⟩ := original_of_gap C j hq' hCY hC (by
    simpa only [Q,q,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hc)
  let g : Polarity.H.Copy G := (Copy.induce G (Y : Set V)).comp f
  -- The seven line labels are excellent in G; their extension is made in G.
  let D : ℕ := ⌊Q^2 / 1000⌋₊
  have hm (i : Polarity.Line) : missing G (g (.inr i)) ≤ D := by
    have hy : g (.inr i) ∈ good G Q := (f (.inr i)).property
    have hm' := (good_spec G hQ₀.le hy).2
    apply Nat.le_floor
    linarith only [hm',sq_nonneg Q]
  have hcap : 7*D + 81*(D+1) < Fintype.card V := by
    have hD : (D : ℝ) ≤ Q^2 / 1000 := Nat.floor_le (by positivity)
    have hlarge : 1000 ≤ Q^2 := by nlinarith only [sq_nonneg (Q-1),hQ]
    exact_mod_cast (show 7*(D:ℝ) + 81*((D:ℝ)+1) < Fintype.card V by linarith only [hD,hsize,hlarge])
  have hDall (v : V) : G.degree v ≤ D := Nat.le_floor (by linarith only [hdeg v,sq_nonneg Q])
  obtain ⟨c⟩ := lift_excellent hG g hm hDall hcap hmin
  have hblow : blow G 5 ≤ blow B 5 := fun _ _ h => hGB h
  exact ⟨(Copy.ofLE _ _ hblow).comp c⟩

end Erdos713.BaseFinish713

namespace Erdos713.OneSide
/-- The finite base theorem, also available alongside the lifting API. -/
alias near_core := BaseFinish713.near_core
end Erdos713.OneSide
