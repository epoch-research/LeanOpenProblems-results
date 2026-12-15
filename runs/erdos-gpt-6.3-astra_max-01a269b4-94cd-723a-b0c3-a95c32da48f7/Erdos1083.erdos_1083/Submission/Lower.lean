import Submission.Mark
import Submission.Param
import Submission.Interp
import Submission.Energy
import Submission.Exponent

/-! # The distinct-distance lower bound

Let `s` have `n` points and `m` distinct positive distances. The lift in
`Lift` and `Mark` takes a pair `(x,y)` to the line through
`(1,x,‖x‖²-‖y‖²,y)`. Pairing two representatives gives the difference
of the squared distances between their first and their second coordinates.
Consequently the distance collision count is an orthogonality count. Including
zero as a possible distance, Cauchy–Schwarz gives at least `n^4/(m+1)`
collisions (`Energy`).

The key to applying `Inc.incidence` is that a *small* value of `m` implies
*upper* bounds on the concentration of the lifted pairs:

* `Param` covers a section of projective dimension `j` with at most five
  quadratic charts up to scaling. On a chart, fix a target pair and multiply
  together the homogenized sphere equations for every positive distance at
  each of the two target points. The product vanishes at every other lifted
  pair and not at the target. After parametrization its degree is at most
  `8*m`. Linear independence thus bounds the number of pairs by `(8*m+1)^j`
  per chart (`Interp`).
* On maximal null spaces the first projection is injective on the represented
  pairs, giving a bound of `n` (`max_pop`). In particular the exceptional
  pairs omitted by `Inc.incidence` do not occur at our scale.

If `m < n^(2/d-ε)`, take `L = 45*n^(2/d)`. The preceding estimates make the
family regular at level `d` and scale `L`. For every `η > 0`, the incidence
bound gives `n^4 ≤ (m+1) C L^(2*d-1+η)`. Choosing `η` small in terms of `ε`
and `d` makes this impossible for all sufficiently large `n` (`Exponent`).
`Bounds` supplies the matching grid upper bound and the logarithmic squeeze.
-/

noncomputable section
namespace Erdos1083.Dist
open Inc Module Finset Filter
open scoped EuclideanGeometry

variable {d : ℕ}

/-- Apply polynomial separation on each chart of a projective section. -/
lemma section_pop (s : Finset (ℝ^d)) {j : ℕ} {M : P (IX d)} (hM : Label (form d) M j) :
    pop (family s) M ≤ 5 * (8 * (distinctDistances s : ℝ) + 1)^j := by
  classical
  obtain ⟨T, hT, hf, hcover⟩ := label_charts (form_split d).sym hM
  let R := fun f : (Fin j → ℝ) → IX d → ℝ =>
    (s ×ˢ s).filter fun p => ∃ (u : Fin j → ℝ) (r : ℝ), 0 < r ∧ f u = r • lift p
  have hsub : occupants (family s) M ⊆ (T.biUnion R).image mark := by
    intro X hX
    obtain ⟨hX, hXM⟩ := mem_occupants.mp hX
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hX
    have hm : lift p ∈ mark p := Submodule.mem_span_singleton_self _
    have hq : form d (lift p) (lift p) = 0 := (mark_perp p p).mpr (by simp) _ hm _ hm
    obtain ⟨f, hft, u, r, hr, he⟩ := hcover _ (hXM hm) hq
    exact mem_image.mpr ⟨p, mem_biUnion.mpr
      ⟨f, hft, mem_filter.mpr ⟨hp, u, r, hr, he⟩⟩, rfl⟩
  have hcard : (occupants (family s) M).card ≤ 5 * (8 * distinctDistances s + 1)^j := by
    exact (card_le_card hsub).trans (card_image_le.trans
      ((card_biUnion_le_card_mul T R ((8 * distinctDistances s + 1)^j)
        (fun f h => chart_count s (hf f h))).trans (Nat.mul_le_mul_right _ hT)))
  unfold pop count
  exact_mod_cast hcard

lemma root_reg (s : Finset (ℝ^d)) (hd : 1 ≤ d) {L : ℝ} (hL : 1 ≤ L)
    (hm : 5 * (8 * (distinctDistances s : ℝ) + 1) ≤ L) (hn : (count s)^2 ≤ L^d) :
    Reg (form d) d d L (family s) := by
  refine ⟨hL, hd, le_rfl, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨p, _, rfl⟩ := mem_image.mp hX
    simpa using mark_label p
  · refine (cnt_image mark (s ×ˢ s)).trans ?_
    rw [cnt_product, ← pow_two]
    exact hn
  · intro k _ hkd M hM
    refine (section_pop s hM).trans ?_
    calc
      _ ≤ (5:ℝ)^(d-k) * (8 * (distinctDistances s : ℝ) + 1)^(d-k) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
      _ = (5 * (8 * (distinctDistances s : ℝ) + 1))^(d-k) := (mul_pow _ _ _).symm
      _ ≤ L^(d-k) := pow_le_pow_left₀ (by positivity) hm _

/-- The lower bound is uniform over all configurations of `n` points. -/
theorem lower (hd : 3 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ s : Finset (ℝ^d), #s = n →
      (n : ℝ)^((2 : ℝ)/d - ε) ≤ distinctDistances s := by
  intro ε he
  obtain ⟨η, hη, hest⟩ := dist_est hd he
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C, hC, hinc⟩ := incidence (form_split d) hη hd1 hd1
  filter_upwards [hest C hC] with n hn
  intro s hs
  by_contra! hbad
  obtain ⟨L, hL, hm, hsize, hmax, hlt⟩ := hn (distinctDistances s) hbad
  have hcount : count s = (n : ℝ) := by simp [count, hs]
  have hreg := root_reg s hd1 hL hm (by rw [hcount]; exact hsize)
  have henergy := energy s L (mark_inj d) mark_perp
    (fun M hM => (max_pop s hM.1).trans (by rw [hcount]; exact hmax))
  rw [hcount] at henergy
  exact hlt.not_ge (henergy.trans
    (mul_le_mul_of_nonneg_left (hinc L _ _ hreg hreg) (by positivity)))

end Erdos1083.Dist
