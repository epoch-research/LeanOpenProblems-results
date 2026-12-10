import Submission.TemplateNext
import Submission.TemplateBridge
import Submission.BranchTransfer

/-! # Inductive step for rational exponents

Length-`h+1` subdivision adds `h*b` nonroots; the new anchor edges at the old
nonroots bring the number of edges up to `a+(h+1)*b`. The upper transfer and
the template construction give exactly the exponent predicted by these counts.

## How the bounds fit together

* `BranchTransfer` forces the old pattern on the branch vertices of the new
  graph. In the diffuse case, fix the two ends of a family of `(h+3)`-paths;
  their neighbors form a link whose edges have private `(h+1)`-paths. In the
  concentrated case, pairs with many paths give a reservoir of avoidable
  routes, with terminal fans providing the remaining lengths.
* `TemplateNext` does not join a new anchor to an old root: the powered new
  template is a subgraph of the anchored subdivision of the old power. This
  keeps the roots independent and gives one upper bound for each fixed power.
* `TemplateInduction` runs the count recurrence backwards on `b` until `(1,1)`.
* `TemplateTheta` then takes one sufficiently large power for the lower bound
  of `PowerLower`. There the host is a graph of a polynomial rule over a finite
  field. A copy with too many strands would realize every injective tuple in
  a large coordinate grid, excluded by polynomial dependence and interpolation.
  The host has `2*q^b` vertices and `q^(2*b-a)` edges.
-/

namespace Erdos571.Template

/-- Realizability is closed under the branch-anchored subdivision operation. -/
theorem realized_step {a b : ℕ} (ha : 0<a) (hab : a≤b) (hR : Realized a b) (h : ℕ) :
    Realized (a+h*b) (a+(h+1)*b) := by
  classical
  obtain ⟨T,hU,hE,good⟩ := hR
  have hb : 0 < b := ha.trans_le hab
  have haR : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  have hbR : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  let x : ℝ := 1 - (a:ℝ)/b
  have hnon : 0 ≤ x := sub_nonneg.mpr <| (div_le_one hbR).mpr (by exact_mod_cast hab)
  have hlt : x < 1 := sub_lt_self _ (div_pos haR hbR)
  obtain ⟨N,hU',hE',inc⟩ := next_exists T h
  refine ⟨N, by rw [hU',hU,hE], by rw [hE',hU,hE], ?_⟩
  intro t ht
  let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let : Nonempty T.E := Fintype.card_pos_iff.mp (by rwa [hE])
  have old : Branch.BiUpper (@T.le t) (@T.re t) (1+x) := by
    rw [show 1+x = 2-(a:ℝ)/b by dsimp [x]; ring]
    exact pattern_biUpper T (good t ht)
  obtain ⟨C,hC⟩ := Branch.transferLaw (@T.le t) (@T.re t) (pattern_simple T t) x h hnon hlt old
  have rate : 2 - ((a+h*b : ℕ):ℝ) / ((a+(h+1)*b : ℕ):ℝ) = 1 + 1 / ((h:ℝ)+2-x) := by
    dsimp [x]; push_cast
    have hnew : 0 < (a:ℝ) + ((h:ℝ)+1)*b := by positivity
    have hden : (h:ℝ) + 2 - (1-(a:ℝ)/b) = ((a:ℝ)+((h:ℝ)+1)*b)/b := by
      field_simp; ring
    rw [hden, div_div_eq_mul_div]
    field_simp [hnew.ne']
    ring
  rw [rate]
  refine ⟨C, fun G hg => ?_⟩
  exact bookSub_draw G (@T.le t) (@T.re t) h (@N.L t) (@N.H t) (@N.sideT t) (inc t ht) (hC G hg)

end Erdos571.Template
