import Submission.Chain.OrdinaryWorld
import Submission.Chain.OrdinaryPacking
import Submission.Chain.Geometry
import Submission.TuranCone.Reduction

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # The ordinary rooted seed from a stripped short-pin chain

`rootedSeed_of_stripped` uses the full-chain slope, when it is positive and
bounds every nonempty interval slope. `chain_ordinary_upper` only needs a
positive upper bound on the interval slopes, not tightness on the whole chain.
The ordinary template, with its original edge count, is `chainPattern`.
-/
namespace SC
open Finset Filter SimpleGraph TuranCone TuranLower
open scoped Classical
noncomputable section

/-- Specialize the ordinary countersequence to a fixed power. The same
sequence forbids the target in *both* orientations at every index. -/
theorem ordinary_power_failure_world {P : Form} (L : P.Listed) {θ : ℝ} (hθ : 0 < θ)
    {t : ℕ} (ht : 0<t) (bad : ¬ OrdinaryBound ((Form.numbered L).power t) θ) :
    ∃ W G, OrdinaryCountersequence ((Form.numbered L).power t) θ W G ∧ ∀ i, ¬ AnyOcc P (G i) t := by
  obtain ⟨W,G,hs⟩ := ordinary_failure_world hθ bad
  refine ⟨W,G,hs,?_⟩
  rintro i ⟨o,hocc⟩
  obtain ⟨f,_⟩ := Ordinary.colored_copy_of_occurs L ht hocc
  exact hs.free i ⟨f⟩

/-- `(r_I-1)/e_I` in rational arithmetic; the numerator subtraction is in `ℕ`. -/
def intervalSlope (k : ℕ) (m : ℕ → ℕ) (l h : ℕ) : ℚ :=
  ((cuts m l h - 1 : ℕ):ℚ) / (wholeEdges k m l h:ℚ)

/-- Numeric, non-asymptotic hypothesis on the nonempty subintervals. -/
def IntervalSlopes (k : ℕ) (m : ℕ → ℕ) (l h : ℕ) (θ : ℚ) : Prop :=
  ∀ a b, Within l h a b → intervalSlope k m a b ≤ θ

lemma OrdinaryCountersequence.stripFit {V : Type*} {F : SimpleGraph V} {θ : ℚ} {W G}
    (s : OrdinaryCountersequence F θ W G) {k m l h} (hi : IntervalSlopes k m l h θ) :
    StripFit W k m l h := by
  intro a b w
  have he : 0 < wholeEdges k m a b := Nat.add_pos_right _ w.2.1
  have hp := (div_le_iff₀ (by exact_mod_cast he : (0:ℚ) < wholeEdges k m a b)).mp (hi a b w)
  exact s.above _ _ he (by exact_mod_cast hp)

/-- Geometry supplies all the presentation data, including independence of
roots and irredundancy of the edge list under reversal. -/
theorem chainListed {k m l h} (hk : 2≤k) (hh : 0<h) : (chain k m l h).Listed where
  valid := (chain_tree hk hh).1
  noReverse := guard_no_reverse
  independent := guard_roots_independent hk hh (by simp)

/-- Each root, private vertex and edge of this pattern is a number for a
specific root, private vertex or edge of `chain k m l h`, respectively. -/
def chainPattern (k : ℕ) (m : ℕ → ℕ) (l h : ℕ) (hk : 2≤k) (hh : 0<h) :
    Pattern (chain k m l h).roots.card (chain k m l h).inner.card (chain k m l h).edges.card :=
  Form.numbered (chainListed hk hh)

/-- Upper bound for each positive multiplicity, with unrestricted ordinary
extremal hosts. No bound on the big-O constant uniform in `t` is claimed. -/
theorem chain_ordinary_upper {k m l h} (hk : 2≤k) (hh : 0<h) (hs : Stripped k m l h)
    {θ : ℚ} (hθ : 0<θ) (hi : IntervalSlopes k m l h θ) {t : ℕ} (ht : 0<t) :
    OrdinaryBound ((chainPattern k m l h hk hh).power t) θ := by
  by_contra bad
  obtain ⟨W,G,s,noOcc⟩ := ordinary_power_failure_world (chainListed hk hh)
    (by exact_mod_cast hθ : 0 < (θ:ℝ)) ht bad
  obtain ⟨i,occ⟩ := (hs W G s.dense s.bounded (s.stripFit hi) t).exists
  exact noOcc i occ

/-- The hypotheses for ordinary coning hold for this same pattern, coloring,
and graph, for every positive power. -/
theorem chain_power_input {k m l h} (hk : 2≤k) (hh : 0<h) (hs : Stripped k m l h)
    {θ : ℚ} (hθ : 0<θ) (hi : IntervalSlopes k m l h θ) {t : ℕ} (ht : 0<t) :
    PowerInput (chainPattern k m l h hk hh) (chain k m l h).numberedSide ((1/(1-θ):ℚ):ℝ) t := by
  have hr : (chain k m l h).roots.Nonempty := by
    apply card_pos.mp; rw [chain_roots_card hk hh]; exact Nat.add_pos_left hh _
  refine ⟨Form.numbered_proper (chainListed hk hh) t,
    Form.numbered_preconnected (chainListed hk hh) (chain_tree hk hh).2.1 hr ht,?_⟩
  have exp_eq : (2:ℝ)-1/((1/(1-θ):ℚ):ℝ) = 1+(θ:ℝ) := by push_cast; rw [one_div_one_div]; ring
  simpa only [Upper,exp_eq] using chain_ordinary_upper hk hh hs hθ hi ht

/-- For the whole-chain slope the reciprocal defect is the actual ratio of
stored edges to private vertices. This uses the Euler count for the tree. -/
lemma chain_seed_density {k m l h} (hk : 2≤k) (hh : 0<h) :
    0 < (chain k m l h).inner.card ∧ ((chain k m l h).edges.card:ℚ) =
      (1/(1-intervalSlope k m l h))*(chain k m l h).inner.card := by
  let p := cuts m l h - 1
  let e := wholeEdges k m l h
  let a := (chain k m l h).inner.card
  have hc : 0<cuts m l h := Nat.add_pos_left hh _
  have hpe : p < e := by
    change p < k*p+h
    have := Nat.le_mul_of_pos_left p (show 0<k by omega); omega
  have hsum : a+p = e := by
    dsimp only [a,p,e]; rw [chain_inner_card hk hh]; change cuts m l h - 1 < wholeEdges k m l h at hpe; omega
  have ha : 0<a := by omega
  refine ⟨ha,?_⟩; rw [chain_edges_card hk hh]
  change (e:ℚ) = 1/(1-(p:ℚ)/e)*a
  have he : (e:ℚ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
  have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hs' : (a:ℚ)+p=e := by exact_mod_cast hsum
  have hm : (1-(p:ℚ)/e)*e = a := by field_simp; linarith
  have hn : 1-(p:ℚ)/e ≠ 0 := fun h ↦ ha' (by simpa [h] using hm.symm)
  rw [← hm,← mul_assoc,one_div_mul_cancel hn,one_mul]

/-- Main wrapper with an explicit general rational `θ`. -/
theorem chain_rootedSeed_of_stripped {k m l h} (hk : 2≤k) (hh : 0<h) (hs : Stripped k m l h)
    {θ : ℚ} (hθ : 0<θ) (tight : θ = intervalSlope k m l h) (hi : IntervalSlopes k m l h θ) :
    RootedSeed (1/(1-θ)) := by
  obtain ⟨ha,he⟩ := chain_seed_density (m := m) (l := l) hk hh
  refine ⟨_,_,_,ha,tight ▸ he,chainPattern k m l h hk hh,(chain k m l h).numberedSide,?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact chain_power_input hk hh hs hθ hi ht

/-- The tight (whole-interval) version, without a separate exponent parameter. -/
theorem rootedSeed_of_stripped {k m l h} (hk : 2≤k) (hh : 0<h) (hs : Stripped k m l h)
    (hθ : 0 < intervalSlope k m l h) (hi : IntervalSlopes k m l h (intervalSlope k m l h)) :
    RootedSeed (1/(1-intervalSlope k m l h)) :=
  chain_rootedSeed_of_stripped hk hh hs hθ rfl hi

/-- Division-free version for arithmetic constructions of the multiplicities.
Both products in the interval test are natural numbers. -/
theorem rootedSeed_of_stripped_cross {k m l h} (hk : 2≤k) (hh : 0<h) (hs : Stripped k m l h)
    (hr : 1 < cuts m l h) (hi : ∀ a b, Within l h a b →
      (cuts m a b-1)*wholeEdges k m l h ≤ (cuts m l h-1)*wholeEdges k m a b) :
    RootedSeed (1/(1-intervalSlope k m l h)) := by
  have he : (0:ℚ) < wholeEdges k m l h := by exact_mod_cast (Nat.add_pos_right (k*(cuts m l h-1)) hh)
  refine rootedSeed_of_stripped hk hh hs (div_pos (by exact_mod_cast (by omega : 0 < cuts m l h-1)) he) ?_
  intro a b w
  have he' : (0:ℚ) < wholeEdges k m a b := by exact_mod_cast (Nat.add_pos_right (k*(cuts m a b-1)) w.2.1)
  apply (div_le_div_iff₀ he' he).mpr; exact_mod_cast hi a b w

end
end SC
