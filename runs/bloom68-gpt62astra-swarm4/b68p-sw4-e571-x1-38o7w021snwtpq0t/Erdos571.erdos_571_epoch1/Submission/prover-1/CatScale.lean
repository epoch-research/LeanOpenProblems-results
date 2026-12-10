import Submission.CatFacts
import Submission.PortScale

/-!
# Counting scales for balanced caterpillar shadows

For an interval with `d` shadow edges and `a` main vertices, the tree exponent is
`k*d + a` and the root exponent is `d + 1`. Comparing `d` with the global shadow
exponent times `k*d + a` reduces to `(n+1)*d ≤ e*a`. Only the incidence balance of the
*shadow* is needed, not a separate balancedness hypothesis on all subdivided pieces.
-/

namespace Erdos571.Cat
open Finset Filter Erdos571.Port

variable {R : Type*} [Fintype R]

/-- Host degree exponent for `e` shadow edges and `n+1` internal vertices. -/
noncomputable abbrev shadowScale (k n e : ℕ) : ℝ := (e : ℝ) / ((k : ℝ) * e + ((n+1 : ℕ) : ℝ))

/-- The shadow edge-to-main ratio of every nonempty interval is at most the global one. -/
def IntervalBound (p : R → ℕ) (n e : ℕ) : Prop := ∀ ⦃l u : ℕ⦄, l ≤ u → u ≤ n →
  (n+1) * ((u-l) + twigCount p l u) ≤ e * (u-l+1)

/-- Clearing the positive denominator cancels the term `k*e*d` on both sides. -/
theorem le_shadowScale_mul {k n e d a : ℕ} (h : (n+1)*d ≤ e*a) :
    (d : ℝ) ≤ shadowScale k n e * ((k*d + a : ℕ) : ℝ) := by
  have hpos : 0 < (k : ℝ) * e + ((n+1 : ℕ) : ℝ) := by positivity
  rw [shadowScale, div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact_mod_cast (show d * (k*e + (n+1)) ≤ e * (k*d + a) by nlinarith only [h])

/-- Pass from real host growth to the strict natural-number estimate needed by root counting.
Using the constant `C+1` makes the estimate strict even at equality of exponents. -/
theorem eventually_root_lt (S : HostSeq) {x : ℝ} (hn : ∀ i, 0 < S.n i) (hg : S.Grows x)
    {d b : ℕ} (hb : 0 < b) (hxb : (d : ℝ) ≤ x * b) (C : ℕ) :
    ∀ᶠ i in atTop, C * (S.n i)^(d+1) < S.n i * (S.D i)^b := by
  filter_upwards [hg (C+1)] with i hi
  have hn1 : (1 : ℝ) ≤ S.n i := by exact_mod_cast hn i
  have hn0 : (0 : ℝ) < S.n i := by exact_mod_cast hn i
  have hp : (S.n i : ℝ)^d ≤ ((S.n i : ℝ)^x)^b := by
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul_natCast hn0.le x b]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hxb
  have hC : (C : ℝ) < ((C+1 : ℕ) : ℝ)^b := by
    exact_mod_cast (Nat.lt_succ_self C).trans_le (le_self_pow₀ (by omega : 1 ≤ C+1) hb.ne')
  have h : (C : ℝ) * (S.n i : ℝ)^d < (S.D i : ℝ)^b := calc
    _ < ((C+1 : ℕ) : ℝ)^b * (S.n i : ℝ)^d := mul_lt_mul_of_pos_right hC (pow_pos hn0 d)
    _ ≤ ((C+1 : ℕ) : ℝ)^b * ((S.n i : ℝ)^x)^b := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (((C+1 : ℕ) : ℝ) * (S.n i : ℝ)^x)^b := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hi b
  have hnat : C * (S.n i)^d < (S.D i)^b := by exact_mod_cast h
  calc
    C * (S.n i)^(d+1) = S.n i * (C * (S.n i)^d) := by rw [pow_succ]; ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_left hnat (hn i)

/-- Regional root growth from the interval criterion; this works for any proposed global
edge count `e`, without even requiring `n+1 ≤ e`. -/
theorem rootGrowth_of_intervalBound (S : HostSeq) {p : R → ℕ} {k n e : ℕ}
    (hn : ∀ i, 0 < S.n i) (hk : 0 < k) (hg : S.Grows (shadowScale k n e))
    (hbound : IntervalBound p n e) {B : Port.Part (Node R)} (hB : InRegions p k n B) :
    RootGrowth S B := by
  classical
  let : DecidableEq (Node R) := fun _ _ ↦ Classical.propDecidable _
  obtain ⟨l, u, hl, hu, rfl⟩ := hB
  intro C
  rw [reg_roots_card p hk hl, reg_verts_card_sub_one p k hl,
    show twigCount p l u + (u-l+1) = ((u-l) + twigCount p l u) + 1 by omega]
  exact eventually_root_lt S hn hg (by omega) (le_shadowScale_mul (hbound hl hu)) C

section Balance

/-- Main vertices outside the closed interval `[l,u]`. This is the set on which
we use the shadow's incidence inequality. -/
def outsideInterval (n l u : ℕ) : Finset (Fin (n+1)) :=
  univ.filter fun v ↦ ¬ (l ≤ v.val ∧ v.val ≤ u)

/-- Shadow edge labels incident to a set of main vertices. A twig has only one
nonterminal endpoint, so its terminal contributes no membership condition. -/
def incidentTickets {n : ℕ} (p : R → Fin (n+1)) (s : Finset (Fin (n+1))) :
    Finset (Fin n ⊕ R) :=
  (univ.filter fun j : Fin n ↦ j.castSucc ∈ s ∨ j.succ ∈ s).disjSum
    (univ.filter fun r : R ↦ p r ∈ s)

@[simp] theorem inl_mem_incidentTickets {n : ℕ} (p : R → Fin (n+1)) (s : Finset (Fin (n+1)))
    (j : Fin n) : Sum.inl j ∈ incidentTickets p s ↔ j.castSucc ∈ s ∨ j.succ ∈ s := by
  simp [incidentTickets]

@[simp] theorem inr_mem_incidentTickets {n : ℕ} (p : R → Fin (n+1)) (s : Finset (Fin (n+1)))
    (r : R) : Sum.inr r ∈ incidentTickets p s ↔ p r ∈ s := by
  simp [incidentTickets]

theorem card_incidentTickets {n : ℕ} (p : R → Fin (n+1)) (s : Finset (Fin (n+1))) :
    (incidentTickets p s).card = (univ.filter fun j : Fin n ↦ j.castSucc ∈ s ∨ j.succ ∈ s).card +
      (univ.filter fun r : R ↦ p r ∈ s).card := card_disjSum ..

private theorem card_filter_val_Ico {N l u : ℕ} (hu : u ≤ N) :
    (univ.filter fun j : Fin N ↦ l ≤ j.val ∧ j.val < u).card = u-l := by
  have hmem : ∀ i ∈ Ico l u, i < N := fun _ hi ↦ (mem_Ico.mp hi).2.trans_le hu
  have heq : (univ.filter fun j : Fin N ↦ l ≤ j.val ∧ j.val < u) = (Ico l u).attachFin hmem := by
    ext j
    simp
  rw [heq, card_attachFin, Nat.card_Ico]

/-- The outside vertices and the `u-l+1` inside main vertices exhaust the spine. -/
theorem card_outsideInterval_add {n l u : ℕ} (hl : l ≤ u) (hu : u ≤ n) :
    (outsideInterval n l u).card + (u-l+1) = n+1 := by
  have hi := card_filter_val_Ico (l := l) (Nat.succ_le_succ hu)
  simp only [Nat.lt_succ_iff] at hi
  have h := card_filter_add_card_filter_not (s := univ) (fun j : Fin (n+1) ↦ l ≤ j.val ∧ j.val ≤ u)
  change _ + (outsideInterval n l u).card = _ at h
  rw [hi, card_univ, Fintype.card_fin] at h
  omega

/-- The nonincident labels are exactly the path edges starting in `[l,u)` and
the twig labels with parent in `[l,u]`. -/
theorem compl_incidentTickets_outsideInterval {n : ℕ} [DecidableEq (Fin n ⊕ R)]
    (p : R → Fin (n+1)) (l u : ℕ) :
    (incidentTickets p (outsideInterval n l u))ᶜ =
      (univ.filter fun j : Fin n ↦ l ≤ j.val ∧ j.val < u).disjSum
        (univ.filter fun r : R ↦ l ≤ (p r).val ∧ (p r).val ≤ u) := by
  ext z
  cases z with
  | inl j => simp [outsideInterval, not_or]; omega
  | inr r => simp [outsideInterval]

/-- Exact number of edges whose nonterminal endpoints all lie in the interval. -/
theorem card_compl_incidentTickets_outsideInterval {n l u : ℕ} [DecidableEq (Fin n ⊕ R)]
    (p : R → Fin (n+1)) (hu : u ≤ n) :
    ((incidentTickets p (outsideInterval n l u))ᶜ).card = (u-l) + twigCount (fun r ↦ (p r).val) l u := by
  rw [compl_incidentTickets_outsideInterval, card_disjSum, card_filter_val_Ico hu]

/-- Counting the two complementary edge sets gives back the total `n + #R`. -/
theorem card_incidentTickets_add_inside {n l u : ℕ} (p : R → Fin (n+1)) (hu : u ≤ n) :
    (incidentTickets p (outsideInterval n l u)).card + ((u-l) + twigCount (fun r ↦ (p r).val) l u) =
      n + Fintype.card R := by
  classical
  rw [← card_compl_incidentTickets_outsideInterval p hu]
  simp

/-- The ordinary shadow balance inequality, expressed on the named endpoint tickets. -/
def EndpointBalance {n : ℕ} (p : R → Fin (n+1)) : Prop := ∀ s : Finset (Fin (n+1)),
  (n + Fintype.card R) * s.card ≤ (n+1) * (incidentTickets p s).card

private theorem ratio_of_complements {e v s a t d : ℕ} (hv : s + a = v) (he : t + d = e)
    (h : e*s ≤ v*t) : v*d ≤ e*a := by
  have htot : e*s + e*a = v*t + v*d := by rw [← Nat.mul_add, ← Nat.mul_add, hv, he, Nat.mul_comm]
  omega

/-- Interval bounds follow from balance on complements, not from an assumption of
balance for a smaller, separately constructed pattern. -/
theorem intervalBound_of_endpointBalance {n : ℕ} {p : R → Fin (n+1)} (hbal : EndpointBalance p) :
    IntervalBound (fun r ↦ (p r).val) n (n + Fintype.card R) := by
  intro l u hl hu
  exact ratio_of_complements (card_outsideInterval_add hl hu) (card_incidentTickets_add_inside p hu)
    (hbal (outsideInterval n l u))

/-- The growth premise needed for every region in `Port.System.forces`, with the
shadow edge count specialized to `n + Fintype.card R`. -/
theorem rootGrowth_of_endpointBalance (S : HostSeq) {n k : ℕ} {p : R → Fin (n+1)}
    (hn : ∀ i, 0 < S.n i) (hk : 0 < k) (hg : S.Grows (shadowScale k n (n + Fintype.card R)))
    (hbal : EndpointBalance p) {B : Port.Part (Node R)} (hB : InRegions (fun r ↦ (p r).val) k n B) :
    RootGrowth S B :=
  rootGrowth_of_intervalBound S hn hk hg (intervalBound_of_endpointBalance hbal) hB

end Balance

section Labeled

variable {n : ℕ} {E : Type*} (lab : Fin n ⊕ R ≃ E) (p : R → Fin (n+1))
    (endpt : E → Bool → R ⊕ Fin (n+1))
    (hpath : ∀ j : Fin n, ∀ b : Bool, endpt (lab (.inl j)) b = .inr (if b then j.succ else j.castSucc))
    (htwig : ∀ r : R, ∀ b : Bool, endpt (lab (.inr r)) b = if b then .inl r else .inr (p r))

include hpath htwig

/-- Transport the ticket count through an arbitrary labeling of the shadow. The right-hand
side is precisely the cardinal appearing in `Pattern.Balanced`, expanded at `endpt`. -/
theorem card_incidentTickets_of_endpoints (s : Finset (Fin (n+1))) :
    (incidentTickets p s).card = Nat.card {e : E // ∃ j v, v ∈ s ∧ endpt e j = .inr v} := by
  let iso : ↥(incidentTickets p s) ≃ {e : E // ∃ j v, v ∈ s ∧ endpt e j = .inr v} :=
    lab.subtypeEquiv fun z ↦ by
      cases z with
      | inl j => simp [Bool.exists_bool, hpath]
      | inr r => simp [Bool.exists_bool, htwig]
  calc
    _ = Nat.card ↥(incidentTickets p s) := by simp [Nat.card_eq_fintype_card]
    _ = _ := Nat.card_congr iso

/-- Adapter for a balanced labeled caterpillar. The endpoint hypotheses are just its two
constructor equations. For `ratCaterpillar`, rewriting by its presentation gives these
equations and the balance hypothesis; its named edge type is `Fin e`. -/
theorem intervalBound_of_balanced_endpoints [Fintype E]
    (hbal : ∀ s : Finset (Fin (n+1)), Fintype.card E * s.card ≤
      Fintype.card (Fin (n+1)) * Nat.card {e : E // ∃ j v, v ∈ s ∧ endpt e j = .inr v}) :
    IntervalBound (fun r ↦ (p r).val) n (Fintype.card E) := by
  have hE : n + Fintype.card R = Fintype.card E := by simpa using Fintype.card_congr lab
  rw [← hE]
  apply intervalBound_of_endpointBalance
  intro s
  rw [hE, card_incidentTickets_of_endpoints lab p endpt hpath htwig s]
  simpa only [Fintype.card_fin] using hbal s

end Labeled
end Erdos571.Cat
