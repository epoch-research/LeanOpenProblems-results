import Submission.CoronaUpperWhole

/-!
# Critical real-power coefficients and a fixed retained-heavy tolerance

All cut powers have their own nonpositive critical exponent. Equality is
allowed: the fixed coefficient, not a strict exponent gap, pays for the cut.
The heavy tolerance is chosen before the P2 cutoff and before any extraction.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaUpper
open Finset

/-- Uniform critical estimate, including the zero exponent-gap case. -/
theorem critical_term_le {n d c γ b : ℝ} {k m : ℕ}
    (hn : 1 ≤ n) (hc : 1 ≤ c) (hd : c*n^γ ≤ d) (hm : 0 < m)
    (hexp : (k : ℝ) ≤ γ*m) (hb : 0 ≤ b) : b*n^k/d^m ≤ b/c := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hd0 : 0 < d := (mul_pos hc0 (Real.rpow_pos_of_pos hn0 γ)).trans_le hd
  have hnPow : n^k ≤ (n^γ)^m := by
    rw [← Real.rpow_natCast,← Real.rpow_mul_natCast hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn hexp
  have hcPow : c ≤ c^m := by
    simpa only [pow_one] using pow_le_pow_right₀ hc hm
  have hprod : c*n^k ≤ d^m := calc
    _ ≤ c^m*(n^γ)^m := mul_le_mul hcPow hnPow (pow_nonneg hn0.le _) (pow_nonneg hc0.le _)
    _ = (c*n^γ)^m := (mul_pow _ _ _).symm
    _ ≤ d^m := pow_le_pow_left₀ (by positivity) hd m
  apply (div_le_div_iff₀ (pow_pos hd0 _) hc0).mpr
  nlinarith [mul_le_mul_of_nonneg_left hprod hb]

end Erdos571.CoronaUpper

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph Finset StationaryTree TreeCut
variable {A B V : Type*} [Fintype A] [Fintype B] (C : Core A B)

lemma univ_core_connected : (C.graph.induce (↑(univ : Finset (A ⊕ B)) : Set _)).Connected := by
  have e : C.graph ≃g C.graph.induce (↑(univ : Finset (A ⊕ B)) : Set _) := {
    toEquiv := {
      toFun := fun v => ⟨v,mem_univ _⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    map_rel_iff' := Iff.rfl }
  exact e.connected_iff.mp C.tree.connected

lemma target_edges_pos [Nonempty A] : 0 < C.target.edgeFinset.card := by
  have hh := C.target_tree.card_edgeFinset
  have ha : 0 < Fintype.card A := Fintype.card_pos
  simp only [TargetVertex,Fintype.card_sum] at hh
  omega

/-- The whole-target natural power is precisely e-a, not a truncated bad cut. -/
lemma target_exponent_ledger [Nonempty A] :
    C.target.edgeFinset.card - Fintype.card (A ⊕ B) = Fintype.card A-1 ∧
      Fintype.card (A ⊕ B) ≤ C.target.edgeFinset.card := by
  have hh := C.target_tree.card_edgeFinset
  have ha : 0 < Fintype.card A := Fintype.card_pos
  simp only [TargetVertex,Fintype.card_sum] at hh ⊢
  omega

lemma target_critical [Nonempty A] (γ : ℝ) (hγ : 1-1/C.mu ≤ γ) :
    ((Fintype.card A-1 : ℕ) : ℝ) ≤ γ*C.target.edgeFinset.card := by
  have he := C.target_tree.card_edgeFinset
  have ha : 0 < Fintype.card A := Fintype.card_pos
  have hmass := C.mass_le_mu_mul_card C.univ_core_connected
  rw [← C.target_edge_mass,card_univ] at hmass
  have hμ := C.mu_pos
  have hd : (C.target.edgeFinset.card : ℝ)/C.mu ≤ Fintype.card (A ⊕ B) :=
    (div_le_iff₀ hμ).mpr (by simpa only [mul_comm] using hmass)
  have hh := mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg C.target.edgeFinset.card)
  have hn : C.target.edgeFinset.card = (Fintype.card A-1) + Fintype.card (A ⊕ B) := by
    simp only [TargetVertex,Fintype.card_sum] at he ⊢
    omega
  have heq : (C.target.edgeFinset.card : ℝ) = ((Fintype.card A-1 : ℕ) : ℝ) + Fintype.card (A ⊕ B) := by
    exact_mod_cast hn
  have halg : (1-1/C.mu)*C.target.edgeFinset.card =
      (C.target.edgeFinset.card : ℝ) - C.target.edgeFinset.card/C.mu := by ring
  rw [halg] at hh
  linarith

def localCollision (r : A ⊕ B) (v : C.Label) : ℕ :=
  if hv : C.Retained v then 0 else
    Nat.choose (Fintype.card (C.SourceVertex _ (C.fullFold v.1.property v.2 (C.frontier r v hv)))) 2

def localPathCount (r : A ⊕ B) (v : C.Label) : ℕ :=
  if hv : C.Retained v then 0 else
    Fintype.card (C.PathIndex v.1.property v.2 (C.frontier r v hv))

def localCutCoefficient (r : A ⊕ B) (Q ℓ : ℕ) (v : C.Label) : ℕ :=
  if hv : C.Retained v then 0 else
    2 * fibreConstant (C.pendant (C.frontier r v hv)).card
      (C.lowerThreshold r Q v.1.val) (max (C.lowerThreshold r Q v.1.val) ℓ)

def upperCollision (r : A ⊕ B) : ℝ :=
  Nat.choose (Fintype.card C.TargetVertex) 2 + C.wholeWeight r * ∑ v, (C.localCollision r v : ℝ)

def upperPathCoefficient (r : A ⊕ B) : ℝ :=
  Fintype.card (Copy CommonNeighbor.P2 C.target) + C.wholeWeight r * ∑ v, (C.localPathCount r v : ℝ)

def upperCutCoefficient (r : A ⊕ B) (Q ℓ t : ℕ) : ℝ :=
  2 * fibreConstant (Fintype.card (A ⊕ B)) t (max (C.wholeThreshold r Q) ℓ) +
    C.wholeWeight r * ∑ v, (C.localCutCoefficient r Q ℓ v : ℝ)

lemma upperCollision_nonneg (r : A ⊕ B) : 0 ≤ C.upperCollision r := by
  unfold upperCollision
  exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (C.wholeWeight_nonneg r) (sum_nonneg (by intros; positivity)))
lemma upperPathCoefficient_nonneg (r : A ⊕ B) : 0 ≤ C.upperPathCoefficient r := by
  unfold upperPathCoefficient
  exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (C.wholeWeight_nonneg r) (sum_nonneg (by intros; positivity)))
lemma upperCutCoefficient_nonneg (r : A ⊕ B) (Q ℓ t : ℕ) : 0 ≤ C.upperCutCoefficient r Q ℓ t := by
  unfold upperCutCoefficient
  exact add_nonneg (by positivity) (mul_nonneg (C.wholeWeight_nonneg r) (sum_nonneg (by intros; positivity)))

variable [Fintype V] [Nonempty V] [Nonempty A]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma wholeClean_critical_le (γ : ℝ) (hγ : 1-1/C.mu ≤ γ) {c d : ℝ}
    (hc : 1 ≤ c) (hd : c*(Fintype.card V : ℝ)^γ ≤ d) (t q ℓ : ℕ) :
    C.wholeCleanTerm (V := V) d t q ℓ ≤
      (2 * fibreConstant (Fintype.card (A ⊕ B)) t (max q ℓ) : ℝ)/c :=
  CoronaUpper.critical_term_le (by exact_mod_cast (Fintype.card_pos (α := V))) hc hd
    C.target_edges_pos (C.target_critical γ hγ) (by positivity)

lemma localError_critical_le (γ : ℝ) (hγ : 1-1/C.mu ≤ γ) {c d : ℝ}
    (hc : 1 ≤ c) (hd : c*(Fintype.card V : ℝ)^γ ≤ d)
    (r : A ⊕ B) (Q ℓ : ℕ) (side : V → Bool) (v : C.Label) :
    C.localError G r Q ℓ d side v ≤ (C.localCollision r v : ℝ)/d +
      (C.localCutCoefficient r Q ℓ v : ℝ)/c + C.localPathCount r v * C.p2Error G side ℓ := by
  unfold localError localCollision localCutCoefficient localPathCount
  split_ifs with hv
  · simp
  · have hm := C.pendant_card_le_mass (C.frontier r v hv)
    have hn : 0 < (C.pendant (C.frontier r v hv)).card :=
      card_pos.mpr ⟨.inl (C.frontier r v hv).val,C.pendant_self _⟩
    have he := C.pendant_critical_exponent (C.frontier r v hv) γ hγ
    have hx : (((C.mass (C.pendant (C.frontier r v hv)) -
        (C.pendant (C.frontier r v hv)).card : ℕ) : ℝ)) ≤
        γ*C.mass (C.pendant (C.frontier r v hv)) := by
      rw [Nat.cast_sub hm]
      linarith [he.1.trans he.2]
    have hh := CoronaUpper.critical_term_le (by exact_mod_cast (Fintype.card_pos (α := V))) hc hd
      (hn.trans_le hm) hx (show 0 ≤ (2 * fibreConstant (C.pendant (C.frontier r v hv)).card
        (C.lowerThreshold r Q v.1.val) (max (C.lowerThreshold r Q v.1.val) ℓ) : ℝ) by positivity)
    exact add_le_add (add_le_add le_rfl (by simpa only [cleanTerm,Nat.cast_mul,Nat.cast_ofNat] using hh)) le_rfl

/-- Section 7 with every critical cut uniformly paid by the fixed coefficient. -/
theorem critical_frontier_bound (hG : ∀ v, 0 < G.degree v)
    (γ : ℝ) (hγ : 1-1/C.mu ≤ γ) {c d : ℝ} (hc : 1 ≤ c)
    (hd : c*(Fintype.card V : ℝ)^γ ≤ d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    (side : V → Bool) (hside : ProperColor G side) (r : A ⊕ B) (Q ℓ t : ℕ)
    (ht : 0 < t) (hℓ : 0 < ℓ) (hfree : ¬C.OrientedPower G side t) :
    1 ≤ C.upperCollision r/d + C.upperPathCoefficient r*C.p2Error G side ℓ +
      C.upperCutCoefficient r Q ℓ t/c + C.wholeWeight r*C.retainedMass G side Q := by
  have hd0 : 0 < d := (mul_pos (lt_of_lt_of_le zero_lt_one hc)
    (Real.rpow_pos_of_pos (by exact_mod_cast (Fintype.card_pos (α := V))) γ)).trans_le hd
  have hh := C.whole_frontier_bound G hG hd0 hmin side hside r Q ℓ t ht hℓ hfree
  have hs : (∑ v, C.localError G r Q ℓ d side v) ≤
      ∑ v, ((C.localCollision r v : ℝ)/d + (C.localCutCoefficient r Q ℓ v : ℝ)/c +
        C.localPathCount r v * C.p2Error G side ℓ) :=
    Finset.sum_le_sum (fun v _ => C.localError_critical_le G γ hγ hc hd r Q ℓ side v)
  have hw := C.wholeClean_critical_le (V := V) γ hγ hc hd t (C.wholeThreshold r Q) ℓ
  calc
    1 ≤ _ := hh
    _ ≤ (Nat.choose (Fintype.card C.TargetVertex) 2 : ℝ)/d +
        (2 * fibreConstant (Fintype.card (A ⊕ B)) t (max (C.wholeThreshold r Q) ℓ) : ℝ)/c +
        C.wholeWeight r * ((∑ v, ((C.localCollision r v : ℝ)/d + (C.localCutCoefficient r Q ℓ v : ℝ)/c +
          C.localPathCount r v * C.p2Error G side ℓ)) + C.retainedMass G side Q) +
        Fintype.card (Copy CommonNeighbor.P2 C.target) * C.p2Error G side ℓ := by
      gcongr
      exact C.wholeWeight_nonneg r
    _ = _ := by
      unfold upperCollision upperPathCoefficient upperCutCoefficient
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div,← Finset.sum_mul]
      ring

/-- Geometric tolerances, both positive, fixed before the P2 cutoff. -/
def heavyTolerance (r : A ⊕ B) : ℝ :=
  1 / (8 * (C.wholeWeight r+1) * (Fintype.card C.Label+1))
def pathTolerance (r : A ⊕ B) : ℝ := 1 / (4*(C.upperPathCoefficient r+1))

lemma heavyTolerance_pos (r : A ⊕ B) : 0 < C.heavyTolerance r := by
  have := C.wholeWeight_nonneg r
  unfold heavyTolerance
  positivity
lemma pathTolerance_pos (r : A ⊕ B) : 0 < C.pathTolerance r := by
  have := C.upperPathCoefficient_nonneg r
  unfold pathTolerance
  positivity

/-- Positive retained-heavy forcing, with coefficient chosen AFTER the P2 cutoff
and a tolerance independent of that cutoff. No analytical premise is hidden. -/
theorem retained_heavy_of_cutoffs (hG : ∀ v, 0 < G.degree v)
    (γ : ℝ) (hγ : 1-1/C.mu ≤ γ) (r : A ⊕ B) (Q ℓ t : ℕ) (ht : 0 < t) (hℓ : 0 < ℓ)
    {c d : ℝ} (hc : 1 ≤ c) (hcut : 4*C.upperCutCoefficient r Q ℓ t ≤ c)
    (hd : c*(Fintype.card V : ℝ)^γ ≤ d) (hdeg : 4*C.upperCollision r+1 ≤ d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) (side : V → Bool) (hside : ProperColor G side)
    (hpath : C.p2Error G side ℓ ≤ C.pathTolerance r) (hfree : ¬C.OrientedPower G side t) :
    ∃ v : C.Label, C.Retained v ∧ C.heavyTolerance r ≤ C.labelTail G side v Q := by
  have hW := C.wholeWeight_nonneg r
  have hA := C.upperCollision_nonneg r
  have hP := C.upperPathCoefficient_nonneg r
  have hB := C.upperCutCoefficient_nonneg r Q ℓ t
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hd0 : 0 < d := by linarith
  have h1 : C.upperCollision r/d ≤ (1/4 : ℝ) := (div_le_iff₀ hd0).mpr (by linarith)
  have h2 : C.upperCutCoefficient r Q ℓ t/c ≤ (1/4 : ℝ) := (div_le_iff₀ hc0).mpr (by linarith)
  have h3 : C.upperPathCoefficient r*C.p2Error G side ℓ ≤ (1/4 : ℝ) := by
    apply (mul_le_mul_of_nonneg_left hpath hP).trans
    unfold pathTolerance
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hh := C.critical_frontier_bound G hG γ hγ hc hd hmin side hside r Q ℓ t ht hℓ hfree
  by_contra hn
  have hv (v : C.Label) (hr : C.Retained v) : C.labelTail G side v Q ≤ C.heavyTolerance r := by
    exact (lt_of_not_ge (fun h => hn ⟨v,hr,h⟩)).le
  have hs : C.retainedMass G side Q ≤ Fintype.card C.Label * C.heavyTolerance r := by
    unfold retainedMass
    calc
      _ ≤ ∑ _v ∈ univ.filter C.Retained, C.heavyTolerance r :=
        sum_le_sum (fun v hv' => hv v (mem_filter.mp hv').2)
      _ ≤ ∑ _v : C.Label, C.heavyTolerance r :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (C.heavyTolerance_pos r).le)
      _ = _ := by simp
  have h4 : C.wholeWeight r*C.retainedMass G side Q ≤ (1/8 : ℝ) := by
    apply (mul_le_mul_of_nonneg_left hs hW).trans
    unfold heavyTolerance
    have hden : 0 < 8*(C.wholeWeight r+1)*(Fintype.card C.Label+1 : ℝ) := by positivity
    rw [show C.wholeWeight r * (Fintype.card C.Label * (1 / (8*(C.wholeWeight r+1)*(Fintype.card C.Label+1 : ℝ)))) =
      (C.wholeWeight r*Fintype.card C.Label) / (8*(C.wholeWeight r+1)*(Fintype.card C.Label+1 : ℝ)) by ring]
    apply (div_le_iff₀ hden).mpr
    nlinarith [show (0 : ℝ) ≤ Fintype.card C.Label from Nat.cast_nonneg _]
  linarith

end Erdos571.CoronaFrontier.Core
