import Submission.CoreThreshold
import Submission.Routing

/-!
# Local routing budgets at the selected scale

The cut-density and host-order bounds give `Λ`. The floor estimates are needed
in both directions: upper bounds control the used degree and the forbidden sets,
while lower bounds control saturation and the number of ports.
-/

namespace Erdos184.CoreThreshold.LocalRouting

open scoped BigOperators

/-- Density used for routing inside a cluster. -/
noncomputable def cutDensity (c : ℝ) : ℝ := c ^ 3 / 80

/-- Minimum order of a cluster. -/
noncomputable def hostMin (q c : ℝ) : ℝ := q * c ^ 2 / 2

/-- Lower bound on the host order times its cut density. -/
noncomputable def lossScale (q c : ℝ) : ℝ := q * c ^ 5 / 160

/-- Maximum length of any routed path. -/
noncomputable def lengthCap (c : ℝ) : ℕ := ⌈8 / cutDensity c⌉₊

/-- Maximum endpoint load at a vertex. -/
noncomputable def endpointCap (q c : ℝ) : ℕ := ⌊q * c ^ 10 / 1000000⌋₊

/-- Maximum batch size, numerically equal to the endpoint cap. -/
noncomputable abbrev batchCap (q c : ℝ) : ℕ := endpointCap q c

/-- Maximum number of internal visits at a vertex. -/
noncomputable def visitCap (q c : ℝ) : ℕ := ⌊lossScale q c / 64⌋₊

/-- The real bound on the request count. -/
noncomputable def requestMass (q c : ℝ) : ℝ := q ^ 2 * c ^ 100 / 2000000

/-- The integer request bound supplied to the routing lemma. -/
noncomputable def requestCap (q c : ℝ) : ℕ := ⌊requestMass q c⌋₊

lemma requestMass_eq (q c : ℝ) : requestMass q c = q * attachment q c := by
  rw [requestMass, attachment_eq]
  ring

lemma request_le_cap {q c : ℝ} {m : ℕ} (hm : (m : ℝ) ≤ requestMass q c) :
    m ≤ requestCap q c := Nat.le_floor hm

/-- For `c ≥ q^(-ε)`, every `q * c^m` dominates the corresponding power of `q`. -/
lemma rpow_le_order_mul_pow {q c ε : ℝ} (hq : 0 < q) (hc : q ^ (-ε) ≤ c) (m : ℕ) :
    q ^ (1 - (m : ℝ) * ε) ≤ q * c ^ m := by
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hq.le _) hc m
  rw [← Real.rpow_mul_natCast hq.le] at h
  rw [show 1 - (m : ℝ) * ε = 1 + (-ε) * (m : ℝ) by ring, Real.rpow_add hq, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left h hq.le

private lemma half_le_natFloor {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  linarith only [hx, Nat.lt_floor_add_one x]

/-- Numeric hypotheses of local routing, with room for the endpoints of other
requests in a batch and for all ports in the static forbidden set. -/
structure Budget (q c : ℝ) : Prop where
  cut_pos : 0 < cutDensity c
  lambda_le {w : ℝ} : hostMin q c ≤ w → lossScale q c ≤ cutDensity c * w
  length_ge : 8 ≤ cutDensity c * (lengthCap c : ℝ)
  length_le : (lengthCap c : ℝ) + 1 ≤ 1024 / c ^ 3
  endpoint_pos : 0 < endpointCap q c
  visits_pos : 0 < visitCap q c
  endpoint_lower : q * c ^ 10 / 2000000 ≤ (endpointCap q c : ℝ)
  visits_lower : lossScale q c / 128 ≤ (visitCap q c : ℝ)
  degree_le : ((endpointCap q c + 2 * visitCap q c : ℕ) : ℝ) ≤ lossScale q c / 8
  port_quotient_le : requestMass q c / (endpointCap q c : ℝ) ≤ q * c ^ 90
  size_le_real {F₀ : ℝ} : F₀ ≤ 2 * (batchCap q c : ℝ) + q * c ^ 90 →
    F₀ + (batchCap q c : ℝ) * ((lengthCap c : ℝ) + 1) +
      requestMass q c * (lengthCap c : ℝ) / (visitCap q c : ℝ) ≤ lossScale q c / 8

/-- The size budget with the integer request cap expected by `Routing.exists_routing`. -/
lemma Budget.size_le {q c : ℝ} (h : Budget q c) {F₀ : ℕ}
    (hF : (F₀ : ℝ) ≤ 2 * (batchCap q c : ℝ) + q * c ^ 90) :
    (F₀ : ℝ) + (batchCap q c : ℝ) * ((lengthCap c : ℝ) + 1) +
      (requestCap q c : ℝ) * (lengthCap c : ℝ) / (visitCap q c : ℝ) ≤ lossScale q c / 8 := by
  have hm : (requestCap q c : ℝ) ≤ requestMass q c := by
    apply Nat.floor_le
    unfold requestMass
    positivity
  have ht := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (lengthCap c)))
    (Nat.cast_nonneg (visitCap q c))
  exact (add_le_add_right ht _).trans (h.size_le_real hF)

/-- When the total port load is bounded by `M` and each port accounts for at least
`D` incidences, there are at most `M/D` ports. -/
lemma Budget.ports_le {q c : ℝ} (h : Budget q c) {p : ℕ}
    (hp : (p : ℝ) * (endpointCap q c : ℝ) ≤ requestMass q c) :
    (p : ℝ) ≤ requestMass q c / (endpointCap q c : ℝ) ∧ (p : ℝ) ≤ q * c ^ 90 := by
  have hp' := (le_div_iff₀ (Nat.cast_pos.mpr h.endpoint_pos : 0 < (endpointCap q c : ℝ))).mpr hp
  exact ⟨hp', hp'.trans h.port_quotient_le⟩

/-- A cap allowing two endpoints per batch request and all the ports fits the
static-forbidden-set budget. -/
lemma Budget.forbidden_le_of_ports {q c : ℝ} (h : Budget q c) {F₀ p : ℕ}
    (hF : F₀ ≤ 2 * batchCap q c + p) (hp : (p : ℝ) * (endpointCap q c : ℝ) ≤ requestMass q c) :
    (F₀ : ℝ) ≤ 2 * (batchCap q c : ℝ) + q * c ^ 90 := by
  have hF' : (F₀ : ℝ) ≤ 2 * (batchCap q c : ℝ) + p := by exact_mod_cast hF
  linarith only [hF', (h.ports_le hp).2]

/-- Count ports in the host using the crossing-degree sum on the host side. -/
theorem Budget.ports_le_of_crossEdges {q c : ℝ} (h : Budget q c) {V : Type*}
    (G : SimpleGraph V) {W R P : Finset V} (hP : P ⊆ W)
    (hdeg : ∀ v ∈ P, endpointCap q c ≤ CutDense.degreeIn G R v)
    (hcross : (CutDense.crossEdges G W R : ℝ) ≤ requestMass q c) :
    (P.card : ℝ) ≤ requestMass q c / (endpointCap q c : ℝ) ∧ (P.card : ℝ) ≤ q * c ^ 90 := by
  have hsum : P.card * endpointCap q c ≤ CutDense.crossEdges G W R := by
    calc
      _ = ∑ _v ∈ P, endpointCap q c := by simp
      _ ≤ ∑ v ∈ P, CutDense.degreeIn G R v := Finset.sum_le_sum hdeg
      _ ≤ _ := Finset.sum_le_sum_of_subset hP
  have hsum' : (P.card : ℝ) * (endpointCap q c : ℝ) ≤ CutDense.crossEdges G W R := by
    exact_mod_cast hsum
  exact h.ports_le (hsum'.trans hcross)

/-- An explicit sufficient lower bound on `q` for all the local routing inequalities. -/
theorem budget_of_large_order {q c : ℝ} (hq : (2000000 : ℝ) ^ 2 ≤ q)
    (hc : q ^ (-(1 / 2000) : ℝ) ≤ c) (hcU : c ≤ 1 / 4) : Budget q c := by
  have hq1 : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 2000000 ^ (2 : ℕ)).trans hq
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hc0 : 0 < c := (Real.rpow_pos_of_pos hq0 _).trans_le hc
  have hc1 : c ≤ 1 := hcU.trans (by norm_num)
  have hc3 : 0 < c ^ (3 : ℕ) := by positivity
  have hα : 0 < cutDensity c := by unfold cutDensity; positivity
  have hΛ : 0 < lossScale q c := by unfold lossScale; positivity
  have hM : 0 ≤ requestMass q c := by unfold requestMass; positivity
  have hqroot : (2000000 : ℝ) ≤ Real.sqrt q := Real.le_sqrt_of_sq_le hq
  have hroot (m : ℕ) (hm : m ≤ 10) : Real.sqrt q ≤ q * c ^ m := by
    have hm' : (m : ℝ) ≤ 10 := by exact_mod_cast hm
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hm'])).trans
      (rpow_le_order_mul_pow hq0 hc m)
  have hDr : 2 ≤ q * c ^ 10 / 1000000 := by
    linarith only [hqroot.trans (hroot 10 (by decide))]
  have hTr : 2 ≤ lossScale q c / 64 := by
    unfold lossScale
    linarith only [hqroot.trans (hroot 5 (by decide))]
  have hDlo : q * c ^ 10 / 2000000 ≤ (endpointCap q c : ℝ) := by
    unfold endpointCap
    convert half_le_natFloor hDr using 1
    ring
  have hDhi : (endpointCap q c : ℝ) ≤ q * c ^ 10 / 1000000 := Nat.floor_le (by positivity)
  have hTlo : lossScale q c / 128 ≤ (visitCap q c : ℝ) := by
    unfold visitCap
    convert half_le_natFloor hTr using 1
    ring
  have hThi : (visitCap q c : ℝ) ≤ lossScale q c / 64 := Nat.floor_le (by positivity)
  have hDpos : 0 < endpointCap q c := Nat.floor_pos.mpr (by linarith only [hDr])
  have hTpos : 0 < visitCap q c := Nat.floor_pos.mpr (by linarith only [hTr])
  have hL8 : 8 ≤ cutDensity c * (lengthCap c : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hα).mp (Nat.le_ceil _)
  have hLu : (lengthCap c : ℝ) + 1 ≤ 1024 / c ^ 3 := by
    have hce : (lengthCap c : ℝ) < 8 / cutDensity c + 1 := Nat.ceil_lt_add_one (by positivity)
    have h8 : 8 / cutDensity c = 640 / c ^ 3 := by unfold cutDensity; field_simp; ring
    rw [h8] at hce
    have h2 : (2 : ℝ) ≤ 384 / c ^ 3 := (le_div_iff₀ hc3).mpr (by
      linarith only [pow_le_one₀ hc0.le hc1 (n := 3)])
    have hsplit : (1024 : ℝ) / c ^ 3 = 640 / c ^ 3 + 384 / c ^ 3 := by ring
    rw [hsplit]
    linarith only [hce, h2]
  have hLu' : (lengthCap c : ℝ) ≤ 1024 / c ^ 3 := by linarith only [hLu]
  have hq5 : 0 ≤ q * c ^ 5 := by positivity
  have hsmall (k m : ℕ) (hkm : k ≤ m) : c ^ m ≤ (1 / 4 : ℝ) ^ k :=
    (pow_le_pow_of_le_one hc0.le hc1 hkm).trans (pow_le_pow_left₀ hc0.le hcU k)
  have hstatic : 2 * (batchCap q c : ℝ) ≤ lossScale q c / 64 := by
    unfold lossScale
    have h5 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hc0.le hc1 (show 5 ≤ (10 : ℕ) by decide)) hq0.le
    exact (show 2 * (endpointCap q c : ℝ) ≤ q * c ^ 5 / 10240 by
      linarith only [hDhi, h5, hq5]).trans_eq (by ring)
  have hbatch : (batchCap q c : ℝ) * ((lengthCap c : ℝ) + 1) ≤ lossScale q c / 64 := by
    have h2 := mul_le_mul_of_nonneg_left (hsmall 2 2 le_rfl) hq5
    calc
      _ ≤ (q * c ^ 10 / 1000000) * (1024 / c ^ 3) :=
        mul_le_mul hDhi hLu (by positivity) (by positivity)
      _ = (1024 / 1000000 : ℝ) * (q * c ^ 5 * c ^ 2) := by field_simp
      _ ≤ _ := by unfold lossScale; norm_num at h2; linarith only [h2, hq5]
  have hpCost : q * c ^ 90 ≤ lossScale q c / 64 := by
    have hp := mul_le_mul_of_nonneg_left (hsmall 8 85 (by decide)) hq5
    rw [show c ^ 90 = c ^ 5 * c ^ 85 by ring, ← mul_assoc]
    unfold lossScale
    norm_num at hp
    linarith only [hp, hq5]
  have hsat : requestMass q c * (lengthCap c : ℝ) / (visitCap q c : ℝ) ≤
      lossScale q c / 32 := by
    calc
      _ ≤ (requestMass q c * (1024 / c ^ 3)) / (lossScale q c / 128) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hLu' hM) (by positivity) hTlo
      _ = (128 * 160 * 1024 / 2000000 : ℝ) * (q * c ^ 92) := by
        unfold requestMass lossScale
        field_simp
      _ ≤ _ := by
        have hp := mul_le_mul_of_nonneg_left (hsmall 8 87 (by decide)) hq5
        rw [show c ^ 92 = c ^ 5 * c ^ 87 by ring, ← mul_assoc]
        unfold lossScale
        norm_num at hp
        linarith only [hp, hq5]
  refine ⟨hα, ?_, hL8, hLu, hDpos, hTpos, hDlo, hTlo, ?_, ?_, ?_⟩
  · intro w hw
    calc
      lossScale q c = cutDensity c * hostMin q c := by
        unfold lossScale cutDensity hostMin
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw hα.le
  · push_cast
    linarith only [hstatic, hThi, hΛ]
  · apply (div_le_iff₀ (Nat.cast_pos.mpr hDpos : 0 < (endpointCap q c : ℝ))).mpr
    calc
      requestMass q c = (q * c ^ 90) * (q * c ^ 10 / 2000000) := by unfold requestMass; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDlo (by positivity)
  · intro F₀ hF
    linarith only [hF, hstatic, hbatch, hpCost, hsat, hΛ]

/-- Use the numerical budget with the checked routing theorem. The forbidden-set cap
can include the other batch endpoints and all the ports. -/
theorem Budget.exists_routing {q c : ℝ} (h : Budget q c)
    {V I : Type*} [DecidableEq V] [Fintype I] [LinearOrder I]
    (H : SimpleGraph V) (W : Finset V) (x y : I → V) (forbidden : I → Finset V)
    (incompatible : I → I → Prop) {F₀ : ℕ}
    (hdense : CutDense.IsCutDense H (cutDensity c) W)
    (hW : hostMin q c ≤ (W.card : ℝ))
    (hM : (Fintype.card I : ℝ) ≤ requestMass q c) (hends : ∀ i, x i ∈ W ∧ y i ∈ W)
    (hD : ∀ v, Routing.endpointLoad Finset.univ x y v ≤ endpointCap q c)
    (hF : ∀ i, (forbidden i).card ≤ F₀ ∧ x i ∉ forbidden i ∧ y i ∉ forbidden i)
    (hF₀ : (F₀ : ℝ) ≤ 2 * (batchCap q c : ℝ) + q * c ^ 90)
    (hb : ∀ i, (Routing.earlierIncompatible incompatible i).card ≤ batchCap q c)
    (hprotect : ∀ ⦃j i⦄, j < i → incompatible j i → x i ∈ forbidden j ∧ y i ∈ forbidden j) :
    ∃ P : ∀ i, H.Walk (x i) (y i),
      Routing.IsRouting W forbidden incompatible (lengthCap c) (endpointCap q c) (visitCap q c) P :=
  Routing.exists_routing (b := batchCap q c) (M := requestCap q c)
    H W x y forbidden incompatible hdense h.cut_pos (h.lambda_le hW) h.length_ge h.visits_pos
    (request_le_cap hM) hends hD hF hb hprotect h.degree_le (h.size_le hF₀)

/-- The stronger selected-scale lower bound makes the eventual cluster minimum degree
at least `q^0.999`, even after the factor `1/4` in the partition lemma. -/
theorem high_min_of_large_order {q c : ℝ} (hq : (4 : ℝ) ^ (2000 : ℕ) ≤ q)
    (hc : q ^ (-(1 / 200000) : ℝ) ≤ c) : q ^ (999 / 1000 : ℝ) ≤ q * c ^ 3 / 4 := by
  have hq1 : 1 ≤ q := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)).trans hq
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have h4 := Real.rpow_le_rpow (by positivity : 0 ≤ (4 : ℝ) ^ (2000 : ℕ)) hq
    (by norm_num : 0 ≤ (1 / 2000 : ℝ))
  have h4' : 4 ≤ q ^ (1 / 2000 : ℝ) := by
    rw [show (1 / 2000 : ℝ) = ((2000 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by decide : (2000 : ℕ) ≠ 0)] at h4
    simpa only [show ((2000 : ℕ) : ℝ)⁻¹ = (1 / 2000 : ℝ) by norm_num] using h4
  calc
    _ ≤ q ^ (999 / 1000 : ℝ) * q ^ (1 / 2000 : ℝ) / 4 := by
      have h := mul_le_mul_of_nonneg_left h4' (Real.rpow_nonneg hq0.le (999 / 1000 : ℝ))
      linarith only [h]
    _ = q ^ (1999 / 2000 : ℝ) / 4 := by
      rw [← Real.rpow_add hq0, show (999 / 1000 : ℝ) + 1 / 2000 = 1999 / 2000 by norm_num]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact (Real.rpow_le_rpow_of_exponent_le hq1
        (show (1999 / 2000 : ℝ) ≤ 1 - ((3 : ℕ) : ℝ) * (1 / 200000) by norm_num)).trans
        (rpow_le_order_mul_pow hq0 hc 3)

end Erdos184.CoreThreshold.LocalRouting

namespace Erdos184.CoreThreshold

open LocalRouting

variable {V : Type*} {G : SimpleGraph V} {U C S : Finset V} {d c : ℝ}

/-- Partition the chosen core into cut-dense hosts of the order needed by the budget. -/
theorem Selection.exists_cluster_partition [DecidableEq V] (h : Selection G U d C S c) :
    ∃ P : Finpartition C,
      (P.parts.card : ℝ) * c ≤ 2 ∧
      (∑ a ∈ P.parts, (CutDense.crossEdges G a (C \ a) : ℝ)) ≤
        cutDensity c * (C.card : ℝ) ^ 2 ∧
      ∀ a ∈ P.parts, hostMin (U.card : ℝ) c ≤ (a.card : ℝ) ∧
        MinDegreeOn G a ((U.card : ℝ) * c ^ 3 / 4) ∧ CutDense.IsCutDense G (cutDensity c) a := by
  have hc0 := h.scale_pos
  have hc1 := h.scale_upper.trans (show (1 / 4 : ℝ) ≤ 1 by norm_num)
  have hd0 : 0 ≤ cutDensity c := by unfold cutDensity; positivity
  have hdmax : cutDensity c ≤ c ^ 3 / 16 := by
    unfold cutDensity
    linarith only [show 0 ≤ c ^ 3 by positivity]
  have hcard : (C.card : ℝ) ≤ U.card := by exact_mod_cast Finset.card_le_card h.isCore.subset
  have hdeg (v : V) (hv : v ∈ C) : c * (C.card : ℝ) ≤ (CutDense.degreeIn G C v : ℝ) :=
    (mul_le_mul_of_nonneg_left hcard hc0.le).trans (h.isCore.minDegree v hv)
  obtain ⟨P, hcount, hcross, hP⟩ := CutDense.exists_partition_on G C hc0 hc1 hd0 hdmax hdeg
  have hsize' : hostMin (U.card : ℝ) c ≤ c * (C.card : ℝ) / 2 := by
    have hm := mul_le_mul_of_nonneg_left h.threshold_le_card hc0.le
    unfold hostMin
    linarith only [hm]
  have hdegree' : (U.card : ℝ) * c ^ 3 / 4 ≤ c ^ 2 * (C.card : ℝ) / 4 := by
    have hm := mul_le_mul_of_nonneg_left h.threshold_le_card (sq_nonneg c)
    linarith only [hm]
  exact ⟨P, hcount, hcross, fun a ha ↦
    ⟨hsize'.trans (hP a ha).1, fun v hv ↦ hdegree'.trans ((hP a ha).2.1 v hv), (hP a ha).2.2⟩⟩

universe u

/-- One dyadic cutoff suffices for threshold selection, the local routing budget,
and the lower bound `q^0.999` on the partition's guaranteed minimum degree. -/
theorem exists_selection_with_routing_budget :
    ∃ J : ℕ, ∀ j ≥ J, ∀ {V : Type u} (G : SimpleGraph V) (U : Finset V), On G U →
      (2 : ℝ) ^ j + 1 ≤ (U.card : ℝ) →
      (U.card : ℝ) ≤ 3 * (2 : ℝ) ^ j * orderFactor j ^ 2 →
      (2 : ℝ) ^ j * (U.card : ℝ) / 2 ≤ edgeCount G →
      ∃ C S c, Selection G U ((2 : ℝ) ^ j) C S c ∧ Budget (U.card : ℝ) c ∧
        (U.card : ℝ) ^ (999 / 1000 : ℝ) ≤ (U.card : ℝ) * c ^ 3 / 4 := by
  obtain ⟨J, hJ⟩ := exists_selection.{u}
  have hpow : Filter.Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  let Q : ℝ := max ((2000000 : ℝ) ^ 2) ((4 : ℝ) ^ (2000 : ℕ))
  obtain ⟨J', hJ'⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hpow Q)
  refine ⟨max J J', fun j hj V G U hG hq hqu he ↦ ?_⟩
  obtain ⟨C, S, c, hC⟩ := hJ j ((le_max_left J J').trans hj) G U hG hq hqu he
  have hu : Q ≤ (U.card : ℝ) := (hJ' j ((le_max_right J J').trans hj)).trans (by linarith only [hq])
  exact ⟨C, S, c, hC, budget_of_large_order ((le_max_left _ _).trans hu) hC.scale_lower hC.scale_upper,
    high_min_of_large_order ((le_max_right _ _).trans hu) hC.scale_lower_strong⟩

end Erdos184.CoreThreshold
