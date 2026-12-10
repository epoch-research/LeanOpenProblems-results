import Submission.QuadrangleLatin713
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Trimming at the four-cycle edge bound

The C₄-free case of the first step of §2.1 of `non-fano-713.md`.
We use `QuadrangleLatin713.Linear` without changing its definition. Point and
line labels both run through the original vertex type, even after trimming.
All pairs are ordered, and we charge the entire diagonal to the missing pairs.

The key identity (`missing_add_energy`) is
`M + ∑ (d_v - q)² = 2n² - (2q - 1)·2e`, where `q = √n`. Indeed, the disjoint
sets of off-diagonal pairs in the vertex neighborhoods have total size `n² - M`.
After dividing the identity by `n²`, the left side is `budget G`.
`trim_mass_loss` bounds the cost of isolating the vertices above `(1+t)q` by
charging their incident edges to their squared degree errors. Thus one can use
`missingFraction_trim_le_of_deficit` for an arbitrary cutoff, or `highDensity_trim`
for the limit theorem with the explicit choice `t = (budget G)^(1/3)`.
-/

noncomputable section
namespace DesignTrim713

open SimpleGraph Finset Filter
open QuadrangleLatin713 (Linear)
open scoped Classical Topology

variable {V : Type*} (G : SimpleGraph V)

/-- C₄ here is mathlib's ordinary (not necessarily induced) cycle on four vertices. -/
theorem free_cycleGraph_four_iff_linear : (cycleGraph 4).Free G ↔ Linear G := by
  constructor
  · intro hf a b x y hab hax hbx hay hby
    by_contra hxy
    apply hf
    let f : Fin 4 → V := ![a, x, b, y]
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim ((by decide : ¬ _) hij)
        | exact hax | exact hax.symm | exact hbx | exact hbx.symm
        | exact hay | exact hay.symm | exact hby | exact hby.symm
    · intro i j
      change f i = f j → i = j
      fin_cases i <;> fin_cases j <;>
        simp [f, hab, hab.symm, hxy, Ne.symm hxy, hax.ne, hax.ne.symm,
          hbx.ne, hbx.ne.symm, hay.ne, hay.ne.symm, hby.ne, hby.ne.symm]
  · rintro hl ⟨f⟩
    have h02 : f 0 ≠ f 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (f.injective h)
    have h (i j : Fin 4) (hij : (cycleGraph 4).Adj i j) : G.Adj (f i) (f j) :=
      f.toHom.map_adj hij
    have he := hl h02 (h 0 1 (by decide)) (h 2 1 (by decide))
      (h 0 3 (by decide)) (h 2 3 (by decide))
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective he)

theorem linear_of_le {H : SimpleGraph V} (h : H ≤ G) (hl : Linear G) : Linear H :=
  fun hab hax hbx hay hby => hl hab (h hax) (h hbx) (h hay) (h hby)

variable [Fintype V]

theorem linear_iff_card_commonNeighbors_le_one : Linear G ↔
    ∀ a b : V, a ≠ b → Fintype.card (G.commonNeighbors a b) ≤ 1 := by
  constructor
  · intro hl a b hab
    apply Fintype.card_le_one_iff.mpr
    intro x y; exact Subtype.ext (hl hab x.prop.1 x.prop.2 y.prop.1 y.prop.2)
  · intro h a b x y hab hax hbx hay hby
    exact congrArg Subtype.val ((Fintype.card_le_one_iff.mp (h a b hab))
      ⟨x, hax, hbx⟩ ⟨y, hay, hby⟩)

/-- Distinct ordered pairs with a common neighbor. -/
def joinedPairs : Finset (V × V) := univ.biUnion fun z => (G.neighborFinset z).offDiag

/-- The diagonal and the distinct ordered pairs with no common neighbor. -/
def missingPairs : Finset (V × V) := (joinedPairs G)ᶜ

abbrev missingCount : ℕ := (missingPairs G).card

theorem mem_joinedPairs {p : V × V} : p ∈ joinedPairs G ↔
    p.1 ≠ p.2 ∧ ∃ z, G.Adj p.1 z ∧ G.Adj p.2 z := by
  constructor
  · intro hp
    obtain ⟨z, _, hz⟩ := mem_biUnion.mp hp
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hz
    exact ⟨hne, z, ((G.mem_neighborFinset _ _).mp hx).symm,
      ((G.mem_neighborFinset _ _).mp hy).symm⟩
  · rintro ⟨hne, z, hx, hy⟩
    exact mem_biUnion.mpr ⟨z, mem_univ _, mem_offDiag.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hx.symm, (G.mem_neighborFinset _ _).mpr hy.symm, hne⟩⟩

theorem mem_missingPairs {p : V × V} : p ∈ missingPairs G ↔
    p.1 = p.2 ∨ ¬ ∃ z, G.Adj p.1 z ∧ G.Adj p.2 z := by
  rw [missingPairs, mem_compl, mem_joinedPairs]
  by_cases h : p.1 = p.2 <;> simp [h]

/-- Off the exceptional set one has a *unique* join (dually, a unique meet). -/
theorem notMem_missingPairs_iff (hl : Linear G) {p : V × V} : p ∉ missingPairs G ↔
    p.1 ≠ p.2 ∧ ∃! z, G.Adj p.1 z ∧ G.Adj p.2 z := by
  simp only [missingPairs, mem_compl, not_not, mem_joinedPairs]
  constructor
  · rintro ⟨hne, z, ha, hb⟩
    exact ⟨hne, z, ⟨ha, hb⟩, fun y hy => hl hne hy.1 hy.2 ha hb⟩
  · rintro ⟨hne, h⟩; exact ⟨hne, h.exists⟩

/-- Wedges with distinct endpoints are counted exactly once, by their centers. -/
theorem card_joinedPairs (hl : Linear G) : (joinedPairs G).card =
    ∑ v, (G.degree v ^ 2 - G.degree v) := by
  rw [joinedPairs, card_biUnion]
  · simp only [offDiag_card, card_neighborFinset_eq_degree, sq]
  · intro u _ v _ huv
    apply Finset.disjoint_left.mpr
    intro p hu hv
    obtain ⟨a, b, hne⟩ := mem_offDiag.mp hu
    obtain ⟨c, d, _⟩ := mem_offDiag.mp hv
    simp only [mem_neighborFinset] at a b c d
    exact huv (hl hne a.symm b.symm c.symm d.symm)

theorem missing_add_wedges (hl : Linear G) : missingCount G +
    ∑ v, (G.degree v ^ 2 - G.degree v) = Fintype.card V ^ 2 := by
  rw [← card_joinedPairs G hl]
  simpa only [missingCount, missingPairs, Fintype.card_prod, sq]
    using card_compl_add_card (joinedPairs G)

/-- The number of original labels, as a real number. -/
abbrev orderR (W : Type*) [Fintype W] : ℝ := Fintype.card W

/-- The real scale `q = √n`; no field order is involved. -/
def scale (W : Type*) [Fintype W] : ℝ := Real.sqrt (orderR W)

@[simp] theorem scale_sq (W : Type*) [Fintype W] : scale W ^ 2 = orderR W :=
  Real.sq_sqrt (Nat.cast_nonneg _)

theorem scale_nonneg (W : Type*) [Fintype W] : 0 ≤ scale W := Real.sqrt_nonneg _

/-- Total degree, with the normalization `S = 2e`. -/
def twiceEdges : ℝ := 2 * G.edgeFinset.card

theorem sum_degree_real : ∑ v, (G.degree v : ℝ) = twiceEdges G := by
  unfold twiceEdges; exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Squared degree error about the real scale (not about the average degree). -/
def energy : ℝ := ∑ v, ((G.degree v : ℝ) - scale V) ^ 2

theorem energy_nonneg : 0 ≤ energy G := sum_nonneg fun _ _ => sq_nonneg _

/-- Exact, finite concentration identity. Both terms on the left are nonnegative. -/
theorem missing_add_energy (hl : Linear G) : (missingCount G : ℝ) + energy G =
    2 * orderR V ^ 2 - (2 * scale V - 1) * twiceEdges G := by
  have hw := congrArg (fun s : ℕ => (s : ℝ)) (missing_add_wedges G hl)
  push_cast [Nat.cast_sub (Nat.le_self_pow (by decide : 2 ≠ 0) _)] at hw
  rw [sum_sub_distrib, sum_degree_real] at hw
  have hE : energy G = (∑ v, (G.degree v : ℝ) ^ 2) - 2 * scale V * twiceEdges G +
      orderR V * scale V ^ 2 := by
    calc
      energy G = ∑ v, ((G.degree v : ℝ)^2 - (2 * scale V) * G.degree v + scale V^2) := by
        apply sum_congr rfl; intro v _; ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_degree_real]; simp
  rw [hE, scale_sq]
  dsimp only [orderR] at *; linarith

/-- Pure C₄-free upper bound, with explicit additive term `n` (also for `n = 0`). -/
theorem twice_card_edges_le (hl : Linear G) : 2 * (G.edgeFinset.card : ℝ) ≤
    orderR V * scale V + orderR V := by
  by_cases hz : Fintype.card V = 0
  · have he := G.card_edgeFinset_le_card_choose_two
    have he0 : G.edgeFinset.card = 0 := Nat.eq_zero_of_le_zero (he.trans_eq (by simp [hz]))
    simp [he0, orderR, hz]
  have hn : 1 ≤ orderR V := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hq : 1 ≤ scale V := Real.one_le_sqrt.mpr hn
  have hs := missing_add_energy G hl
  change twiceEdges G ≤ _
  apply le_of_mul_le_mul_left (a := 2 * scale V - 1) _ (by linarith)
  have hnq := congrArg (fun r : ℝ => orderR V * r) (scale_sq V)
  nlinarith [energy_nonneg G, Nat.cast_nonneg (α := ℝ) (missingCount G),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) (sub_nonneg.mpr hq)]

theorem c4free_edge_bound (hf : (cycleGraph 4).Free G) : 2 * (G.edgeFinset.card : ℝ) ≤
    orderR V * scale V + orderR V :=
  twice_card_edges_le G ((free_cycleGraph_four_iff_linear G).mp hf)

/-! ## Normalizations -/

/-- The true edge density in the question, with real exponent `3/2`. -/
def edgeDensity : ℝ := (G.edgeFinset.card : ℝ) / orderR V ^ (3/2 : ℝ)

/-- The normalized total degree `2e/(n√n)` has target one. -/
def mass : ℝ := twiceEdges G / (orderR V * scale V)

theorem mass_eq_two_mul_edgeDensity : mass G = 2 * edgeDensity G := by
  have h : orderR V ^ (3/2 : ℝ) = orderR V * scale V := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add_of_nonneg
      (Nat.cast_nonneg _) (by norm_num) (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]; rfl
  rw [mass, twiceEdges, edgeDensity, h]; ring

theorem mass_mono {H : SimpleGraph V} (hle : H ≤ G) : mass H ≤ mass G := by
  have h : (H.edgeFinset.card : ℝ) ≤ G.edgeFinset.card := by
    exact_mod_cast card_le_card (edgeFinset_mono hle)
  unfold mass twiceEdges
  exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg (Nat.cast_nonneg _) (scale_nonneg V))

/-- A single dimensionless error controls both missing pairs and degree concentration. -/
def budget : ℝ := ((missingCount G : ℝ) + energy G) / orderR V ^ 2

theorem budget_nonneg : 0 ≤ budget G :=
  div_nonneg (add_nonneg (Nat.cast_nonneg _) (energy_nonneg G)) (sq_nonneg _)

theorem card_le_missingCount : Fintype.card V ≤ missingCount G := by
  let f (v : V) : missingPairs G := ⟨(v,v), (mem_missingPairs G).2 (Or.inl rfl)⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f
    (fun v w h => congrArg (fun p : missingPairs G => p.val.1) h)

theorem budget_pos (hn : 0 < orderR V) : 0 < budget G := by
  have h : orderR V ≤ (missingCount G : ℝ) := by exact_mod_cast card_le_missingCount G
  exact div_pos (by linarith [energy_nonneg G]) (sq_pos_of_pos hn)

theorem missingFraction_le_budget : (missingCount G : ℝ) / orderR V^2 ≤ budget G :=
  div_le_div_of_nonneg_right (le_add_of_nonneg_right (energy_nonneg G)) (sq_nonneg _)

theorem energyFraction_le_budget : energy G / orderR V^2 ≤ budget G :=
  div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (sq_nonneg _)

/-- Exact normalized form: the error is determined just by order and edge density. -/
theorem budget_eq (hl : Linear G) (hn : 0 < orderR V) : budget G =
    2 - (2 - (scale V)⁻¹) * mass G := by
  have hq : 0 < scale V := Real.sqrt_pos.2 hn
  rw [budget, missing_add_energy G hl, mass, ← scale_sq V]
  field_simp [hq.ne']

/-- A one-sided edge deficit suffices; the finite-size correction is `1/√n`. -/
theorem budget_le_of_deficit (hl : Linear G) (hn : 0 < Fintype.card V) {ε : ℝ} (hε : 0 ≤ ε)
    (he : 1 - ε ≤ mass G) : budget G ≤ 2 * ε + (scale V)⁻¹ := by
  have hq : 1 ≤ scale V := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hi := inv_le_one_of_one_le₀ hq
  rw [budget_eq G hl (by exact_mod_cast hn)]
  have hh := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 2 - (scale V)⁻¹)
  nlinarith [mul_nonneg (inv_nonneg.mpr (scale_nonneg V)) hε]

/-! ## Deleting stars, without deleting labels -/

/-- Isolate every vertex in `s`, leaving the graph on its original type. -/
def isolate (s : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∉ s ∧ b ∉ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype V] in
theorem isolate_le (s : Finset V) : isolate G s ≤ G := fun _ _ h => h.1

theorem degree_isolate_of_mem {s : Finset V} {v : V} (h : v ∈ s) :
    (isolate G s).degree v = 0 := (degree_eq_zero _ _).mpr fun _ ha => ha.2.1 h

/-- Each deleted edge is charged to at least one of its endpoints in `s`. -/
theorem edges_le_isolate_add (s : Finset V) : G.edgeFinset.card ≤
    (isolate G s).edgeFinset.card + ∑ v ∈ s, G.degree v := by
  have hs : G.edgeFinset ⊆ (isolate G s).edgeFinset ∪ s.biUnion (fun v => G.incidenceFinset v) := by
    intro e
    induction e using Sym2.ind with | _ a b =>
    intro he
    have hab : G.Adj a b := G.mem_edgeFinset.mp he
    by_cases ha : a ∈ s
    · exact mem_union_right _ <| mem_biUnion.mpr ⟨a, ha, (G.mem_incidenceFinset _ _).mpr
        (G.mk'_mem_incidenceSet_left_iff.mpr hab)⟩
    by_cases hb : b ∈ s
    · exact mem_union_right _ <| mem_biUnion.mpr ⟨b, hb, (G.mem_incidenceFinset _ _).mpr
        (G.mk'_mem_incidenceSet_right_iff.mpr hab)⟩
    exact mem_union_left _ <| (isolate G s).mem_edgeFinset.mpr ⟨hab, ha, hb⟩
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ _ := card_union_le ..
    _ ≤ _ := by
      simpa only [card_incidenceFinset_eq_degree] using
        Nat.add_le_add_left (card_biUnion_le (s := s) (t := fun v => G.incidenceFinset v)) _

/-- Vertices above the real cutoff `(1+t)√n`. -/
def high (t : ℝ) : Finset V := univ.filter fun v => (1+t) * scale V < G.degree v

@[simp] theorem mem_high {t : ℝ} {v : V} : v ∈ high G t ↔ (1+t) * scale V < G.degree v := by
  simp [high]

/-- The trimmed spanning subgraph. -/
def trim (t : ℝ) : SimpleGraph V := isolate G (high G t)

/-- Integer bound used in place of the real degree cutoff. -/
def cap (W : Type*) [Fintype W] (t : ℝ) : ℕ := ⌈(1+t) * scale W⌉₊

theorem trim_le (t : ℝ) : trim G t ≤ G := isolate_le G _

theorem maxDegree_trim_le (t : ℝ) : (trim G t).maxDegree ≤ cap V t := by
  apply maxDegree_le_of_forall_degree_le
  intro v
  by_cases hv : v ∈ high G t
  · rw [trim, degree_isolate_of_mem G hv]; exact Nat.zero_le _
  · have hle := le_of_not_gt (mt (mem_high G).mpr hv)
    apply (degree_le_of_le (v := v) (trim_le G t)).trans
    exact_mod_cast hle.trans (Nat.le_ceil _)

/-- A high-degree vertex pays for its incident edges from its squared degree error. -/
private theorem tail_scalar {q d t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (hd : (1+t)*q ≤ d) :
    t^2 * q * d ≤ (1+t) * (d-q)^2 := by
  have hx : t*q ≤ d-q := by linarith
  have hx' : 0 ≤ d-q := (mul_nonneg ht hq).trans hx
  have hy : t*d ≤ (1+t)*(d-q) := by nlinarith only [hd]
  calc
    t^2*q*d = (t*q)*(t*d) := by ring
    _ ≤ (d-q)*((1+t)*(d-q)) := mul_le_mul hx hy (mul_nonneg ht (by linarith)) hx'
    _ = _ := by ring

theorem high_degree_sum_le {t : ℝ} (ht : 0 ≤ t) :
    t^2 * scale V * ∑ v ∈ high G t, (G.degree v : ℝ) ≤ (1+t) * energy G := by
  calc
    _ = ∑ v ∈ high G t, t^2 * scale V * G.degree v := mul_sum ..
    _ ≤ ∑ v ∈ high G t, (1+t) * ((G.degree v : ℝ) - scale V)^2 :=
      sum_le_sum fun v hv => tail_scalar (scale_nonneg V) ht ((mem_high G).mp hv).le
    _ = (1+t) * ∑ v ∈ high G t, ((G.degree v : ℝ) - scale V)^2 := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)) (by linarith)

/-- Quantitative edge loss for an arbitrary graph. No linearity is needed here. -/
theorem trim_mass_loss {t : ℝ} (ht : 0 < t) (hn : 0 < orderR V) :
    mass G - mass (trim G t) ≤ 2*(1+t) * (energy G / orderR V^2) / t^2 := by
  have hq : 0 < scale V := Real.sqrt_pos.2 hn
  have he : (G.edgeFinset.card : ℝ) ≤ (trim G t).edgeFinset.card +
      ∑ v ∈ high G t, (G.degree v : ℝ) := by exact_mod_cast edges_le_isolate_add G (high G t)
  have hS : twiceEdges G - twiceEdges (trim G t) ≤ 2 * ∑ v ∈ high G t, (G.degree v : ℝ) := by
    unfold twiceEdges; linarith
  have hm := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ t^2 * scale V)
  calc
    mass G - mass (trim G t) = (t^2 * scale V * (twiceEdges G - twiceEdges (trim G t))) /
        (t^2 * orderR V^2) := by rw [mass, mass, ← scale_sq V]; field_simp
    _ ≤ (2*(1+t)*energy G) / (t^2 * orderR V^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hm, high_degree_sum_le G ht.le]
    _ = _ := by ring

/-- Explicit finite estimate for the **trimmed** budget, hence also for `M(trim)/n²`.
Together with `budget_le_of_deficit` this uses only an edge lower bound as input. -/
theorem trim_budget_le (hl : Linear G) {t : ℝ} (ht : 0 < t) (hn : 0 < orderR V) :
    budget (trim G t) ≤ budget G + 4*(1+t) * budget G / t^2 := by
  have h := trim_mass_loss G ht hn
  have hm := mass_mono G (trim_le G t)
  have hE := energyFraction_le_budget G
  calc
    budget (trim G t) = budget G + (2 - (scale V)⁻¹) * (mass G - mass (trim G t)) := by
      rw [budget_eq G hl hn, budget_eq _ (linear_of_le G (trim_le G t) hl) hn]; ring
    _ ≤ budget G + 2 * (mass G - mass (trim G t)) := by
      nlinarith [mul_nonneg (inv_nonneg.mpr (scale_nonneg V)) (sub_nonneg.mpr hm)]
    _ ≤ budget G + 2 * (2*(1+t) * (energy G / orderR V^2) / t^2) := by gcongr
    _ = budget G + 4*(1+t) * (energy G / orderR V^2) / t^2 := by ring
    _ ≤ _ := by gcongr

/-- Direct missing-pair estimate in terms of the deficit in normalized total degree. -/
theorem missingFraction_trim_le_of_deficit (hl : Linear G) {t ε : ℝ} (ht : 0 < t)
    (hn : 0 < Fintype.card V) (hε : 0 ≤ ε) (he : 1 - ε ≤ mass G) :
    (missingCount (trim G t) : ℝ) / orderR V^2 ≤
      (2*ε + (scale V)⁻¹) * (1 + 4*(1+t)/t^2) := by
  calc
    _ ≤ _ := missingFraction_le_budget (trim G t)
    _ ≤ _ := trim_budget_le G hl ht (by exact_mod_cast hn)
    _ = budget G * (1 + 4*(1+t)/t^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (budget_le_of_deficit G hl hn hε he) (by positivity)

/-- Chebyshev bound for the number of labels whose stars are deleted. -/
theorem highFraction_le {t : ℝ} (ht : 0 < t) (hn : 0 < orderR V) :
    ((high G t).card : ℝ) / orderR V ≤ budget G / t^2 := by
  have h : ((high G t).card : ℝ) * (t^2 * orderR V) ≤ energy G := calc
    _ = ∑ _v ∈ high G t, (t * scale V)^2 := by simp [mul_pow]
    _ ≤ ∑ v ∈ high G t, ((G.degree v : ℝ) - scale V)^2 := by
      apply sum_le_sum; intro v hv
      apply pow_le_pow_left₀ (mul_nonneg ht.le (scale_nonneg V))
      linarith [(mem_high G).mp hv]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  apply (le_div_iff₀ (sq_pos_of_pos ht)).2
  calc
    _ = (((high G t).card : ℝ) * (t^2 * orderR V)) / orderR V^2 := by field_simp
    _ ≤ energy G / orderR V^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _ ≤ _ := energyFraction_le_budget G

/-- A canonical choice tending slowly enough to zero: `t³ = budget`. -/
def tolerance : ℝ := budget G ^ (3 : ℝ)⁻¹

theorem tolerance_nonneg : 0 ≤ tolerance G := Real.rpow_nonneg (budget_nonneg G) _

theorem tolerance_pos (hn : 0 < orderR V) : 0 < tolerance G :=
  Real.rpow_pos_of_pos (budget_pos G hn) _

theorem tolerance_cube : tolerance G ^ 3 = budget G := by
  simpa only [tolerance, Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (n := 3) (budget_nonneg G) (by decide)

theorem budget_div_tolerance_sq : budget G / tolerance G ^ 2 = tolerance G := by
  rw [← tolerance_cube G]
  by_cases h : tolerance G = 0
  · simp [h]
  · field_simp

/-- Canonically trimmed graph, on exactly the same labels. -/
def regularize : SimpleGraph V := trim G (tolerance G)

theorem regularize_budget_le (hl : Linear G) (hn : 0 < orderR V) :
    budget (regularize G) ≤ budget G + 4*(1+tolerance G)*tolerance G := by
  calc
    _ ≤ _ := trim_budget_le G hl (tolerance_pos G hn) hn
    _ = _ := by rw [mul_div_assoc, budget_div_tolerance_sq]

/-! ## High-density limits, with varying finite vertex types -/

section Limits
variable {ι : Type*} {l : Filter ι} {W : ι → Type*} [∀ i, Fintype (W i)]
    (A : (i : ι) → SimpleGraph (W i))

theorem tendsto_scale (hn : Tendsto (fun i => Fintype.card (W i)) l atTop) :
    Tendsto (fun i => scale (W i)) l atTop :=
  Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)

/-- Equivalence with simultaneous `o(n²)` bounds for missing pairs and for squared degree error.
The two terms should not be conflated: a star, for instance, has few missing pairs. -/
theorem tendsto_budget_iff_errors : Tendsto (fun i => budget (A i)) l (𝓝 0) ↔
    Tendsto (fun i => (missingCount (A i) : ℝ) / orderR (W i)^2) l (𝓝 0) ∧
    Tendsto (fun i => energy (A i) / orderR (W i)^2) l (𝓝 0) := by
  constructor
  · intro h
    exact ⟨squeeze_zero (fun _ => by positivity) (fun i => missingFraction_le_budget (A i)) h,
      squeeze_zero (fun i => div_nonneg (energy_nonneg (A i)) (sq_nonneg _))
        (fun i => energyFraction_le_budget (A i)) h⟩
  · rintro ⟨hm, he⟩; simpa only [budget, add_div, add_zero] using hm.add he

/-- At growing orders, vanishing budget is *equivalent* to edge density tending to `1/2`. -/
theorem tendsto_budget_iff_density (hl : ∀ i, Linear (A i))
    (hn : Tendsto (fun i => Fintype.card (W i)) l atTop) :
    Tendsto (fun i => budget (A i)) l (𝓝 0) ↔
      Tendsto (fun i => edgeDensity (A i)) l (𝓝 (1/2)) := by
  have hi : Tendsto (fun i => (scale (W i))⁻¹) l (𝓝 0) := (tendsto_scale hn).inv_tendsto_atTop
  have h2 : Tendsto (fun _ : ι => (2 : ℝ)) l (𝓝 2) := tendsto_const_nhds
  have hc : Tendsto (fun i => 2 - (scale (W i))⁻¹) l (𝓝 2) := by simpa using h2.sub hi
  constructor
  · intro hb
    have hm : Tendsto (fun i => (2 - budget (A i)) / (2 - (scale (W i))⁻¹)) l (𝓝 1) := by
      simpa [Pi.div_def] using (h2.sub hb).div hc (by norm_num)
    have hm' : Tendsto (fun i => mass (A i)) l (𝓝 1) := by
      apply hm.congr'
      filter_upwards [hn.eventually_gt_atTop 0] with i hpos
      have hq : 1 ≤ scale (W i) := Real.one_le_sqrt.mpr (by exact_mod_cast hpos)
      have hci : 0 < 2 - (scale (W i))⁻¹ := by linarith [inv_le_one_of_one_le₀ hq]
      rw [budget_eq _ (hl i) (by exact_mod_cast hpos), div_eq_iff hci.ne']; ring
    apply (hm'.div_const 2).congr
    intro i; rw [mass_eq_two_mul_edgeDensity]; ring
  · intro he
    have hm : Tendsto (fun i => mass (A i)) l (𝓝 1) := by
      simp_rw [mass_eq_two_mul_edgeDensity]; convert he.const_mul 2 using 1; norm_num
    have hb : Tendsto (fun i => 2 - (2 - (scale (W i))⁻¹) * mass (A i)) l (𝓝 0) := by
      simpa using h2.sub (hc.mul hm)
    apply hb.congr'
    filter_upwards [hn.eventually_gt_atTop 0] with i hpos
    exact (budget_eq _ (hl i) (by exact_mod_cast hpos)).symm

/-- Rounding the real cutoff up to a natural number does not affect the limit. -/
theorem tendsto_cap_div_scale (hn : Tendsto (fun i => Fintype.card (W i)) l atTop)
    {t : ι → ℝ} (ht₀ : ∀ i, 0 ≤ t i) (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => (cap (W i) (t i) : ℝ) / scale (W i)) l (𝓝 1) := by
  have hq := tendsto_scale hn
  have hi : Tendsto (fun i => (scale (W i))⁻¹) l (𝓝 0) := hq.inv_tendsto_atTop
  have h1 : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have hlo : Tendsto (fun i => 1 + t i) l (𝓝 1) := by simpa using h1.add ht
  have hhi : Tendsto (fun i => (1 + t i) + (scale (W i))⁻¹) l (𝓝 1) := by simpa using hlo.add hi
  apply hlo.squeeze' hhi
  · filter_upwards [hq.eventually_gt_atTop 0] with i hp
    exact (le_div_iff₀ hp).2 (Nat.le_ceil _)
  · filter_upwards [hq.eventually_gt_atTop 0] with i hp
    apply (div_le_iff₀ hp).2
    calc
      (cap (W i) (t i) : ℝ) ≤ (1 + t i) * scale (W i) + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg (by linarith [ht₀ i]) hp.le)).le
      _ = _ := by field_simp

theorem tendsto_tolerance (hb : Tendsto (fun i => budget (A i)) l (𝓝 0)) :
    Tendsto (fun i => tolerance (A i)) l (𝓝 0) := by
  have hr := (Real.continuous_rpow_const (q := (3 : ℝ)⁻¹) (by norm_num)).tendsto (0 : ℝ)
  simpa only [tolerance, Function.comp_def, Real.zero_rpow (by norm_num : (3 : ℝ)⁻¹ ≠ 0)]
    using hr.comp hb

/-- Only `o(n)` vertices have their stars selected for deletion. -/
theorem tendsto_highFraction (hn : Tendsto (fun i => Fintype.card (W i)) l atTop)
    (hb : Tendsto (fun i => budget (A i)) l (𝓝 0)) :
    Tendsto (fun i => ((high (A i) (tolerance (A i))).card : ℝ) / orderR (W i)) l (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ (tendsto_tolerance A hb)
  filter_upwards [hn.eventually_gt_atTop 0] with i hpos
  have hn' : 0 < orderR (W i) := by exact_mod_cast hpos
  exact (highFraction_le (A i) (tolerance_pos _ hn') hn').trans_eq (budget_div_tolerance_sq _)

/-- The canonical trim preserves vanishing budget (hence density, by the equivalences above). -/
theorem tendsto_regularize_budget (hl : ∀ i, Linear (A i))
    (hn : Tendsto (fun i => Fintype.card (W i)) l atTop)
    (hb : Tendsto (fun i => budget (A i)) l (𝓝 0)) :
    Tendsto (fun i => budget (regularize (A i))) l (𝓝 0) := by
  have ht := tendsto_tolerance A hb
  have h1 : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have h : Tendsto (fun i => budget (A i) + 4*(1+tolerance (A i))*tolerance (A i)) l (𝓝 0) := by
    simpa only [add_zero, mul_zero] using hb.add (((h1.add ht).const_mul 4).mul ht)
  apply squeeze_zero' (.of_forall fun _ => budget_nonneg _) _ h
  filter_upwards [hn.eventually_gt_atTop 0] with i hpos
  exact regularize_budget_le _ (hl i) (by exact_mod_cast hpos)

/-- **Design trimming at the four-cycle bound.** For a sequence take `l = atTop` on `ℕ`.
The integer witnesses are the ceiling of the canonical cutoff and the actual number of
exceptional ordered pairs. No lower bound on the orders of the initial terms is required.
Besides `D/√n → 1` and `M/n² → 0`, the subgraphs retain the limiting edge density. -/
theorem highDensity_trim (hl : ∀ i, Linear (A i))
    (hn : Tendsto (fun i => Fintype.card (W i)) l atTop)
    (he : Tendsto (fun i => edgeDensity (A i)) l (𝓝 (1/2))) :
    ∃ (H : (i : ι) → SimpleGraph (W i)) (D M : ι → ℕ),
      (∀ i, H i ≤ A i ∧ Linear (H i) ∧ (H i).maxDegree ≤ D i ∧ M i = missingCount (H i)) ∧
      Tendsto (fun i => (D i : ℝ) / scale (W i)) l (𝓝 1) ∧
      Tendsto (fun i => (M i : ℝ) / orderR (W i)^2) l (𝓝 0) ∧
      Tendsto (fun i => edgeDensity (H i)) l (𝓝 (1/2)) := by
  let H i := regularize (A i)
  let D i := cap (W i) (tolerance (A i))
  have hle i : H i ≤ A i := trim_le _ _
  have hlin i : Linear (H i) := linear_of_le _ (hle i) (hl i)
  have hb := (tendsto_budget_iff_density A hl hn).mpr he
  have hH := tendsto_regularize_budget A hl hn hb
  exact ⟨H, D, fun i => missingCount (H i),
    fun i => ⟨hle i, hlin i, maxDegree_trim_le _ _, rfl⟩,
    tendsto_cap_div_scale hn (fun i => tolerance_nonneg (A i)) (tendsto_tolerance A hb),
    ((tendsto_budget_iff_errors H).mp hH).1, (tendsto_budget_iff_density H hlin hn).mp hH⟩

end Limits
end DesignTrim713

#print axioms DesignTrim713.free_cycleGraph_four_iff_linear
#print axioms DesignTrim713.c4free_edge_bound
#print axioms DesignTrim713.missingFraction_trim_le_of_deficit
#print axioms DesignTrim713.highDensity_trim
