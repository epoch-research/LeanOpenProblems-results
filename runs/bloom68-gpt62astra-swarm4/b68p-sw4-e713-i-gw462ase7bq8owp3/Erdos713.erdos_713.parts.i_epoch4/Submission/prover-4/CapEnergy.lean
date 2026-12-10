import FormalConjecturesUtil

/-!
# Finite capacity and wedge energy estimates

All arcs are directed, and ordered wedges have distinct endpoints. The degree and
codegree always refer to the input graph, including vertices of degree zero.
-/

noncomputable section

namespace E713.CapEnergy

open Finset

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℕ)

/-- Only values on actual edges are constrained. -/
structure Caps : Prop where
  pos : ∀ v x, G.Adj v x → 1 ≤ a v x
  cap : ∀ v x, G.Adj v x → a v x + a x v ≤ 16

/-- Sum over oriented edges, with both orientations of each edge included. -/
def arcSum (f : V → V → ℝ) : ℝ := ∑ v, ∑ x ∈ G.neighborFinset v, f v x

/-- Degree sum, as a real number. -/
def D : ℝ := ∑ v, (G.degree v : ℝ)

def energy : ℝ := ∑ v, (G.degree v : ℝ)^2

def W : ℝ := arcSum G (fun v x ↦ (G.degree v : ℝ) / a v x)

def variance (m : ℝ) : ℝ := ∑ v, ((G.degree v : ℝ) - m)^2

def drift (m : ℝ) : ℝ := ∑ v, (G.degree v : ℝ) * |(G.degree v : ℝ) - m|

lemma arcSum_mono {f g : V → V → ℝ} (h : ∀ v x, G.Adj v x → f v x ≤ g v x) :
    arcSum G f ≤ arcSum G g :=
  sum_le_sum fun v _ ↦ sum_le_sum fun x hx ↦ h v x ((G.mem_neighborFinset v x).mp hx)

lemma arcSum_add (f g : V → V → ℝ) :
    arcSum G (fun v x ↦ f v x + g v x) = arcSum G f + arcSum G g := by
  simp [arcSum, sum_add_distrib]

lemma arcSum_mul_left (c : ℝ) (f : V → V → ℝ) :
    arcSum G (fun v x ↦ c * f v x) = c * arcSum G f := by simp [arcSum, mul_sum]

lemma arcSum_src (f : V → ℝ) :
    arcSum G (fun v _ ↦ f v) = ∑ v, (G.degree v : ℝ) * f v := by
  simp [arcSum, nsmul_eq_mul]

lemma arcSum_one : arcSum G (fun _ _ ↦ 1) = D G := by
  simp [arcSum_src, D]

lemma arcSum_const (c : ℝ) : arcSum G (fun _ _ ↦ c) = c * D G := by
  simpa [arcSum_one] using arcSum_mul_left G c (fun _ _ ↦ 1)

lemma arcSum_swap (f : V → V → ℝ) : arcSum G (fun v x ↦ f x v) = arcSum G f := by
  simp only [arcSum, G.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  conv_lhs => simp only [G.adj_comm]

/-- It suffices to compare the sum of the two orientations separately on each edge. -/
lemma arcSum_mono_pair {f g : V → V → ℝ}
    (h : ∀ v x, G.Adj v x → f v x + f x v ≤ g v x + g x v) :
    arcSum G f ≤ arcSum G g := by
  have hs := arcSum_mono G h
  rw [arcSum_add, arcSum_add, arcSum_swap G f, arcSum_swap G g] at hs
  linarith

/-- Sum of `√(dᵥdₓ)` over the oriented edges. -/
def rootMass : ℝ := arcSum G (fun v x ↦ Real.sqrt ((G.degree v : ℝ)*G.degree x))

/-- On one unordered edge, Cauchy gives the degree terms plus the root cross term. -/
lemma edge_root {d e A B : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hA : 0 < A) (hB : 0 < B)
    (hs : A+B ≤ 16) : d + e + 2*Real.sqrt (d*e) ≤ 16*(d/A) + 16*(e/B) := by
  have hroot : 2*Real.sqrt (d*e) ≤ d*B/A + e*A/B := by
    calc
      _ = 2*Real.sqrt d*Real.sqrt e := by rw [Real.sqrt_mul hd]; ring
      _ ≤ (Real.sqrt d)^2*B/A + (Real.sqrt e)^2*A/B := by
        field_simp
        nlinarith only [sq_nonneg (B*Real.sqrt d - A*Real.sqrt e)]
      _ = _ := by rw [Real.sq_sqrt hd, Real.sq_sqrt he]
  have hcap := mul_le_mul_of_nonneg_right hs (add_nonneg (div_nonneg hd hA.le) (div_nonneg he hB.le))
  have heq : (A+B)*(d/A+e/B) = d+e + (d*B/A+e*A/B) := by field_simp; ring
  rw [heq] at hcap
  linarith only [hroot, hcap]

lemma energy_add_rootMass_le (ha : Caps G a) : energy G + rootMass G ≤ W G a * 16 := by
  have hs : arcSum G (fun v x ↦ (G.degree v : ℝ) + Real.sqrt ((G.degree v : ℝ)*G.degree x)) ≤
      arcSum G (fun v x ↦ 16*((G.degree v : ℝ)/a v x)) := by
    apply arcSum_mono_pair; intro v x hvx
    rw [mul_comm (G.degree x : ℝ) (G.degree v)]
    have hr := edge_root (d := (G.degree v : ℝ)) (e := (G.degree x : ℝ)) (A := (a v x : ℝ))
      (B := (a x v : ℝ)) (by positivity) (by positivity) (by exact_mod_cast ha.pos v x hvx)
      (by exact_mod_cast ha.pos x v hvx.symm) (by exact_mod_cast ha.cap v x hvx)
    linarith only [hr]
  rw [arcSum_add, arcSum_src, arcSum_mul_left] at hs
  rw [mul_comm (W G a)]
  simpa only [energy, rootMass, W, sq] using hs

/-- The geometric mean dominates the harmonic mean. The latter has a tangent
affine in `1/d` and `1/e`. This avoids entropy or logarithms of degrees. -/
lemma root_tangent {d e : ℝ} (hd : 0 < d) (he : 0 < e) (m : ℝ) :
    4*m - m^2/d - m^2/e ≤ 2*Real.sqrt (d*e) := by
  have hde : 0 < d+e := add_pos hd he
  calc
    _ ≤ 4*d*e/(d+e) := by
      field_simp
      nlinarith only [sq_nonneg (2*d*e-m*(d+e))]
    _ ≤ _ := by
      apply (div_le_iff₀ hde).mpr
      have ham : 2*Real.sqrt (d*e) ≤ d+e := by
        rw [Real.sqrt_mul hd.le]
        nlinarith only [sq_nonneg (Real.sqrt d - Real.sqrt e), Real.sq_sqrt hd.le, Real.sq_sqrt he.le]
      nlinarith only [mul_le_mul_of_nonneg_left ham (Real.sqrt_nonneg (d*e)), Real.sq_sqrt (mul_pos hd he).le]

/-- Each row of nonzero degree contributes one; an isolate contributes zero. -/
lemma inv_degree_mass_le : arcSum G (fun v _ ↦ 1/(G.degree v : ℝ)) ≤ Fintype.card V := by
  rw [arcSum_src]
  calc
    _ ≤ ∑ _v : V, (1:ℝ) := by
      apply sum_le_sum; intro v _
      by_cases h : (G.degree v : ℝ) = 0 <;> simp [h]
    _ = _ := by simp

lemma rootMass_tangent (m : ℝ) : 2*m*D G - Fintype.card V * m^2 ≤ rootMass G := by
  have hs : arcSum G (fun v _ ↦ 2*m - m^2*(1/(G.degree v : ℝ))) ≤ rootMass G := by
    apply arcSum_mono_pair; intro v x hvx
    rw [mul_comm (G.degree x : ℝ) (G.degree v)]
    have ht := root_tangent (d := (G.degree v : ℝ)) (e := (G.degree x : ℝ))
      (by exact_mod_cast hvx.degree_pos_left) (by exact_mod_cast hvx.symm.degree_pos_left) m
    simp only [mul_one_div]
    linarith only [ht]
  have heq (f g : V → V → ℝ) : arcSum G (fun v x ↦ f v x - g v x) = arcSum G f - arcSum G g := by
    simp [arcSum, sum_sub_distrib]
  rw [heq, arcSum_const, arcSum_mul_left] at hs
  linarith only [hs, mul_le_mul_of_nonneg_left (inv_degree_mass_le G) (sq_nonneg m)]

/-- The sharp degree-sum lower bound for the root mass on ordinary edges.
No positivity assumption on the vertex count or on the individual degrees. -/
theorem rootMass_lower : (D G)^2 / Fintype.card V ≤ rootMass G := by
  have h := rootMass_tangent G (D G / Fintype.card V)
  by_cases hn : (Fintype.card V : ℝ) = 0
  · simpa [hn] using h
  · convert h using 1
    field_simp
    ring

/-- The supporting-line version of the sharp energy bound, for any real `m`. -/
lemma energy_tangent (ha : Caps G a) (m : ℝ) :
    energy G + 2*m*D G - Fintype.card V * m^2 ≤ W G a * 16 := by
  linarith only [energy_add_rootMass_le G a ha, rootMass_tangent G m]

/-- Sharp energy bound. Valid even for an empty vertex type. -/
theorem energy_le (ha : Caps G a) :
    energy G + (D G)^2 / Fintype.card V ≤ W G a * 16 := by
  linarith only [energy_add_rootMass_le G a ha, rootMass_lower G]

lemma variance_eq (m : ℝ) :
    variance G m = energy G - 2*m*D G + Fintype.card V * m^2 := by
  unfold variance
  simp_rw [show ∀ v : V, ((G.degree v : ℝ)-m)^2 = (G.degree v : ℝ)^2 - 2*m*G.degree v + m^2 by
    intro v; ring]
  simp [energy, D, sum_sub_distrib, sum_add_distrib, ← mul_sum, nsmul_eq_mul]

/-- For `m = √(8n)` the RHS is `16*(W-n²) + 4*m*(n*m-D)`. -/
theorem variance_le (ha : Caps G a) (m : ℝ) :
    variance G m ≤ 16*W G a - 4*m*D G + 2*Fintype.card V*m^2 := by
  rw [variance_eq]
  linarith [energy_tangent G a ha m]

lemma D_eq_twice_edges [DecidableEq V] : D G = 2 * (G.edgeFinset.card : ℝ) := by
  unfold D
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

lemma avg_sq_le_energy : (D G)^2 / Fintype.card V ≤ energy G := by
  apply div_le_of_le_mul₀ (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  simpa only [D, energy, card_univ, mul_comm] using
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v ↦ (G.degree v : ℝ)))

lemma density_le (ha : Caps G a) : (D G)^2 / Fintype.card V ≤ 8 * W G a := by
  linarith only [avg_sq_le_energy G, energy_le G a ha]

lemma variance_nonneg (m : ℝ) : 0 ≤ variance G m := sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Degree-weighted error in replacing each degree on an arc by `m`. -/
lemma drift_sq_le (m : ℝ) : (drift G m)^2 ≤ energy G * variance G m := by
  simpa only [drift, energy, variance, sq_abs] using
    sum_mul_sq_le_sq_mul_sq univ (fun v ↦ (G.degree v : ℝ)) (fun v ↦ |(G.degree v : ℝ)-m|)

lemma drift_le (m : ℝ) : drift G m ≤ Real.sqrt (energy G) * Real.sqrt (variance G m) := by
  simpa only [drift, energy, variance, sq_abs] using
    Real.sum_mul_le_sqrt_mul_sqrt univ (fun v ↦ (G.degree v : ℝ)) (fun v ↦ |(G.degree v : ℝ)-m|)

open scoped Classical in
/-- Real indicator, so counts are also finite real sums. -/
def flag (p : Prop) : ℝ := if p then 1 else 0

lemma flag_nonneg (p : Prop) : 0 ≤ flag p := by rw [flag]; split <;> norm_num

lemma flag_le_one (p : Prop) : flag p ≤ 1 := by rw [flag]; split <;> norm_num

def badArc (v x : V) : Prop := a v x ≠ 8 ∨ a x v ≠ 8

/-- Both orientations count if *either* capacity differs from 8. -/
def badArcCount : ℝ := arcSum G (fun v x ↦ flag (badArc a v x))

def reciprocalSum : ℝ := arcSum G (fun v x ↦ 1 / (a v x : ℝ))

/-- The closest exceptional pair is `(7,9)` or `(9,7)`: its reciprocal sum is
`1/4 + 1/252`. This step uses integrality. -/
lemma reciprocal_pair_gap {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hc : A+B ≤ 16) :
    (1:ℝ)/4 + flag (A ≠ 8 ∨ B ≠ 8)/252 ≤ 1/(A:ℝ) + 1/(B:ℝ) := by
  by_cases h : A ≠ 8 ∨ B ≠ 8
  · have ha : (0:ℝ) < A := by exact_mod_cast hA
    have hb : (0:ℝ) < B := by exact_mod_cast hB
    have hab : 16*(A:ℝ)*B ≤ 63*((A:ℝ)+B) := by
      by_cases heq : A+B = 16
      · have heq' : (B:ℝ) = 16-(A:ℝ) := by
          have : (A:ℝ)+B = 16 := by exact_mod_cast heq
          linarith
        rw [heq']
        have hor : A ≤ 7 ∨ 9 ≤ A := by omega
        rcases hor with h7 | h9
        · have h7' : (A:ℝ) ≤ 7 := by exact_mod_cast h7
          nlinarith only [mul_nonneg (show 0 ≤ 7-(A:ℝ) by linarith) (show 0 ≤ 9-(A:ℝ) by linarith)]
        · have h9' : (9:ℝ) ≤ A := by exact_mod_cast h9
          nlinarith only [mul_nonneg (show 0 ≤ (A:ℝ)-7 by linarith) (show 0 ≤ (A:ℝ)-9 by linarith)]
      · have hc' : A+B ≤ 15 := by omega
        have hc'' : (A:ℝ)+B ≤ 15 := by exact_mod_cast hc'
        nlinarith only [mul_nonneg (sub_nonneg.mpr hc'') (add_pos ha hb).le, sq_nonneg ((A:ℝ)-B), ha, hb]
    rw [flag, if_pos h]
    field_simp
    linarith only [hab]
  · push Not at h
    obtain ⟨rfl, rfl⟩ := h
    norm_num [flag]

lemma reciprocalSum_lower (ha : Caps G a) :
    D G / 8 + badArcCount G a / 504 ≤ reciprocalSum G a := by
  have hs : arcSum G (fun v x ↦ 1/8 + (1/504)*flag (badArc a v x)) ≤ reciprocalSum G a := by
    apply arcSum_mono_pair
    intro v x hx
    have h := reciprocal_pair_gap (ha.pos v x hx) (ha.pos x v hx.symm) (ha.cap v x hx)
    have hswap : badArc a x v = badArc a v x := propext or_comm
    rw [hswap]
    change 1/4 + flag (badArc a v x)/252 ≤ _ at h
    linarith only [h]
  rw [arcSum_add, arcSum_const, arcSum_mul_left] at hs
  unfold badArcCount
  linarith only [hs]

lemma mul_reciprocalSum_le (ha : Caps G a) (m : ℝ) :
    m * reciprocalSum G a ≤ W G a + drift G m := by
  have hs : arcSum G (fun v x ↦ m * (1/(a v x : ℝ))) ≤
      arcSum G (fun v x ↦ (G.degree v : ℝ)/a v x + |(G.degree v : ℝ)-m|) := by
    apply arcSum_mono
    intro v x hvx
    have hA : (1:ℝ) ≤ a v x := by exact_mod_cast ha.pos v x hvx
    have hp : 0 < (a v x : ℝ) := by linarith
    field_simp
    nlinarith only [neg_le_abs ((G.degree v : ℝ)-m),
      mul_nonneg (sub_nonneg.mpr hA) (abs_nonneg ((G.degree v : ℝ)-m))]
  rw [arcSum_mul_left, arcSum_add, arcSum_src] at hs
  exact hs

/-- Finite edge stability: the error term vanishes relative to `m*D` at near
equality. The count is over arcs; the number of exceptional edges is half of it. -/
theorem badArcCount_le (ha : Caps G a) {m : ℝ} (hm : 0 ≤ m) :
    m*badArcCount G a ≤ 504*(W G a - m*D G/8 + drift G m) := by
  linarith only [mul_le_mul_of_nonneg_left (reciprocalSum_lower G a ha) hm,
    mul_reciprocalSum_le G a ha m]

/-- The degree-weighted drift controls the full absolute replacement error. -/
lemma abs_replacement_le_drift (ha : Caps G a) (m : ℝ) :
    |W G a - m * reciprocalSum G a| ≤ drift G m := by
  refine abs_le.mpr ⟨by linarith only [mul_reciprocalSum_le G a ha m], ?_⟩
  have hs : W G a ≤ arcSum G (fun v x ↦ m*(1/(a v x:ℝ)) + |(G.degree v : ℝ)-m|) := by
    apply arcSum_mono; intro v x hvx
    have hA : (1:ℝ) ≤ a v x := by exact_mod_cast ha.pos v x hvx
    have hp : 0 < (a v x : ℝ) := by linarith
    field_simp
    nlinarith only [le_abs_self ((G.degree v : ℝ)-m),
      mul_nonneg (sub_nonneg.mpr hA) (abs_nonneg ((G.degree v : ℝ)-m))]
  rw [arcSum_add, arcSum_mul_left, arcSum_src] at hs
  change W G a ≤ m*reciprocalSum G a + drift G m at hs
  linarith only [hs]

/-- Explicit finite errors at the extremal scale `m²=8n`. -/
theorem variance_le_of_errors (ha : Caps G a) {m errW errD : ℝ} (hm : 0 ≤ m)
    (hm2 : m^2 = 8*(Fintype.card V : ℝ)) (hw : W G a ≤ (Fintype.card V : ℝ)^2 + errW)
    (hd : Fintype.card V * m - D G ≤ errD) : variance G m ≤ 16*errW + 4*m*errD := by
  have hn : (Fintype.card V : ℝ)*m^2 = 8*(Fintype.card V : ℝ)^2 := by rw [hm2]; ring
  linarith only [variance_le G a ha m, hw, mul_le_mul_of_nonneg_left hd hm, hn]

lemma W_shortfall_le (ha : Caps G a) {m errD : ℝ} (hm : 0 ≤ m)
    (hm2 : m^2 = 8*(Fintype.card V : ℝ)) (hd : Fintype.card V * m - D G ≤ errD) :
    (Fintype.card V : ℝ)^2 - W G a ≤ m*errD/4 := by
  have hn : (Fintype.card V : ℝ)*m^2 = 8*(Fintype.card V : ℝ)^2 := by rw [hm2]; ring
  linarith only [variance_le G a ha m, variance_nonneg G m, mul_le_mul_of_nonneg_left hd hm, hn]

lemma badArcCount_le_of_errors (ha : Caps G a) {m errW errD : ℝ} (hm : 0 ≤ m)
    (hm2 : m^2 = 8*(Fintype.card V : ℝ)) (hw : W G a ≤ (Fintype.card V : ℝ)^2 + errW)
    (hd : Fintype.card V * m - D G ≤ errD) :
    m*badArcCount G a ≤ 504*(errW + m*errD/8 + drift G m) := by
  have hn : (Fintype.card V : ℝ)*m^2 = 8*(Fintype.card V : ℝ)^2 := by rw [hm2]; ring
  linarith only [badArcCount_le G a ha hm, hw, mul_le_mul_of_nonneg_left hd hm, hn]

/-- An ordinary undirected graph consisting exactly of the exceptional edges. -/
def badGraph : SimpleGraph V where
  Adj v x := G.Adj v x ∧ badArc a v x
  symm.symm _ _ h := ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩
  loopless.irrefl v h := G.loopless.irrefl v h.1

open scoped Classical in
lemma badArcCount_eq_twice_badEdges [DecidableEq V] : badArcCount G a = 2 * ((badGraph G a).edgeFinset.card : ℝ) := by
  rw [← D_eq_twice_edges]
  unfold badArcCount arcSum D
  apply sum_congr rfl; intro v _
  simp only [flag, sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 2
  ext x
  rw [mem_filter, (badGraph G a).mem_neighborFinset, G.mem_neighborFinset]
  rfl

lemma flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · simp [flag, hp, h hp]
  · simpa [flag, hp] using flag_nonneg q

lemma flag_or_le (p q : Prop) : flag (p ∨ q) ≤ flag p + flag q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [flag, hp, hq]

/- Ordered wedges and reciprocal codegrees. -/

variable [DecidableEq V]

/-- Number of common neighbors, in the same ordinary graph on both sides. -/
def codeg (x w : V) : ℕ := ((G.neighborFinset x) ∩ (G.neighborFinset w)).card

lemma codeg_eq_card_commonNeighbors (x w : V) : codeg G x w = Fintype.card (G.commonNeighbors x w) := by
  rw [← Set.toFinset_card]
  unfold codeg
  congr 1
  ext v
  simp [SimpleGraph.mem_commonNeighbors]

lemma codeg_pos {v x w : V} (hx : G.Adj v x) (hw : G.Adj v w) : 0 < codeg G x w :=
  card_pos.mpr ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hx.symm,
    (G.mem_neighborFinset w v).mpr hw.symm⟩⟩

/-- Center first; both endpoints are neighbors of the center and distinct. -/
def wedgeSum (f : V → V → V → ℝ) : ℝ :=
  ∑ v, ∑ x ∈ G.neighborFinset v, ∑ w ∈ (G.neighborFinset v).erase x, f v x w

lemma wedgeSum_mono {f g : V → V → V → ℝ}
    (h : ∀ v x w, G.Adj v x → G.Adj v w → x ≠ w → f v x w ≤ g v x w) :
    wedgeSum G f ≤ wedgeSum G g := by
  apply sum_le_sum; intro v _
  apply sum_le_sum; intro x hx
  apply sum_le_sum; intro w hw
  obtain ⟨hne, hw⟩ := mem_erase.mp hw
  exact h v x w ((G.mem_neighborFinset v x).mp hx) ((G.mem_neighborFinset v w).mp hw) hne.symm

lemma wedgeSum_nonneg {f : V → V → V → ℝ}
    (h : ∀ v x w, G.Adj v x → G.Adj v w → x ≠ w → 0 ≤ f v x w) : 0 ≤ wedgeSum G f := by
  have h' := wedgeSum_mono G (f := fun _ _ _ ↦ 0) h
  simpa [wedgeSum] using h'

lemma wedgeSum_add (f g : V → V → V → ℝ) :
    wedgeSum G (fun v x w ↦ f v x w + g v x w) = wedgeSum G f + wedgeSum G g := by
  simp [wedgeSum, sum_add_distrib]

lemma wedgeSum_mul_left (c : ℝ) (f : V → V → V → ℝ) :
    wedgeSum G (fun v x w ↦ c * f v x w) = c * wedgeSum G f := by simp [wedgeSum, mul_sum]

private lemma sum_as_ite (s : Finset V) (f : V → ℝ) :
    ∑ x ∈ s, f x = ∑ x, if x ∈ s then f x else 0 := by rw [← sum_filter]; simp

lemma wedgeSum_univ (f : V → V → V → ℝ) : wedgeSum G f =
    ∑ v, ∑ x, ∑ w, if G.Adj v x ∧ G.Adj v w ∧ x ≠ w then f v x w else 0 := by
  apply sum_congr rfl; intro v _
  rw [sum_as_ite (G.neighborFinset v)]
  apply sum_congr rfl; intro x _
  by_cases hvx : G.Adj v x
  · rw [if_pos ((G.mem_neighborFinset v x).mpr hvx), sum_as_ite ((G.neighborFinset v).erase x)]
    simp [hvx, mem_erase, and_comm, ne_comm]
  · simp [hvx]

/-- Double counting, keeping arbitrary dependence on all three labels. -/
lemma wedgeSum_by_ends (f : V → V → V → ℝ) : wedgeSum G f =
    ∑ x, ∑ w ∈ univ.erase x, ∑ v ∈ G.neighborFinset x ∩ G.neighborFinset w, f v x w := by
  rw [wedgeSum_univ, sum_comm]
  apply sum_congr rfl; intro x _
  rw [sum_comm, sum_as_ite (univ.erase x)]
  apply sum_congr rfl; intro w _
  by_cases hxw : x = w
  · simp [hxw]
  · rw [if_pos (mem_erase.mpr ⟨Ne.symm hxw, mem_univ _⟩), sum_as_ite (G.neighborFinset x ∩ G.neighborFinset w)]
    simp [hxw, G.adj_comm x, G.adj_comm w]

lemma wedgeSum_swap (f : V → V → V → ℝ) : wedgeSum G (fun v x w ↦ f v w x) = wedgeSum G f := by
  rw [wedgeSum_univ, wedgeSum_univ]
  apply sum_congr rfl; intro v _
  rw [sum_comm]
  simp only [ne_comm, and_left_comm]

lemma wedgeSum_first_le {f : V → V → ℝ} (hf : ∀ v x, G.Adj v x → 0 ≤ f v x)
    {Δ : ℝ} (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    wedgeSum G (fun v x _ ↦ f v x) ≤ Δ * arcSum G f := by
  calc
    _ = arcSum G (fun v x ↦ (((G.neighborFinset v).erase x).card : ℝ) * f v x) := by
      simp [wedgeSum, arcSum, nsmul_eq_mul]
    _ ≤ arcSum G (fun v x ↦ Δ*f v x) := by
      apply arcSum_mono; intro v x hvx
      exact mul_le_mul_of_nonneg_right ((show (((G.neighborFinset v).erase x).card:ℝ) ≤ G.degree v
        by exact_mod_cast card_erase_le (s := G.neighborFinset v) (a := x)).trans (hΔ v)) (hf v x hvx)
    _ = _ := arcSum_mul_left G Δ f

/-- Each distinct ordered endpoint pair with positive codegree has total mass one. -/
lemma wedgeSum_recip_codeg_eq : wedgeSum G (fun _ x w ↦ 1 / (codeg G x w : ℝ)) =
    ∑ x, ∑ w ∈ univ.erase x, flag (0 < codeg G x w) := by
  rw [wedgeSum_by_ends]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro w _
  simp only [sum_const, nsmul_eq_mul]
  change (codeg G x w : ℝ) * (1/(codeg G x w : ℝ)) = _
  by_cases h : 0 < codeg G x w
  · have hp : (0:ℝ) < codeg G x w := by exact_mod_cast h
    simp [flag, h, hp.ne']
  · have hz : codeg G x w = 0 := Nat.eq_zero_of_not_pos h
    simp [flag, hz]

lemma wedgeSum_recip_codeg_le : wedgeSum G (fun _ x w ↦ 1 / (codeg G x w : ℝ)) ≤
    (Fintype.card V : ℝ)^2 - Fintype.card V := by
  rw [wedgeSum_recip_codeg_eq]
  calc
    _ ≤ ∑ x : V, ∑ _w ∈ univ.erase x, (1 : ℝ) :=
      sum_le_sum fun x _ ↦ sum_le_sum fun w _ ↦ flag_le_one _
    _ = ∑ _x : V, ((Fintype.card V : ℝ)-1) := by
      apply sum_congr rfl; intro x _
      have h := sum_erase_add univ (fun _ : V ↦ (1:ℝ)) (mem_univ x)
      exact eq_sub_of_add_eq (by simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using h)
    _ = _ := by simp [nsmul_eq_mul]; ring

lemma W_eq_wedges_add : W G a = wedgeSum G (fun v x _ ↦ 1 / (a v x : ℝ)) + reciprocalSum G a := by
  unfold W reciprocalSum arcSum wedgeSum
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro v _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro x hx
  rw [sum_erase_add _ (fun _ ↦ (1:ℝ)/(a v x)) hx]
  simp [nsmul_eq_mul, div_eq_mul_inv]

omit [DecidableEq V] in
lemma reciprocalSum_le_D (ha : Caps G a) : reciprocalSum G a ≤ D G := by
  rw [← arcSum_one]
  apply arcSum_mono
  intro v x hvx
  simpa using one_div_le_one_div_of_le (show (0:ℝ)<1 by norm_num)
    (show (1:ℝ) ≤ a v x by exact_mod_cast ha.pos v x hvx)

variable (pass : V → V → V → Prop)

/-- `pass` need not be symmetric in its endpoints. -/
def PassOK : Prop := ∀ v x w, G.Adj v x → G.Adj v w → x ≠ w → pass v x w → codeg G x w ≤ a v x

def failCount : ℝ := wedgeSum G (fun v x w ↦ flag (¬pass v x w))

open scoped Classical in
def gapAt (v x w : V) : ℝ := if pass v x w then 1/(codeg G x w : ℝ) - 1/(a v x : ℝ) else 0

def passGap : ℝ := wedgeSum G (gapAt G a pass)

def badPassCount : ℝ := wedgeSum G (fun v x w ↦ flag (pass v x w ∧ codeg G x w ≠ 8))

lemma gapAt_nonneg (hp : PassOK G a pass) {v x w : V} (hx : G.Adj v x) (hw : G.Adj v w)
    (hxw : x ≠ w) : 0 ≤ gapAt G a pass v x w := by
  unfold gapAt
  split_ifs with h
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast codeg_pos G hx hw)
      (by exact_mod_cast hp v x w hx hw hxw h))
  · rfl

lemma passGap_nonneg (hp : PassOK G a pass) : 0 ≤ passGap G a pass :=
  wedgeSum_nonneg G fun _ _ _ hx hw hxw ↦ gapAt_nonneg G a pass hp hx hw hxw

/-- Finite pre-energy accounting, with exact diagonal cost and off-diagonal budget. -/
lemma passBudget_sharp (ha : Caps G a) : W G a + passGap G a pass ≤
    (Fintype.card V : ℝ)^2 - Fintype.card V + reciprocalSum G a + failCount G pass := by
  have h : wedgeSum G (fun v x w ↦ 1/(a v x : ℝ) + gapAt G a pass v x w) ≤
      wedgeSum G (fun v x w ↦ 1/(codeg G x w : ℝ) + flag (¬pass v x w)) := by
    apply wedgeSum_mono; intro v x w hx _ _
    by_cases hp : pass v x w
    · simp [gapAt, flag, hp]
    · have h1 := one_div_le_one_div_of_le (show (0:ℝ)<1 by norm_num)
          (show (1:ℝ) ≤ a v x by exact_mod_cast ha.pos v x hx)
      have hc : 0 ≤ 1/(codeg G x w : ℝ) := by positivity
      simp only [gapAt, hp, if_false, flag, not_false_eq_true, if_true, add_zero]
      linarith
  rw [wedgeSum_add, wedgeSum_add] at h
  rw [W_eq_wedges_add]
  unfold passGap failCount
  linarith only [h, wedgeSum_recip_codeg_le G]

/-- Simpler non-asymptotic budget. On valid passes the gap on the left is nonnegative. -/
theorem passBudget (ha : Caps G a) : W G a + passGap G a pass ≤
    (Fintype.card V : ℝ)^2 + D G + failCount G pass := by
  linarith only [passBudget_sharp G a pass ha, reciprocalSum_le_D G a ha,
    Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

lemma W_le_of_pass (ha : Caps G a) (hp : PassOK G a pass) :
    W G a ≤ (Fintype.card V : ℝ)^2 + D G + failCount G pass := by
  linarith only [passBudget G a pass ha, passGap_nonneg G a pass hp]

/-- The smallest positive reciprocal gap when the directed capacity is eight. -/
lemma codeg_gap_eight {c : ℕ} (hc : 0 < c) (hc8 : c ≤ 8) (hne : c ≠ 8) :
    (1:ℝ)/56 ≤ 1/(c:ℝ) - 1/8 := by
  have h7 : c ≤ 7 := by omega
  have h := one_div_le_one_div_of_le (show (0:ℝ) < c by exact_mod_cast hc)
    (show (c:ℝ) ≤ 7 by exact_mod_cast h7)
  linarith only [h]

/-- Passes with first directed capacity eight but wrong codegree. No degree cap is
needed for this portion of the exceptional wedge count. -/
def wrongEight (v x w : V) : Prop := pass v x w ∧ a v x = 8 ∧ codeg G x w ≠ 8

def wrongEightCount : ℝ := wedgeSum G (fun v x w ↦ flag (wrongEight G a pass v x w))

lemma wrongEightCount_le (hp : PassOK G a pass) : wrongEightCount G a pass ≤ 56*passGap G a pass := by
  unfold passGap wrongEightCount
  rw [← wedgeSum_mul_left]
  apply wedgeSum_mono; intro v x w hx hw hxw
  by_cases h : wrongEight G a pass v x w
  · obtain ⟨hpass, h8, hne⟩ := h
    have hc8 : codeg G x w ≤ 8 := h8 ▸ hp v x w hx hw hxw hpass
    have hg := codeg_gap_eight (codeg_pos G hx hw) hc8 hne
    rw [flag, if_pos (show wrongEight G a pass v x w from ⟨hpass, h8, hne⟩), gapAt, if_pos hpass, h8]
    push_cast
    linarith only [hg]
  · simpa [flag, h] using (mul_nonneg (show (0:ℝ) ≤ 56 by norm_num) (gapAt_nonneg G a pass hp hx hw hxw))

lemma badPassCount_le_gap (hp : PassOK G a pass) {Δ : ℝ} (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    badPassCount G pass ≤ Δ * badArcCount G a + 56 * passGap G a pass := by
  have h1 : badPassCount G pass ≤ wedgeSum G (fun v x w ↦ flag (badArc a v x) + flag (wrongEight G a pass v x w)) := by
    apply wedgeSum_mono; intro v x w _ _ _
    apply le_trans _ (flag_or_le _ _)
    apply flag_mono
    rintro ⟨hpass, hne⟩
    by_cases h8 : a v x = 8
    · exact Or.inr ⟨hpass, h8, hne⟩
    · exact Or.inl (Or.inl h8)
  rw [wedgeSum_add] at h1
  exact h1.trans (add_le_add (wedgeSum_first_le G (fun _ _ _ ↦ flag_nonneg _) hΔ) (wrongEightCount_le G a pass hp))

/-- Quantitative count of all passing ordered wedges with codegree different from 8. -/
theorem badPassCount_le (ha : Caps G a) (hp : PassOK G a pass) {Δ : ℝ}
    (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) : badPassCount G pass ≤
    Δ * badArcCount G a + 56 * ((Fintype.card V : ℝ)^2 + D G + failCount G pass - W G a) := by
  linarith only [badPassCount_le_gap G a pass hp hΔ, passBudget G a pass ha]

/-- Exactly the three tests needed of a wedge before a set-intersection argument. -/
def regularWedge (v x w : V) : Prop :=
  pass v x w ∧ codeg G x w = 8 ∧ ¬badArc a v x ∧ ¬badArc a v w

def nongenericCount : ℝ := wedgeSum G (fun v x w ↦ flag (¬regularWedge G a pass v x w))

lemma nongenericCount_le_gap (hp : PassOK G a pass) {Δ : ℝ} (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    nongenericCount G a pass ≤ failCount G pass + 2*Δ*badArcCount G a + 56*passGap G a pass := by
  have h : nongenericCount G a pass ≤ wedgeSum G (fun v x w ↦
      ((flag (¬pass v x w) + flag (badArc a v x)) + flag (badArc a v w)) + flag (wrongEight G a pass v x w)) := by
    apply wedgeSum_mono; intro v x w _ _ _
    have cov : ¬regularWedge G a pass v x w →
        (((¬pass v x w ∨ badArc a v x) ∨ badArc a v w) ∨ wrongEight G a pass v x w) := by
      intro hn
      by_cases hpass : pass v x w
      · by_cases h1 : badArc a v x
        · exact Or.inl (Or.inl (Or.inr h1))
        · by_cases h2 : badArc a v w
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨hpass, by_contra fun h8 ↦ h1 (Or.inl h8), fun h8 ↦ hn ⟨hpass, h8, h1, h2⟩⟩
      · exact Or.inl (Or.inl (Or.inl hpass))
    calc
      _ ≤ _ := flag_mono cov
      _ ≤ _ := flag_or_le _ _
      _ ≤ _ := add_le_add (flag_or_le _ _) (le_refl _)
      _ ≤ _ := add_le_add (add_le_add (flag_or_le _ _) (le_refl _)) (le_refl _)
  rw [wedgeSum_add, wedgeSum_add, wedgeSum_add, wedgeSum_swap G (fun v x _ ↦ flag (badArc a v x))] at h
  have he : wedgeSum G (fun v x _ ↦ flag (badArc a v x)) ≤ Δ*badArcCount G a :=
    wedgeSum_first_le G (fun _ _ _ ↦ flag_nonneg _) hΔ
  unfold failCount
  have hw := wrongEightCount_le G a pass hp
  unfold wrongEightCount at hw
  linarith only [h, he, hw]

/-- End-to-end finite form at `m=√(8n)`. `errD` is the one-sided deficit in the
*degree sum*, not the average degree. All failure and exception counts use ordered
arcs/wedges. Use `drift_le` to bound the remaining drift by the degree variance. -/
theorem finite_stability (ha : Caps G a) (hp : PassOK G a pass) {m Δ errD : ℝ} (hm : 0 ≤ m)
    (hm2 : m^2 = 8*(Fintype.card V : ℝ)) (hd : Fintype.card V * m - D G ≤ errD)
    (hΔ : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    variance G m ≤ 16*(D G + failCount G pass) + 4*m*errD ∧
    m*badArcCount G a ≤ 504*(D G + failCount G pass + m*errD/8 + drift G m) ∧
    badPassCount G pass ≤ Δ*badArcCount G a + 56*(D G + failCount G pass + m*errD/4) ∧
    nongenericCount G a pass ≤ failCount G pass + 2*Δ*badArcCount G a + 56*(D G + failCount G pass + m*errD/4) := by
  have hw : W G a ≤ (Fintype.card V : ℝ)^2 + (D G + failCount G pass) := by
    linarith only [W_le_of_pass G a pass ha hp]
  refine ⟨variance_le_of_errors G a ha hm hm2 hw hd, badArcCount_le_of_errors G a ha hm hm2 hw hd, ?_, ?_⟩
  · linarith only [badPassCount_le G a pass ha hp hΔ, W_shortfall_le G a ha hm hm2 hd]
  · linarith only [nongenericCount_le_gap G a pass hp hΔ, passBudget G a pass ha, W_shortfall_le G a ha hm hm2 hd]

end E713.CapEnergy
