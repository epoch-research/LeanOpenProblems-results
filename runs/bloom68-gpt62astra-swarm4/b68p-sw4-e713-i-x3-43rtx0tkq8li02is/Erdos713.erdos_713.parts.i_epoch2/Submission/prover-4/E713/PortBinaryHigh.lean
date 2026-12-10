import Submission.E713.PortData
import Submission.E713.PortBinaryGeom

/-! # The binary peak graphs

At each positive extension degree `k` the graph is the full fourfold blowup of
the ordinary loopless affine polarity graph on `GF(2^k)²`. With `q = 2^k`, it
has exactly `4q²` vertices, `16(q³−q)` darts, and `8(q³−q)` ordinary edges.
Thus its edges divided by the `3/2`-power of the order tend to one.
-/

namespace E713.Port
open SimpleGraph Filter
open scoped BigOperators Topology
noncomputable section

/-- The binary construction uses this graph in characteristic two. Its definition and
codegree bound make sense over every field. Loops of the raw incidence relation are removed. -/
def binaryU (Q : Type*) [Field Q] : SimpleGraph (Q × Q) where
  Adj a b := a ≠ b ∧ BinaryInc a b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, binaryInc_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem binaryU_linear {Q : Type*} [Field Q] [Fintype Q] (a b : Q × Q) (h : a ≠ b) :
    C (binaryU Q) a b ≤ 1 := by
  classical
  apply Finset.card_le_one_iff.mpr
  intro u v hu hv
  simp only [Finset.mem_inter, mem_neighborFinset] at hu hv
  exact binaryInc_unique h hu.1.2 hu.2.2 hv.1.2 hv.2.2

/-- Interface to the purely graph-theoretic slot deductions. Projecting an ordinary
copy need only give distinct hubs and exclude *total* line collapse; in particular the
projection need not be faithful across hub and root labels or injective on the roots. -/
theorem binary_free_of_projection {W Q : Type*} [Field Q] [CharP Q 2] (H : SimpleGraph W)
    (project : H ⊑ Blow4 (binaryU Q) → ∃ (p : Hub → Q × Q) (r : Root → Q × Q),
      Function.Injective p ∧ (¬∀ L, r L = r .l) ∧
        ∀ h L, IsFlag h L → (binaryU Q).Adj (p h) (r L)) : H.Free (Blow4 (binaryU Q)) := by
  intro hc
  obtain ⟨p, r, hp, hr, edges⟩ := project hc
  exact no_J_binary p r hp hr fun h L hj ↦ (edges h L hj).2

variable {Q : Type*} [Field Q]

private def mate (p : Q × Q) (t : Q) : Q × Q := (t, p.1*t - p.2)

private theorem inc_mate (p : Q × Q) (t : Q) : BinaryInc p (mate p t) := by
  change _ = p.2 + (_ - p.2)
  abel

private theorem mate_eq {p u : Q × Q} (h : BinaryInc p u) : mate p u.1 = u :=
  binaryInc_eq_of_fst_eq (binaryInc_symm (inc_mate p u.1)) (binaryInc_symm h) rfl

private theorem loop_iff [CharP Q 2] (p : Q × Q) (t : Q) :
    p = mate p t ↔ p.1 = 0 ∧ t = 0 := by
  constructor
  · intro e
    have h := inc_mate p t
    rw [← e] at h
    change p.1*p.1 = p.2+p.2 at h
    rw [CharTwo.add_self_eq_zero, mul_self_eq_zero] at h
    exact ⟨h, (congrArg Prod.fst e).symm.trans h⟩
  · rintro ⟨hx,rfl⟩
    exact Prod.ext hx (by simp only [mate, mul_zero, zero_sub, CharTwo.neg_eq])

private def loopsEquiv [CharP Q 2] : {t : (Q × Q) × Q // t.1 = mate t.1 t.2} ≃ Q where
  toFun t := t.1.1.2
  invFun y := ⟨((0,y),0), (loop_iff _ _).2 ⟨rfl,rfl⟩⟩
  left_inv t := by
    obtain ⟨h₁,h₂⟩ := (loop_iff _ _).1 t.2
    exact Subtype.ext (Prod.ext (Prod.ext h₁.symm rfl) h₂.symm)
  right_inv _ := rfl

private def simpleDartsEquiv : (binaryU Q).Dart ≃ {t : (Q × Q) × Q // t.1 ≠ mate t.1 t.2} where
  toFun d := ⟨(d.fst,d.snd.1), fun h ↦ d.adj.1 (h.trans (mate_eq d.adj.2))⟩
  invFun t := ⟨(t.1.1, mate t.1.1 t.1.2), t.2, inc_mate _ _⟩
  left_inv d := Dart.ext _ _ (Prod.ext rfl (mate_eq d.adj.2))
  right_inv _ := rfl

private theorem darts_eq_card_dart {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Darts G = Nat.card G.Dart := by
  classical
  rw [Nat.card_eq_fintype_card, dart_card_eq_sum_degrees, Darts]

/-- Of the `q³` raw incidences exactly `q` are loops: they are indexed by the
height of a vertex whose abscissa is zero. -/
theorem binaryU_darts_add (Q : Type*) [Field Q] [CharP Q 2] [Fintype Q] :
    Darts (binaryU Q) + Nat.card Q = Nat.card Q ^ 3 := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (fun t : (Q × Q) × Q ↦ t.1 = mate t.1 t.2))
  rw [Nat.card_sum, Nat.card_congr (loopsEquiv (Q := Q)),
    ← Nat.card_congr (simpleDartsEquiv (Q := Q)), Nat.card_prod, Nat.card_prod,
    ← darts_eq_card_dart] at h
  simpa only [pow_succ, pow_zero, one_mul, add_comm (Nat.card Q)] using h

theorem binaryU_darts (Q : Type*) [Field Q] [CharP Q 2] [Fintype Q] :
    Darts (binaryU Q) = Nat.card Q ^ 3 - Nat.card Q := by
  have := binaryU_darts_add Q
  omega

private def blowDartEquiv {V : Type*} (G : SimpleGraph V) :
    (Blow4 G).Dart ≃ G.Dart × (Fin 4 × Fin 4) where
  toFun d := (⟨(d.fst.1,d.snd.1),d.adj⟩, d.fst.2,d.snd.2)
  invFun e := ⟨((e.1.fst,e.2.1),(e.1.snd,e.2.2)),e.1.adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every directed edge of a simple graph lifts to sixteen directed edges. -/
theorem darts_blow4 {V : Type*} [Fintype V] (G : SimpleGraph V) : Darts (Blow4 G) = 16*Darts G := by
  rw [darts_eq_card_dart, darts_eq_card_dart, Nat.card_congr (blowDartEquiv G)]
  simp [mul_comm]

theorem binary_blow4_darts (Q : Type*) [Field Q] [Fintype Q] [CharP Q 2] :
    Darts (Blow4 (binaryU Q)) = 16*(Nat.card Q ^ 3 - Nat.card Q) := by
  rw [darts_blow4, binaryU_darts]

/-- Our candidate on order `4(2^k)²`; cardinality theorems assume `k ≠ 0`. -/
def binaryHigh (k : ℕ) := Blow4 (binaryU (GaloisField 2 k))

/-- The orders under consideration; the field realizes these for all positive `k`. -/
def binaryOrder (k : ℕ) : ℕ := 4*(2^k)^2

local instance binaryFintype (k : ℕ) : Fintype (GaloisField 2 k) := Fintype.ofFinite _

theorem card_binaryHigh (k : ℕ) (hk : k ≠ 0) :
    Nat.card (((GaloisField 2 k) × (GaloisField 2 k)) × Fin 4) = binaryOrder k := by
  rw [Nat.card_prod, Nat.card_prod, GaloisField.card 2 k hk, Nat.card_fin, binaryOrder, pow_two, mul_comm 4]

theorem binaryHigh_darts (k : ℕ) (hk : k ≠ 0) : Darts (binaryHigh k) = 16*((2^k)^3 - 2^k) := by
  rw [binaryHigh, binary_blow4_darts, GaloisField.card 2 k hk]

theorem binaryHigh_edges (k : ℕ) (hk : k ≠ 0) : Nat.card (binaryHigh k).edgeSet =
    8*((2^k)^3 - 2^k) := by
  classical
  have h := (binaryHigh k).sum_degrees_eq_twice_card_edges
  change Darts (binaryHigh k) = _ at h
  rw [binaryHigh_darts k hk, edgeFinset_card, ← Nat.card_eq_fintype_card] at h
  omega

/-- Finite ordinary extremal lower bound, using freeness only at the indicated order. -/
theorem binary_extremal_lower {W : Type*} {H : SimpleGraph W} (k : ℕ) (hk : k ≠ 0)
    (hfree : H.Free (binaryHigh k)) : 8*((2^k)^3 - 2^k) ≤ extremalNumber (binaryOrder k) H := by
  classical
  have h := card_edgeFinset_le_extremalNumber hfree
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    card_binaryHigh k hk, binaryHigh_edges k hk] at h
  exact h

private theorem binaryOrder_cast (k : ℕ) : (binaryOrder k : ℝ) = 4*((2:ℝ)^k)^2 := by
  simp [binaryOrder]

private theorem binaryOrder_sqrt (k : ℕ) : Real.sqrt (binaryOrder k) = 2*(2:ℝ)^k := by
  rw [binaryOrder_cast, show 4*((2:ℝ)^k)^2 = (2*2^k)^2 by ring, Real.sqrt_sq (by positivity)]

private theorem binaryOrder_normalizer (k : ℕ) :
    (binaryOrder k : ℝ)^(3/2 : ℝ) = (binaryOrder k : ℝ)*Real.sqrt (binaryOrder k) := by
  rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add (by rw [binaryOrder_cast]; positivity),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Exact ordinary edge coefficient at every positive extension degree. -/
theorem binaryHigh_edge_density_eq (k : ℕ) (hk : k ≠ 0) :
    (Nat.card (binaryHigh k).edgeSet : ℝ)/(binaryOrder k : ℝ)^(3/2:ℝ) =
      1 - 4/(binaryOrder k : ℝ) := by
  have h : 2^k ≤ ((2:ℕ)^k)^3 := le_self_pow (Nat.one_le_iff_ne_zero.mpr (by positivity)) (by decide)
  rw [binaryHigh_edges k hk, Nat.cast_mul, Nat.cast_sub h, binaryOrder_normalizer,
    binaryOrder_sqrt, binaryOrder_cast]
  push_cast
  field_simp
  ring

theorem tendsto_binaryOrder : Tendsto binaryOrder atTop atTop := by
  apply tendsto_atTop_mono (f := fun k : ℕ ↦ 2^k) _
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  intro k
  have h : 2^k ≤ ((2:ℕ)^k)^2 := le_self_pow (Nat.one_le_iff_ne_zero.mpr (by positivity)) (by decide)
  unfold binaryOrder
  omega

/-- The actual ordinary edge counts, rather than just a lower estimate, attain limiting
coefficient one along these orders. -/
theorem tendsto_binaryHigh_edge_density : Tendsto
    (fun k ↦ (Nat.card (binaryHigh k).edgeSet : ℝ)/(binaryOrder k : ℝ)^(3/2:ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun k ↦ (binaryOrder k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_binaryOrder
  have h' : Tendsto (fun k ↦ (1:ℝ) - 4*(binaryOrder k : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub <| (tendsto_const_nhds (x := (4:ℝ))).mul
      h.inv_tendsto_atTop
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  rw [binaryHigh_edge_density_eq k hk.ne', div_eq_mul_inv]

/-- Dart normalization as in `PortData`: the coefficient is twice the ordinary
edge coefficient, not the same coefficient. -/
theorem tendsto_binaryHigh_dart_density : Tendsto
    (fun k ↦ (Darts (binaryHigh k) : ℝ) / ((binaryOrder k : ℝ)*Real.sqrt (binaryOrder k)))
    atTop (𝓝 2) := by
  classical
  have h := (tendsto_const_nhds (x := (2:ℝ))).mul tendsto_binaryHigh_edge_density
  rw [mul_one] at h
  apply h.congr
  intro k
  have e := (binaryHigh k).sum_degrees_eq_twice_card_edges
  change Darts (binaryHigh k) = _ at e
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card] at e
  rw [e, Nat.cast_mul, Nat.cast_ofNat, binaryOrder_normalizer, mul_div_assoc]

/-- Any number below one is exceeded by the normalized extremal number at all
sufficiently large binary peak orders, assuming the blowups are `H`-free. -/
theorem binary_eventually_extremal_gt {W : Type*} {H : SimpleGraph W}
    (free : ∀ k, k ≠ 0 → H.Free (binaryHigh k)) {c : ℝ} (hc : c < 1) :
    ∀ᶠ k : ℕ in atTop, c < (extremalNumber (binaryOrder k) H : ℝ)/(binaryOrder k : ℝ)^(3/2:ℝ) := by
  filter_upwards [tendsto_binaryHigh_edge_density.eventually_const_lt hc,
    eventually_gt_atTop (0:ℕ)] with k hk hpos
  apply hk.trans_le <| div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (binaryHigh_edges k hpos.ne').trans_le (binary_extremal_lower k hpos.ne' (free _ hpos.ne'))

theorem binary_frequently_extremal_gt {W : Type*} {H : SimpleGraph W}
    (free : ∀ k, k ≠ 0 → H.Free (binaryHigh k)) {c : ℝ} (hc : c < 1) :
    ∃ᶠ n : ℕ in atTop, c < (extremalNumber n H : ℝ)/(n : ℝ)^(3/2:ℝ) :=
  tendsto_binaryOrder.frequently (binary_eventually_extremal_gt free hc).frequently

end
end E713.Port
