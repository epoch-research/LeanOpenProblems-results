import Submission.NonFano.ValleyFinite

/-! # A sequence of near-regular hosts on the valley orders

`exists_valleySequence` takes just the two sampler obstructions on `Fin n`
and an eventual **lower** edge bound on `18 * 4^j`. Its cap of 6 holds
pointwise. The sampled exponent is strictly increasing and the limits all
use the order of the returned graph. There is no global sharp limsup input.
-/

namespace NonFano
open Filter SimpleGraph StarTest

/-- A single sequence witnessing the sampler-to-valley transition. The
adjacency decision is part of the data, so the edge and signal expressions
also work without opening the Classical scope. -/
structure ValleySequence {W : Type*} (F : SimpleGraph W) where
  J : ℕ → ℕ
  strictMono_J : StrictMono J
  G : (t : ℕ) → SimpleGraph (Fin (valleyOrder (J t)))
  [decAdj : (t : ℕ) → DecidableRel (G t).Adj]
  free : ∀ t, F.Free (G t)
  maxDegree_le : ∀ t, ((G t).maxDegree : ℝ) ≤ 6 * Real.sqrt (valleyOrder (J t))
  edges_tendsto : Tendsto (fun t => 2 * ((G t).edgeFinset.card : ℝ) / scale32 (valleyOrder (J t)))
    atTop (nhds 3)
  excess_tendsto : Tendsto (fun t => (excess (G t) 9 : ℝ) / (valleyOrder (J t) : ℝ)^2) atTop (nhds 0)
  dev_tendsto : Tendsto (fun t => dev (G t) 9 / (valleyOrder (J t) : ℝ)^2) atTop (nhds 0)
  variance_tendsto : Tendsto (fun t => (∑ v, (((G t).degree v : ℝ) - 3*Real.sqrt (valleyOrder (J t)))^2) /
    (valleyOrder (J t) : ℝ)^2) atTop (nhds 0)
  Z_tendsto : Tendsto (fun t => Z (G t) / (valleyOrder (J t) : ℝ)^2) atTop (nhds 9)

attribute [instance] ValleySequence.decAdj

namespace ValleySequence
variable {W : Type*} {F : SimpleGraph W} (s : ValleySequence F)

theorem le_J (t : ℕ) : t ≤ s.J t := s.strictMono_J.id_le t

theorem tendsto_J : Tendsto s.J atTop atTop := s.strictMono_J.tendsto_atTop

theorem tendsto_order : Tendsto (fun t => valleyOrder (s.J t)) atTop atTop :=
  valleyOrder_strictMono.tendsto_atTop.comp s.tendsto_J

/-- A positive lower second-moment parameter for reusing the separation API
can be read off the limit rather than added as a new hypothesis. -/
theorem eventually_Z_lower {z : ℝ} (hz : z < 9) :
    ∀ᶠ t in atTop, z*(valleyOrder (s.J t) : ℝ)^2 ≤ Z (s.G t) := by
  filter_upwards [s.Z_tendsto.eventually_const_lt hz] with t ht
  exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (valleyOrder_pos _)) 2)).mp ht.le

end ValleySequence

open Valley

private theorem tendsto_of_valley_error {f η : ℕ → ℝ} {x : ℝ} (hη : Tendsto η atTop (nhds 0))
    (h : ∀ t, |f t - x| ≤ η t) : Tendsto f atTop (nhds x) := by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  filter_upwards [hη.eventually_lt_const hε] with t ht using (Real.dist_eq ..).symm ▸ (h t).trans_lt ht

/-- Choose the cap and order threshold anew for each error `1/(t+1)`, then
diagonalize in the *exponent*. The forbidden graph needs no vertex labels,
finite enumeration or adjacency decisions of its own. -/
theorem exists_valleySequence {W : Type*} (F : SimpleGraph W)
    (hF : ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      F.Free G → NoGroupWire 23 4 1000 G ∧ NoRichSample G)
    (hl : ValleyLower F) : Nonempty (ValleySequence F) := by
  let η (t : ℕ) : ℝ := 1/((t : ℝ)+1)
  have hη : Tendsto η atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hηpos (t : ℕ) : 0 < η t := by dsimp [η]; positivity
  obtain ⟨J,hJ,h⟩ := extraction_forall_of_eventually fun t => eventually_exists_close F hF hl (hηpos t)
  choose G i hG using h
  have hc (t : ℕ) : Close (G t) (η t) := (hG t).2.2
  exact ⟨{
    J := J
    strictMono_J := hJ
    G := G
    decAdj := i
    free := fun t => (hG t).1
    maxDegree_le := fun t => (hG t).2.1
    edges_tendsto := tendsto_of_valley_error hη fun t => (hc t).edges
    excess_tendsto := squeeze_zero (fun t => by positivity) (fun t => (hc t).excess) hη
    dev_tendsto := squeeze_zero (fun t => devRatio_nonneg (G t)) (fun t => (hc t).dev) hη
    variance_tendsto := squeeze_zero (fun t => varianceRatio_nonneg (G t)) (fun t => (hc t).variance) hη
    Z_tendsto := tendsto_of_valley_error hη fun t => (hc t).z }⟩

open scoped Classical in
/-- Adapter for a legacy obstruction theorem whose statement selected the
Classical adjacency decision rather than quantifying over decisions. -/
theorem exists_valleySequence_of_classical {W : Type*} (F : SimpleGraph W)
    (hF : ∀ n (G : SimpleGraph (Fin n)),
      F.Free G → NoGroupWire 23 4 1000 G ∧ NoRichSample G)
    (hl : ValleyLower F) : Nonempty (ValleySequence F) := by
  apply exists_valleySequence F _ hl
  intro n G i hf
  have hi : i = fun x y => Classical.propDecidable (G.Adj x y) := Subsingleton.elim ..
  subst i
  exact hF n G hf

end NonFano
