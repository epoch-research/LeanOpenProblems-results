import Submission.ClusterContract
import Submission.ClusterMoments

/-!
# Finite endpoint for contraction

The volume loss is measured relative to `n * d` on the *current* host, of order
`n = Fintype.card V`. No comparison with an earlier host is used in the density estimate.
We compare orders separately, so a pruning step may change the order on a much larger
scale than the admissible density loss.
-/

open Finset SimpleGraph

-- `norm_num` checks the literal decimal tolerances and the uniform power threshold below.
set_option exponentiation.threshold 512

namespace E713.Cluster

/-- Common-neighborhood tolerance in the finite endpoint. -/
abbrev endEta : ℝ := 1e-130

/-- Packing tolerance in the finite endpoint. The moment tolerance may be smaller. -/
abbrev endZeta : ℝ := 1e-400

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℕ} {rel : V → V → Prop}

namespace Bags

/-- A finite contraction estimate in the units of the original host. The three loss
budgets are: `η` in input volume, `2(1+t)η` on the covered rows, and `4η` at the two
ends of incidences touching uncovered vertices. Valid even for an empty host. -/
theorem volume_relative_of_dev (B : Bags G t rel) [iG : ∀ u, Fintype (G.neighborSet u)]
    {d η : ℝ} (hd : 0 ≤ d) (hη : 0 ≤ η)
    (hvol : (1 - η) * nV V * d ≤ volume G) (hdev : dev G d ≤ η * nV V * d^2)
    (hcov : (1 - η) * nV V ≤ (t : ℝ) * B.blocks.card)
    (hlarge : ∀ F ∈ B.blocks, (1 - η) * d ≤ ((common G F).card : ℝ) ∧
      ∀ u ∈ F, (G.degree u : ℝ) ≤ (1 + η) * d) :
    (1 - (7 + 2 * (t : ℝ)) * η) * nV V * d ≤ (t : ℝ)^2 * volume (quotient G B.blocks) := by
  have hn : 0 ≤ nV V := Nat.cast_nonneg _
  let U : ℕ := Fintype.card V - t * B.blocks.card
  have hu : (U : ℝ) ≤ η * nV V := by
    dsimp only [U]
    rw [Nat.cast_sub B.mul_card_blocks_le, Nat.cast_mul]
    change nV V - _ ≤ _
    linarith only [hcov]
  have hroot : Real.sqrt U * Real.sqrt (dev G d) ≤ η * nV V * d := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hη hn) hd)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg U), Real.sq_sqrt (dev_nonneg G d)]
    calc
      _ ≤ (η * nV V) * (η * nV V * d^2) :=
        mul_le_mul hu hdev (dev_nonneg G d) (mul_nonneg hη hn)
      _ = _ := by ring
  -- The caller's neighborhood enumeration need not be the classical one used in `ClusterContract`.
  have hdeg (F : Finset V) (hF : F ∈ B.blocks) (u : V) (huF : u ∈ F)
      (i : Fintype (G.neighborSet u)) : (@SimpleGraph.degree _ G u i : ℝ) ≤ (1 + η) * d := by
    rw [Subsingleton.elim i (iG u)]
    exact (hlarge F hF).2 u huF
  have h := B.volume_le_quotient_dev hd hη (fun F hF => (hlarge F hF).1)
    (fun F hF u huF => hdeg F hF u huF _)
  change volume G ≤ _ + 2 * ((U : ℝ) * d + Real.sqrt U * Real.sqrt (dev G d)) at h
  linarith only [hvol, h, mul_le_mul_of_nonneg_right hu hd, hroot]

/-- The finite endpoint in `n * d` units, where `n` is the *post-pruning* order.
In particular, no lower bound on `n`, approximation of `n`, or upper bound on `volume G`
is needed for this inequality. -/
theorem end_volume_relative (B : Bags G 28 rel) [∀ u, Fintype (G.neighborSet u)] {d τ : ℝ}
    (hd : 0 ≤ d) (hτ : τ ≤ endZeta)
    (hvol : (1 - τ) * nV V * d ≤ volume G) (hdev : dev G d ≤ 4 * τ * nV V * d^2)
    (hcov : (1 - 4 * endZeta / endEta) * nV V ≤ 28 * (B.blocks.card : ℝ))
    (hlarge : ∀ F ∈ B.blocks, (1 - endEta) * d ≤ ((common G F).card : ℝ) ∧
      ∀ u ∈ F, (G.degree u : ℝ) ≤ (1 + endZeta) * d) :
    (1 - 1e-121) * nV V * d ≤ (28 : ℝ)^2 * volume (quotient G B.blocks) := by
  have hn : 0 ≤ nV V := Nat.cast_nonneg _
  have hζη : endZeta ≤ endEta := by norm_num [endZeta, endEta]
  have h4 : 4 * τ ≤ endEta := (mul_le_mul_of_nonneg_left hτ (by norm_num : (0 : ℝ) ≤ 4)).trans
    (by norm_num [endEta, endZeta])
  have hcov' := (mul_le_mul_of_nonneg_right
    (show 1 - endEta ≤ 1 - 4 * endZeta / endEta by norm_num [endZeta, endEta]) hn).trans hcov
  have h := B.volume_relative_of_dev hd (show 0 ≤ endEta by norm_num [endEta])
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (hτ.trans hζη) 1) hn) hd).trans hvol)
    (hdev.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hn) (sq_nonneg d)))
    hcov' (fun F hF => ⟨(hlarge F hF).1, fun u hu => ((hlarge F hF).2 u hu).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right hζη 1) hd)⟩)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (1 - 1e-121 : ℝ) ≤ 1 - (7 + 2 * (28 : ℕ)) * endEta by norm_num [endEta]) hn) hd).trans h

/-- Convert a relative volume estimate into quotient units, using only disjointness and
`d = √(t n)`. Discarding some vertices can only decrease `m √m`. -/
theorem volume_lower_of_relative (B : Bags G t rel) {d α : ℝ} (ht : 0 < t) (hα : 0 ≤ α)
    (hd : d = Real.sqrt ((t : ℝ) * nV V))
    (h : α * nV V * d ≤ (t : ℝ)^2 * volume (quotient G B.blocks)) :
    α * (B.blocks.card : ℝ) * Real.sqrt B.blocks.card ≤ volume (quotient G B.blocks) := by
  have hn : 0 ≤ nV V := Nat.cast_nonneg _
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hsize : (t : ℝ) * B.blocks.card ≤ nV V := by exact_mod_cast B.mul_card_blocks_le
  have hroot : (t : ℝ) * Real.sqrt B.blocks.card ≤ d := by
    rw [hd]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (mul_nonneg ht'.le hn), pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsize ht'.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht')
  calc
    _ = α * (((t : ℝ) * B.blocks.card) * ((t : ℝ) * Real.sqrt B.blocks.card)) := by ring
    _ ≤ α * (nV V * d) := mul_le_mul_of_nonneg_left
      (mul_le_mul hsize hroot (mul_nonneg ht'.le (Real.sqrt_nonneg _)) hn) hα
    _ = α * nV V * d := (mul_assoc ..).symm
    _ ≤ _ := h

/-- The concrete density requirement in quotient units, independent of any dyadic order test. -/
theorem end_volume (B : Bags G 28 rel) [∀ u, Fintype (G.neighborSet u)] {d τ : ℝ}
    (hd : d = Real.sqrt (28 * nV V)) (hτ : τ ≤ endZeta)
    (hvol : (1 - τ) * nV V * d ≤ volume G) (hdev : dev G d ≤ 4 * τ * nV V * d^2)
    (hcov : (1 - 4 * endZeta / endEta) * nV V ≤ 28 * (B.blocks.card : ℝ))
    (hlarge : ∀ F ∈ B.blocks, (1 - endEta) * d ≤ ((common G F).card : ℝ) ∧
      ∀ u ∈ F, (G.degree u : ℝ) ≤ (1 + endZeta) * d) :
    (1 - 1e-121) * (B.blocks.card : ℝ) * Real.sqrt B.blocks.card ≤
      volume (quotient G B.blocks) :=
  B.volume_lower_of_relative (by decide) (by norm_num) hd
    (B.end_volume_relative (hd ▸ Real.sqrt_nonneg _) hτ hvol hdev hcov hlarge)

end Bags

/- Order bookkeeping, independent of all graph statistics. -/

/-- Wide acceptance window on the **current** host: in particular it accepts the tighter
`[1.99999, 2.00001]` window, as well as changes of order by a factor in `[0.999, 1.001]`
from a reference host in the tight window. -/
abbrev EndOrder (n : ℝ) (k : ℕ) : Prop :=
  1.995 * ((2 : ℝ)^k)^2 ≤ n / 28 ∧ n / 28 ≤ 2.005 * ((2 : ℝ)^k)^2

/-- Independent slacks for the order of the reference host and for the pruning step. -/
theorem end_order_of_pruning {n n₀ : ℝ} {k : ℕ}
    (hlo : 1.99999 * ((2 : ℝ)^k)^2 ≤ n₀ / 28) (hhi : n₀ / 28 ≤ 2.00001 * ((2 : ℝ)^k)^2)
    (hpruneLo : 0.999 * n₀ ≤ n) (hpruneHi : n ≤ 1.001 * n₀) : EndOrder n k := by
  constructor <;> linarith only [hlo, hhi, hpruneLo, hpruneHi, sq_nonneg ((2 : ℝ)^k)]

theorem end_order_of_tight {n : ℝ} {k : ℕ}
    (hlo : 1.99999 * ((2 : ℝ)^k)^2 ≤ n / 28) (hhi : n / 28 ≤ 2.00001 * ((2 : ℝ)^k)^2) :
    EndOrder n k := by
  constructor <;> linarith only [hlo, hhi, sq_nonneg ((2 : ℝ)^k)]

theorem end_order_of_pruning_ratio {n n₀ : ℝ} {k : ℕ}
    (hlo : 1.99999 * ((2 : ℝ)^k)^2 ≤ n₀ / 28) (hhi : n₀ / 28 ≤ 2.00001 * ((2 : ℝ)^k)^2)
    (hpruneLo : 0.999 ≤ n / n₀) (hpruneHi : n / n₀ ≤ 1.001) : EndOrder n k := by
  have hn₀ : 0 < n₀ := by
    have hp : 0 < 1.99999 * ((2 : ℝ)^k)^2 := by positivity
    linarith only [hlo, hp]
  exact end_order_of_pruning hlo hhi ((le_div_iff₀ hn₀).mp hpruneLo) ((div_le_iff₀ hn₀).mp hpruneHi)

/-- The midpoint order `56 · 4^k` in units of the quotient. -/
theorem end_midpoint (k : ℕ) : (56 * (4 : ℝ)^k) / 28 = 2 * ((2 : ℝ)^k)^2 := by
  rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm 2 k, pow_mul]
  ring

/-- Specialization for pruning a host of exactly the midpoint order. The tolerance is
on a ratio, not an exact equality of orders before and after pruning. -/
theorem end_order_of_midpoint_ratio {n : ℝ} {k : ℕ}
    (hlo : 0.999 ≤ n / (56 * (4 : ℝ)^k)) (hhi : n / (56 * (4 : ℝ)^k) ≤ 1.001) : EndOrder n k := by
  apply end_order_of_pruning_ratio (n₀ := 56 * (4 : ℝ)^k) _ _ hlo hhi <;>
    rw [end_midpoint] <;> linarith only [sq_nonneg ((2 : ℝ)^k)]

/-- The size threshold in the endpoint is uniform: no rate depending on `G` is involved. -/
theorem end_large_power {k : ℕ} (hk : 500 ≤ k) : 10^125 ≤ (2 : ℕ)^k :=
  (show 10^125 ≤ (2 : ℕ)^500 by norm_num).trans (Nat.pow_le_pow_right (by decide) hk)

theorem end_large_order {m k : ℕ} (hq : 10^125 ≤ (2 : ℕ)^k)
    (hm : 1.99 * ((2 : ℝ)^k)^2 ≤ m) : 10^250 ≤ m := by
  have h : ((2 : ℝ)^k)^2 ≤ m := by linarith only [hm, sq_nonneg ((2 : ℝ)^k)]
  calc
    10^250 = (10^125 : ℕ)^2 := by norm_num
    _ ≤ ((2 : ℕ)^k)^2 := Nat.pow_le_pow_left hq 2
    _ ≤ m := by exact_mod_cast h

namespace Bags

/-- Order comparison relative to the current host, before any midpoint test. -/
theorem end_card_relative (B : Bags G 28 rel)
    (hcov : (1 - 4 * endZeta / endEta) * nV V ≤ 28 * (B.blocks.card : ℝ)) :
    (1 - 4 * endZeta / endEta) * (nV V / 28) ≤ B.blocks.card ∧ (B.blocks.card : ℝ) ≤ nV V / 28 := by
  have hcap : 28 * (B.blocks.card : ℝ) ≤ nV V := by exact_mod_cast B.mul_card_blocks_le
  constructor <;> linarith only [hcov, hcap]

/-- The order bounds for an off-peak quotient; independent of degrees and volume. -/
theorem end_size_window (B : Bags G 28 rel) {k : ℕ}
    (hcov : (1 - 4 * endZeta / endEta) * nV V ≤ 28 * (B.blocks.card : ℝ)) (horder : EndOrder (nV V) k) :
    1.99 * ((2 : ℝ)^k)^2 ≤ B.blocks.card ∧ (B.blocks.card : ℝ) ≤ 2.01 * ((2 : ℝ)^k)^2 := by
  obtain ⟨hlo, hhi⟩ := B.end_card_relative hcov
  have hfloor := (mul_le_mul_of_nonneg_right
    (show (0.999 : ℝ) ≤ 1 - 4 * endZeta / endEta by norm_num [endZeta, endEta])
    (div_nonneg (show 0 ≤ nV V from Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 28))).trans hlo
  constructor <;> linarith only [hfloor, hhi, horder.1, horder.2, sq_nonneg ((2 : ℝ)^k)]

section Relabel
omit [Fintype V]

/-- The quotient, with its vertices numbered from `0` to `B.blocks.card - 1`. -/
noncomputable def finQuotient (B : Bags G t rel) : SimpleGraph (Fin B.blocks.card) :=
  (quotient G B.blocks).comap B.blocks.equivFin.symm

/-- Number both bags and slots in one embedding. -/
noncomputable def finBag (B : Bags G t rel) : Fin B.blocks.card × Fin t ↪ V :=
  (B.blocks.equivFin.symm.prodCongr (Equiv.refl (Fin t))).toEmbedding.trans B.tileMap

theorem finBag_mem (B : Bags G t rel) (i : Fin B.blocks.card) (s : Fin t) :
    B.finBag (i, s) ∈ (B.blocks.equivFin.symm i).val := B.tileMap_mem _ _

theorem finBag_cross (B : Bags G t rel) {i j : Fin B.blocks.card × Fin t} (h : B.finQuotient.Adj i.1 j.1) :
    G.Adj (B.finBag i) (B.finBag j) := B.tileMap_adj h i.2 j.2

theorem finBag_safe (B : Bags G t rel) {i j : Fin B.blocks.card × Fin t} (he : i.1 = j.1) (hne : i ≠ j) :
    rel (B.finBag i) (B.finBag j) := by
  rcases i with ⟨a, s⟩
  rcases j with ⟨b, r⟩
  change a = b at he
  subst b
  exact B.safe _ (B.blocks.equivFin.symm a).property (B.finBag_mem a s) (B.finBag_mem a r)
    (B.finBag.injective.ne hne)

end Relabel
end Bags

/-- Relabeling preserves the (unnormalized) volume, with no adjacency instances to transport. -/
theorem volume_eq_of_iso {W : Type*} [Fintype W] {H : SimpleGraph W} (e : G ≃g H) : volume G = volume H := by
  classical
  apply Fintype.sum_equiv e.toEquiv
  intro x
  exact_mod_cast (e.degree_eq x).symm

omit [Fintype V] in
theorem Bags.finQuotient_volume (B : Bags G t rel) : volume B.finQuotient = volume (quotient G B.blocks) :=
  volume_eq_of_iso (Iso.comap B.blocks.equivFin.symm (quotient G B.blocks))

/-- Real handshake formula using the caller's decidable adjacency. -/
theorem volume_eq_twice_card_edges (H : SimpleGraph V) [DecidableRel H.Adj] :
    volume H = 2 * (H.edgeFinset.card : ℝ) := by
  rw [volume_eq_sum_degree]
  exact_mod_cast H.sum_degrees_eq_twice_card_edges

/-- Precisely the data of a finite numbered base at a dyadic gap. The edge count can be
read with *any* decidable adjacency on the returned graph. Nothing here refers to a
particular forbidden graph, lifting theorem, or choice of intra-bag relation. -/
abbrev EndData (G : SimpleGraph V) (rel : V → V → Prop) (m k : ℕ) : Prop :=
  ∃ (Y : SimpleGraph (Fin m)) (bag : Fin m × Fin 28 ↪ V),
    (∀ {i j : Fin m × Fin 28}, Y.Adj i.1 j.1 → G.Adj (bag i) (bag j)) ∧
    (∀ {i j : Fin m × Fin 28}, i.1 = j.1 → i ≠ j → rel (bag i) (bag j)) ∧
    10^250 ≤ m ∧
    (∀ [DecidableRel Y.Adj], (1 - 1e-121) * (m : ℝ) * Real.sqrt m ≤ 2 * (Y.edgeFinset.card : ℝ)) ∧
    1.99 * ((2 : ℝ)^k)^2 ≤ m ∧ (m : ℝ) ≤ 2.01 * ((2 : ℝ)^k)^2

/-- Complete finite bridge. The witnesses are `B.finQuotient` and `B.finBag` and their
order is exactly `B.blocks.card`. The density scale only uses the current host; the
separate, much coarser `EndOrder` hypothesis is used solely to locate the order of `Y`. -/
theorem Bags.end_contract_data (B : Bags G 28 rel) [∀ u, Fintype (G.neighborSet u)] (k : ℕ) {d τ : ℝ}
    (hd : d = Real.sqrt (28 * nV V)) (hτ : τ ≤ endZeta)
    (hvol : (1 - τ) * nV V * d ≤ volume G) (hdev : dev G d ≤ 4 * τ * nV V * d^2)
    (hcov : (1 - 4 * endZeta / endEta) * nV V ≤ 28 * (B.blocks.card : ℝ))
    (hlarge : ∀ F ∈ B.blocks, (1 - endEta) * d ≤ ((common G F).card : ℝ) ∧
      ∀ u ∈ F, (G.degree u : ℝ) ≤ (1 + endZeta) * d)
    (hq : 10^125 ≤ (2 : ℕ)^k) (horder : EndOrder (nV V) k) : EndData G rel B.blocks.card k := by
  obtain ⟨hlo, hhi⟩ := B.end_size_window hcov horder
  refine ⟨B.finQuotient, B.finBag, B.finBag_cross, B.finBag_safe, end_large_order hq hlo, ?_, hlo, hhi⟩
  intro inst
  rw [← volume_eq_twice_card_edges, B.finQuotient_volume]
  exact B.end_volume hd hτ hvol hdev hcov hlarge

/-- Direct midpoint-ratio interface after pruning, with a uniform lower bound on `k`. -/
theorem Bags.end_contract_data_pruned (B : Bags G 28 rel) [∀ u, Fintype (G.neighborSet u)] (k : ℕ) {d τ : ℝ}
    (hd : d = Real.sqrt (28 * nV V)) (hτ : τ ≤ endZeta)
    (hvol : (1 - τ) * nV V * d ≤ volume G) (hdev : dev G d ≤ 4 * τ * nV V * d^2)
    (hcov : (1 - 4 * endZeta / endEta) * nV V ≤ 28 * (B.blocks.card : ℝ))
    (hlarge : ∀ F ∈ B.blocks, (1 - endEta) * d ≤ ((common G F).card : ℝ) ∧
      ∀ u ∈ F, (G.degree u : ℝ) ≤ (1 + endZeta) * d)
    (hk : 500 ≤ k) (hlo : 0.999 ≤ nV V / (56 * (4 : ℝ)^k)) (hhi : nV V / (56 * (4 : ℝ)^k) ≤ 1.001) :
    EndData G rel B.blocks.card k :=
  B.end_contract_data k hd hτ hvol hdev hcov hlarge (end_large_power hk) (end_order_of_midpoint_ratio hlo hhi)

end E713.Cluster
