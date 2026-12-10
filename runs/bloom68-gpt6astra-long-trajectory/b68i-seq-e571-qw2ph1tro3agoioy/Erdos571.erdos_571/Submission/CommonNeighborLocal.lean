import Submission.CommonNeighborTarget
import Submission.CommonNeighborSampling

/-!
# Pointwise common-neighbour pruning in the actual host

The relation used for sampling is the heavy link inside the actual neighbour
set of `v`. The lists are exactly `N(x_i) \ {v}`. The dense-core alternative is
contradicted by the injective target-power embedding proved in `CommonNeighborTarget`.
-/

noncomputable section
open scoped Classical

namespace Erdos571.CommonNeighbor
open Finset SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Common neighbours in the actual host graph. -/
def commonNeighbors (x y : V) : Finset V := G.neighborFinset x ∩ G.neighborFinset y

def codegree (x y : V) : ℕ := (commonNeighbors G x y).card

@[simp] lemma mem_commonNeighbors (x y z : V) :
    z ∈ commonNeighbors G x y ↔ G.Adj x z ∧ G.Adj y z := by simp [commonNeighbors]

lemma codegree_eq_sum (x y : V) :
    codegree G x y = ∑ z : V, if G.Adj x z ∧ G.Adj y z then 1 else 0 := by
  rw [← Finset.card_filter]
  unfold codegree
  congr 1
  ext z
  simp

lemma codegree_comm (x y : V) : codegree G x y = codegree G y x := by
  simp [codegree, commonNeighbors, Finset.inter_comm]

/-- Distinct heavy endpoints, without any change of source. -/
def Heavy (L : ℕ) (x y : V) : Prop := x ≠ y ∧ L ≤ codegree G x y

abbrev Neighbor (v : V) := {x : V // G.Adj v x}

lemma card_neighbor (v : V) : Fintype.card (Neighbor G v) = G.degree v := by
  exact G.card_neighborSet_eq_degree v

/-- Conditional ordinary P2 tail, given its middle vertex. Both neighbours
are sampled independently and uniformly; the event includes their inequality. -/
def localTail (L : ℕ) (v : V) : ℝ :=
  relationDensity (fun x y : Neighbor G v => Heavy G L x.val y.val)

lemma localTail_nonneg (L : ℕ) (v : V) : 0 ≤ localTail G L v := relationDensity_nonneg _

lemma filter_neighbors_erase (x y v : V) :
    ((G.neighborFinset x).erase v).filter (G.Adj y) = (commonNeighbors G x y).erase v := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
    mem_commonNeighbors]
  tauto

namespace LeafCore
variable {A B R : Type*} {m : ℕ}
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable (P : LeafCore A B R m)

/-- The finite bound in power form; `h = (|A|+|B|)t+2`. -/
def pruningBound (t : ℕ) (d K : ℝ) (L : ℕ) : ℝ :=
  (Nat.choose (Fintype.card A) 2 : ℝ) / d +
    (Fintype.card A : ℝ) * (P.threshold t - 1 : ℕ) * K /
      ((L : ℝ) - P.threshold t)

/-- Every distinct role list has a small common heavy link, by the proved
incidence charging bound and the proved actual-power embedding. -/
theorem commonLink_bound (side : V → Bool)
    (hside : ∀ ⦃u w⦄, G.Adj u w → side u ≠ side w)
    (t L : ℕ) (hL : P.threshold t < L) (d K : ℝ)
    (hmax : ∀ w, (G.degree w : ℝ) ≤ K*d) (v : V)
    (hfree : P.OrientedFree G side t (side v))
    (f : A → Neighbor G v) (hf : Function.Injective f) :
    ((commonLink (fun x y : Neighbor G v => Heavy G L x.val y.val) f).card : ℝ) ≤
      (P.threshold t - 1 : ℕ) * (Fintype.card A : ℝ) * K * d /
        ((L : ℝ) - P.threshold t) := by
  classical
  let C := commonLink (fun x y : Neighbor G v => Heavy G L x.val y.val) f
  let x : A → V := fun i => (f i).val
  let Y : Finset V := C.image Subtype.val
  let Z : A → Finset V := fun i => (G.neighborFinset (x i)).erase v
  have hxinj : Function.Injective x := by
    intro i j hij
    exact hf (Subtype.ext hij)
  have hY (y : V) (hy : y ∈ Y) : G.Adj v y ∧ ∀ i, Heavy G L (x i) y := by
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact ⟨y'.property, (Finset.mem_filter.mp hy').2⟩
  have hZ (i : A) (z : V) (hz : z ∈ Z i) : G.Adj (x i) z ∧ z ≠ v := by
    have he := Finset.mem_erase.mp hz
    exact ⟨by simpa using he.2, he.1⟩
  have hdeg : ∀ y ∈ Y, ∀ i, L - 1 ≤ ((Z i).filter (G.Adj y)).card := by
    intro y hy i
    have hcodeg := ((hY y hy).2 i).2
    rw [show Z i = (G.neighborFinset (x i)).erase v from rfl,
      filter_neighbors_erase]
    exact (Nat.sub_le_sub_right hcodeg 1).trans Finset.pred_card_le_card_erase
  have hno : ¬ HasDenseCore G.Adj (P.threshold t) Y Z :=
    P.no_dense_core G side hside v x hxinj (fun i => (f i).property) Y Z
      (fun y hy => (hY y hy).1) (fun y hy i => ((hY y hy).2 i).1.symm) hZ t hfree
  have hc := charge_bound_of_no_core G.Adj (P.threshold_pos t) hL Y Z
    (fun y hy i => by
      convert hdeg y hy i using 1
      congr 2) hno
  have hcard : Y.card = C.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hsum : (∑ i : A, ((Z i).card : ℝ)) ≤ (Fintype.card A : ℝ) * K*d := by
    calc
      _ ≤ ∑ _i : A, K*d := by
        apply Finset.sum_le_sum
        intro i _
        apply le_trans _ (hmax (x i))
        exact_mod_cast ((Finset.card_erase_le).trans_eq (G.card_neighborFinset_eq_degree (x i)))
      _ = _ := by simp [mul_assoc]
  have hgap : 0 < (L : ℝ) - P.threshold t := sub_pos.mpr (by exact_mod_cast hL)
  have hcreal : ((L : ℝ) - P.threshold t) * (C.card : ℝ) ≤
      (P.threshold t - 1 : ℕ) * (∑ i : A, ((Z i).card : ℝ)) := by
    rw [hcard] at hc
    rw [← Nat.cast_sub (Nat.le_of_lt hL)]
    exact_mod_cast hc
  apply (le_div_iff₀ hgap).mpr
  calc
    (C.card : ℝ) * ((L : ℝ) - P.threshold t) ≤
        (P.threshold t - 1 : ℕ) * (∑ i : A, ((Z i).card : ℝ)) := by
      simpa [mul_comm] using hcreal
    _ ≤ (P.threshold t - 1 : ℕ) * ((Fintype.card A : ℝ) * K*d) := by gcongr
    _ = _ := by ring

/-- Pointwise P2 pruning. Only freeness in the orientation of the middle `v`
is used. No positive-tail, copy-count, or main embedding lemma is assumed. -/
theorem localTail_pow_le (side : V → Bool)
    (hside : ∀ ⦃u w⦄, G.Adj u w → side u ≠ side w)
    (t L : ℕ) (hL : P.threshold t < L) {d K : ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (hmin : ∀ w, d ≤ (G.degree w : ℝ)) (hmax : ∀ w, (G.degree w : ℝ) ≤ K*d)
    (v : V) (hfree : P.OrientedFree G side t (side v)) :
    localTail G L v ^ Fintype.card A ≤ P.pruningBound t d K L := by
  classical
  have hk : 0 < G.degree v := by exact_mod_cast (hd.trans_le (hmin v))
  let : Nonempty (Neighbor G v) := Fintype.card_pos_iff.mp (by rw [card_neighbor]; exact hk)
  have hgap : 0 < (L : ℝ) - P.threshold t := sub_pos.mpr (by exact_mod_cast hL)
  let Bnd : ℝ := (P.threshold t - 1 : ℕ) * (Fintype.card A : ℝ) * K*d /
      ((L : ℝ) - P.threshold t)
  have hb : 0 ≤ Bnd := by dsimp [Bnd]; positivity
  have hlocal := density_power_bound (I := A)
    (fun x y : Neighbor G v => Heavy G L x.val y.val) hb
    (P.commonLink_bound G side hside t L hL d K hmax v hfree)
  rw [card_neighbor] at hlocal
  change (G.degree v : ℝ) * localTail G L v ^ Fintype.card A ≤
    Bnd + (Nat.choose (Fintype.card A) 2 : ℝ) at hlocal
  have hn : 0 ≤ localTail G L v ^ Fintype.card A := pow_nonneg (localTail_nonneg G L v) _
  have hlocal' : d * localTail G L v ^ Fintype.card A ≤
      Bnd + (Nat.choose (Fintype.card A) 2 : ℝ) :=
    (mul_le_mul_of_nonneg_right (hmin v) hn).trans hlocal
  have he : P.pruningBound t d K L * d = Bnd + (Nat.choose (Fintype.card A) 2 : ℝ) := by
    dsimp [pruningBound, Bnd]
    field_simp
    ring
  nlinarith [he]

end LeafCore
end Erdos571.CommonNeighbor
