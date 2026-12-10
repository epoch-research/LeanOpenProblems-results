import Submission.ESTreeRoot

/-!
# The abstract tree recurrence

On removing a leaf `z` with parent `p`, the exponents of the symmetric potential
on the surviving vertices are exactly those of the remaining tree rooted at `p`.
If at least two vertices survive, the local semiring identity therefore expresses
the old symmetric potential of the smaller tree as that of the larger tree plus
a rooted error term. The rooted bound charges at most `D` for this error. If just
one vertex survives, the same leaf formula evaluates to the oriented edge sum.
-/

namespace Erdos548.ES

open SimpleGraph
open scoped BigOperators Classical
noncomputable section

namespace TreeAux

variable {V W R : Type} [Fintype V] [Fintype W] [CommSemiring R]

/-- Exponents of the symmetric potential. -/
def symExp (T : SimpleGraph V) (v : V) : ℕ := deg T v - 1

lemma pot_sum (T : SimpleGraph V) (G : SimpleGraph W) (X C : W → R) (D : R) :
    pot T G X C D = D ^ 2 * ∑ f : T →g G, mon (symExp T) X C f := rfl

variable {T : SimpleGraph V} {z : V} {p : away z}

lemma Parent.symExp_del (hp : Parent T z p) (v : away z) :
    symExp T v.val = rootExp (del T z) p v := by
  by_cases hv : v = p
  · subst v
    have hd : deg T p.val = deg (del T z) p + 1 := by
      simpa only [degree_canon] using hp.degree_at
    simp [symExp, rootExp, hd]
  · have hd : deg T v.val = deg (del T z) v := by
      simpa only [degree_canon] using hp.degree_off v hv
    simp [symExp, rootExp, hv, hd]

lemma pot_leaf (G : SimpleGraph W) (X C : W → R) (D : R) (hp : Parent T z p)
    (hz : T.degree z = 1) :
    pot T G X C D = D ^ 2 * ∑ f : del T z →g G, mon (rootExp (del T z) p) X C f * N G X (f p) := by
  change D ^ 2 * part T G (fun v a => X a * C a ^ symExp T v) = _
  rw [part_leaf G hp]
  have hz0 : symExp T z = 0 := by simp [symExp, deg, hz]
  simp only [hz0, pow_zero, mul_one, hp.symExp_del, mon]

omit [Fintype W] in
lemma mon_root [Nontrivial V] (hT : T.IsTree) (r : V) (X C : W → R) (f : V → W) :
    mon (rootExp T r) X C f = mon (symExp T) X C f * C (f r) := by
  have hpos : 0 < deg T r := by
    simpa only [degree_canon] using hT.connected.preconnected.degree_pos_of_nontrivial r
  apply mon_extra
  intro v
  by_cases h : v = r <;> simp [h, rootExp, symExp, extra, Nat.sub_one_add_one_eq_of_pos hpos]

/-- Exact symmetric recurrence, when the remaining tree has at least two vertices. -/
lemma pot_step [Nontrivial (away z)] (G : SimpleGraph W) (X C : W → R) (D : R)
    (law : Laws G X C D) (hp : Parent T z p) (hz : T.degree z = 1) (hS : (del T z).IsTree) :
    pot (del T z) G X C D = pot T G X C D + D * rooted (del T z) G X C p := by
  rw [pot_sum (del T z), pot_leaf G X C D hp hz, rooted_sum]
  simp only [mon_root hS, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  let q := mon (symExp (del T z)) X C f
  change D ^ 2 * q = D ^ 2 * (q * C (f p) * N G X (f p)) + D * (q * C (f p))
  calc D ^ 2 * q = D * (D * q) := by ring
       _ = D * (D * (q * C (f p) * N G X (f p)) + q * C (f p)) :=
         congrArg (D * ·) (mass_identity G X C D law (f p) q)
       _ = _ := by ring

/-- Two vertices: the image of the surviving vertex determines the neighbour sum. -/
lemma pot_two [Subsingleton (away z)] (G : SimpleGraph W) (X C : W → R) (D : R)
    (hp : Parent T z p) (hz : T.degree z = 1) : pot T G X C D = D ^ 2 * edgePoly G X := by
  rw [pot_leaf G X C D hp hz]
  congr 1
  apply Fintype.sum_equiv (singletonHomEquiv (del T z) G p)
  intro f
  change mon (rootExp (del T z) p) X C f * N G X (f p) = X (f p) * N G X (f p)
  rw [mon, Fintype.prod_subsingleton _ p]
  simp [rootExp, deg]

end TreeAux

open TreeAux

/-- The tree potential plus one `D` for each vertex after the first edge dominates
`D²` times the oriented edge polynomial, in the additive preorder. -/
theorem tree_bound {V W R : Type} [Fintype V] [Fintype W] [CommSemiring R]
    (T : SimpleGraph V) (G : SimpleGraph W) (X C : W → R) (D : R) (law : Laws G X C D)
    (hT : T.IsTree) (hc : 2 ≤ Fintype.card V) :
    LeAdd (D ^ 2 * edgePoly G X) (pot T G X C D + (Fintype.card V - 2) • D) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨z, hz⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hp⟩ := exists_parent hz
  have hS := tree_del hT hz
  by_cases h : Fintype.card V = 2
  · have : Subsingleton (away z) := Fintype.card_le_one_iff_subsingleton.mp (by rw [card_away, h])
    rw [pot_two G X C D hp hz, h]
    exact ⟨0, by simp⟩
  · have hcS : 2 ≤ Fintype.card (away z) := by rw [card_away]; omega
    have : Nontrivial (away z) := Fintype.one_lt_card_iff_nontrivial.mp hcS
    have heq := pot_step G X C D law hp hz hS
    obtain ⟨y, hy⟩ := tree_bound (del T z) G X C D law hS hcS
    obtain ⟨s, hs⟩ := rooted_bound (del T z) G X C D law hS p
    have hk : Fintype.card V - 2 = (Fintype.card (away z) - 2) + 1 := by rw [card_away]; omega
    refine ⟨y + s, ?_⟩
    calc
      pot T G X C D + (Fintype.card V - 2) • D
          = (pot T G X C D + (Fintype.card (away z) - 2) • D) + D := by rw [hk, succ_nsmul, add_assoc]
      _ = (pot T G X C D + (Fintype.card (away z) - 2) • D) + (D * rooted (del T z) G X C p + s) :=
        congrArg _ hs
      _ = (pot T G X C D + D * rooted (del T z) G X C p + (Fintype.card (away z) - 2) • D) + s := by
        ac_rfl
      _ = D ^ 2 * edgePoly G X + (y + s) := by rw [← heq, hy, add_assoc]
termination_by Fintype.card V
decreasing_by exact Fintype.card_subtype_lt (x := z) (by simp [away])

end
end Erdos548.ES
