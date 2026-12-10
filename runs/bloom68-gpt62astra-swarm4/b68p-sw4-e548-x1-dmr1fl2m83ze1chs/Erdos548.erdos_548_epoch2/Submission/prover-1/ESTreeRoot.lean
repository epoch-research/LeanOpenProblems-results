import Submission.ESTreeLeaf

/-!
# Uniform bound for the rooted potential

The exponent at a vertex counts its children when the tree is rooted at `r`.
Forgetting a leaf other than `r` removes one child at its parent. The second
identity in `Laws` then bounds the larger rooted sum by the smaller one, after
multiplication by `D`. The first identity gives the singleton bound.
-/

namespace Erdos548.ES.TreeAux

open SimpleGraph
open scoped Classical BigOperators
noncomputable section

variable {V W R : Type} [Fintype V] [Fintype W] [CommSemiring R]

/-- A fixed choice of degree, independent of how the neighbour finsets are enumerated. -/
def deg (T : SimpleGraph V) (v : V) : ℕ := T.degree v

lemma degree_canon (T : SimpleGraph V) (v : V) (i : Fintype (T.neighborSet v)) :
    @SimpleGraph.degree V T v i = deg T v := by
  unfold deg
  congr 1
  exact Subsingleton.elim _ _

def extra (p v : V) : ℕ := if v = p then 1 else 0

/-- Exponents in a rooted tree monomial. -/
def rootExp (T : SimpleGraph V) (r v : V) : ℕ :=
  if v = r then deg T v else deg T v - 1

/-- Monomial of a map for a given vector of exponents. -/
def mon (e : V → ℕ) (X C : W → R) (f : V → W) : R := ∏ v, X (f v) * C (f v) ^ e v

/-- Rooted homomorphism sum. -/
def rooted (T : SimpleGraph V) (G : SimpleGraph W) (X C : W → R) (r : V) : R :=
  part T G (fun v a => X a * C a ^ rootExp T r v)

lemma rooted_sum (T : SimpleGraph V) (G : SimpleGraph W) (X C : W → R) (r : V) :
    rooted T G X C r = ∑ f : T →g G, mon (rootExp T r) X C f := rfl

omit [Fintype W] in
/-- Increasing one exponent multiplies a monomial by one factor at that vertex. -/
lemma mon_extra (p : V) (e' e : V → ℕ) (he : ∀ v, e' v = e v + extra p v)
    (X C : W → R) (f : V → W) : mon e' X C f = mon e X C f * C (f p) := by
  calc
    _ = ∏ v, (X (f v) * C (f v) ^ e v) * (if v = p then C (f v) else 1) := by
      apply Finset.prod_congr rfl
      intro v _
      rw [he v]
      by_cases hv : v = p <;> simp [extra, hv, pow_succ, mul_assoc]
    _ = _ := by rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']; rfl

variable {T : SimpleGraph V} {z : V} {p : away z}

lemma Parent.rootExp_del (hp : Parent T z p) (hS : (del T z).IsTree) (r v : away z) :
    rootExp T r.val v.val = rootExp (del T z) r v + extra p v := by
  by_cases hv : v = p
  · subst v
    have hd : deg T p.val = deg (del T z) p + 1 := by
      simpa only [degree_canon] using hp.degree_at
    by_cases hr : p = r
    · subst r; simp [rootExp, hd, extra]
    · have : Nontrivial (away z) := ⟨⟨p, r, hr⟩⟩
      have hpos : 0 < deg (del T z) p := by
        simpa only [degree_canon] using hS.connected.preconnected.degree_pos_of_nontrivial p
      simp [rootExp, hr, hd, Subtype.val_inj, extra, Nat.sub_one_add_one_eq_of_pos hpos]
  · have hd : deg T v.val = deg (del T z) v := by
      simpa only [degree_canon] using hp.degree_off v hv
    simp [rootExp, hd, hv, Subtype.val_inj, extra]

lemma rooted_leaf (G : SimpleGraph W) (X C : W → R) (hp : Parent T z p) (hz : T.degree z = 1)
    (hS : (del T z).IsTree) (r : away z) :
    rooted T G X C r.val = ∑ f : del T z →g G,
      mon (rootExp (del T z) r) X C f * C (f p) * N G X (f p) := by
  rw [rooted, part_leaf G hp]
  have hzr : z ≠ r.val := (show r.val ≠ z from r.property).symm
  have hz0 : rootExp T r.val z = 0 := by simp [rootExp, deg, hzr, hz]
  simp only [hz0, pow_zero, mul_one]
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  exact mon_extra p (fun v => rootExp T r.val v.val) (rootExp (del T z) r)
    (hp.rootExp_del hS r) X C f

/-- The local identity for absorbing a leaf. -/
lemma mass_identity (G : SimpleGraph W) (X C : W → R) (D : R) (law : Laws G X C D)
    (a : W) (q : R) : D * q = D * (q * C a * N G X a) + q * C a := by
  calc D * q = (C a + D * C a * N G X a) * q := congrArg (· * q) (law.2 a)
       _ = _ := by ring

lemma rooted_drop (G : SimpleGraph W) (X C : W → R) (D : R) (law : Laws G X C D)
    (hp : Parent T z p) (hz : T.degree z = 1) (hS : (del T z).IsTree) (r : away z) :
    LeAdd (D * rooted T G X C r.val) (D * rooted (del T z) G X C r) := by
  rw [rooted_leaf G X C hp hz hS r, rooted_sum]
  refine ⟨∑ f : del T z →g G, mon (rootExp (del T z) r) X C f * C (f p), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun f _ => mass_identity G X C D law (f p) _)

lemma rooted_singleton [Subsingleton V] (T : SimpleGraph V) (G : SimpleGraph W) (X C : W → R)
    (r : V) : rooted T G X C r = ∑ a, X a := by
  rw [rooted, part_singleton T G r]
  simp [rootExp, deg]

lemma leAdd_trans {a b c : R} (hab : LeAdd a b) (hbc : LeAdd b c) : LeAdd a c := by
  obtain ⟨q, rfl⟩ := hab
  obtain ⟨s, rfl⟩ := hbc
  exact ⟨q + s, add_assoc _ _ _⟩

/-- The cost of the rooted potential is uniformly at most one `D`. -/
lemma rooted_bound {V : Type} [Fintype V] (T : SimpleGraph V) (G : SimpleGraph W) (X C : W → R) (D : R)
    (law : Laws G X C D) (hT : T.IsTree) (r : V) : LeAdd (D * rooted T G X C r) D := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [rooted_singleton]
    exact ⟨1, law.1.trans (by ac_rfl)⟩
  · obtain ⟨z, hzr, hz⟩ : ∃ z, z ≠ r ∧ T.degree z = 1 := by
      obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
      by_cases h : u = r
      · exact ⟨v, h ▸ huv.symm, hv⟩
      · exact ⟨u, h, hu⟩
    obtain ⟨p, hp⟩ := exists_parent hz
    let r' : away z := ⟨r, hzr.symm⟩
    have hS := tree_del hT hz
    exact leAdd_trans (rooted_drop G X C D law hp hz hS r')
      (rooted_bound (del T z) G X C D law hS r')
termination_by Fintype.card V
decreasing_by exact Fintype.card_subtype_lt (x := z) (by simp [away])

end
end Erdos548.ES.TreeAux
