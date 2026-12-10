import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCoreBasic

/-!
# An exact group from a finite Hamming-gap approximate group

The carrier need not be closed under multiplication. Products are chosen within
`5a`, then passed to the `8a`-closeness quotient. This file proves, rather than
assumes, well-defined multiplication, associativity, identity, and inverses.
-/

noncomputable section
namespace LatinRepairCore

variable {X : Type*} [Fintype X] [Nonempty X]

/-- Data sufficient to construct an exact finite group. No algebraic structure
on the quotient is included among the assumptions. -/
structure GapSystem (X : Type*) [Fintype X] [Nonempty X] where
  a : ℝ
  a_nonneg : 0 ≤ a
  a_small : a ≤ 1 / 100
  carrier : Set (Equiv.Perm X)
  one_mem : (1 : Equiv.Perm X) ∈ carrier
  inv_mem : ∀ g ∈ carrier, g⁻¹ ∈ carrier
  gap : ∀ g ∈ carrier, ∀ h ∈ carrier,
    ham g h ≤ 8 * a ∨ 1 - 8 * a ≤ ham g h
  rounding : ∀ g ∈ carrier, ∀ h ∈ carrier,
    ∃ k ∈ carrier, ham (g * h) k ≤ 5 * a

namespace GapSystem

variable (S : GapSystem X)

abbrev Rep := S.carrier

lemma close_of_lt {g h : S.Rep} (hgh : ham g.val h.val < 1 - 8 * S.a) :
    ham g.val h.val ≤ 8 * S.a := by
  rcases S.gap g.val g.property h.val h.property with hc | hf
  · exact hc
  · linarith

/-- Closeness is transitive because of the gap, not because metric balls
are transitive in general. -/
def closeSetoid : Setoid S.Rep where
  r g h := ham g.val h.val ≤ 8 * S.a
  iseqv := {
    refl := fun g => by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) S.a_nonneg
    symm := fun h => (ham_comm _ _).trans_le h
    trans := by
      intro g h k hgh hhk
      apply S.close_of_lt
      have ht := ham_triangle g.val h.val k.val
      have ha := S.a_small
      linarith }

/-- The repaired finite type. -/
def K := Quotient S.closeSetoid

instance : Fintype S.K := by
  classical
  unfold K
  exact Quotient.fintype S.closeSetoid

/-- The canonical projection from approximate representatives. -/
def classOf (g : S.Rep) : S.K := Quotient.mk S.closeSetoid g

lemma classOf_eq_iff (g h : S.Rep) : S.classOf g = S.classOf h ↔ ham g.val h.val ≤ 8 * S.a :=
  Quotient.eq

/-- A single rounded product. -/
def round (g h : S.Rep) : S.Rep :=
  ⟨(S.rounding g.val g.property h.val h.property).choose,
    (S.rounding g.val g.property h.val h.property).choose_spec.1⟩

lemma round_dist (g h : S.Rep) : ham (g.val * h.val) (S.round g h).val ≤ 5 * S.a :=
  (S.rounding g.val g.property h.val h.property).choose_spec.2

lemma round_congr {g g' h h' : S.Rep}
    (hg : ham g.val g'.val ≤ 8 * S.a) (hh : ham h.val h'.val ≤ 8 * S.a) :
    ham (S.round g h).val (S.round g' h').val ≤ 8 * S.a := by
  apply S.close_of_lt
  have h1 := ham_triangle (S.round g h).val (g.val * h.val) (S.round g' h').val
  have h2 := ham_triangle (g.val * h.val) (g'.val * h'.val) (S.round g' h').val
  have h3 := ham_mul_le g.val h.val g'.val h'.val
  have h4 := S.round_dist g h
  have h5 := S.round_dist g' h'
  rw [ham_comm (S.round g h).val (g.val * h.val)] at h1
  have ha := S.a_small
  linarith

/-- Quotient multiplication, defined using the proved representative independence. -/
instance : Mul S.K where
  mul := Quotient.map₂ S.round (by
    intro g g' hg h h' hh
    exact S.round_congr hg hh)

@[simp] lemma classOf_mul (g h : S.Rep) : S.classOf g * S.classOf h = S.classOf (S.round g h) := rfl

lemma round_assoc (g h t : S.Rep) :
    ham (S.round (S.round g h) t).val (S.round g (S.round h t)).val ≤ 8 * S.a := by
  apply S.close_of_lt
  have h1 := ham_triangle (S.round (S.round g h) t).val
    ((S.round g h).val * t.val) ((g.val * h.val) * t.val)
  have h2 := ham_triangle (S.round g (S.round h t)).val
    (g.val * (S.round h t).val) (g.val * (h.val * t.val))
  have h3 := ham_triangle (S.round (S.round g h) t).val
    ((g.val * h.val) * t.val) (S.round g (S.round h t)).val
  have d1 := S.round_dist (S.round g h) t
  have d2 := S.round_dist g (S.round h t)
  have d3 := S.round_dist g h
  have d4 := S.round_dist h t
  rw [ham_comm (S.round (S.round g h) t).val ((S.round g h).val * t.val), ham_mul_right,
    ham_comm (S.round g h).val (g.val * h.val)] at h1
  rw [ham_comm (S.round g (S.round h t)).val (g.val * (S.round h t).val), ham_mul_left,
    ham_comm (S.round h t).val (h.val * t.val)] at h2
  rw [mul_assoc] at h1
  rw [mul_assoc, ham_comm (g.val * (h.val * t.val))] at h3
  have ha := S.a_small
  linarith

/-- The representative of the identity class. -/
def oneRep : S.Rep := ⟨1, S.one_mem⟩

/-- Inversion stays in the approximate carrier by hypothesis. -/
def invRep (g : S.Rep) : S.Rep := ⟨g.val⁻¹, S.inv_mem g.val g.property⟩

instance : One S.K := ⟨S.classOf S.oneRep⟩
instance : Inv S.K where
  inv := Quotient.map S.invRep (by
    intro g h hgh
    change ham g.val⁻¹ h.val⁻¹ ≤ 8 * S.a
    change ham g.val h.val ≤ 8 * S.a at hgh
    simpa only [ham_inv] using hgh)

@[simp] lemma classOf_one : S.classOf S.oneRep = (1 : S.K) := rfl
@[simp] lemma classOf_inv (g : S.Rep) : (S.classOf g)⁻¹ = S.classOf (S.invRep g) := rfl

/-- The exact group structure on the closeness quotient. -/
instance group : Group S.K where
  mul_assoc := by
    intro x y z
    induction x using Quotient.inductionOn with | h g =>
      induction y using Quotient.inductionOn with | h h =>
        induction z using Quotient.inductionOn with | h t =>
          exact (S.classOf_eq_iff _ _).2 (S.round_assoc g h t)
  one_mul := by
    intro x
    induction x using Quotient.inductionOn with | h g =>
      apply (S.classOf_eq_iff _ _).2
      have hd := S.round_dist S.oneRep g
      change ham (S.round S.oneRep g).val g.val ≤ 8 * S.a
      have ha := S.a_nonneg
      simpa only [oneRep, one_mul, ham_comm g.val] using
        hd.trans (by linarith : 5 * S.a ≤ 8 * S.a)
  mul_one := by
    intro x
    induction x using Quotient.inductionOn with | h g =>
      apply (S.classOf_eq_iff _ _).2
      have hd := S.round_dist g S.oneRep
      change ham (S.round g S.oneRep).val g.val ≤ 8 * S.a
      have ha := S.a_nonneg
      simpa only [oneRep, mul_one, ham_comm g.val] using
        hd.trans (by linarith : 5 * S.a ≤ 8 * S.a)
  inv_mul_cancel := by
    intro x
    induction x using Quotient.inductionOn with | h g =>
      apply (S.classOf_eq_iff _ _).2
      have hd := S.round_dist (S.invRep g) g
      change ham (S.round (S.invRep g) g).val (1 : Equiv.Perm X) ≤ 8 * S.a
      have ha := S.a_nonneg
      simpa only [invRep, inv_mul_cancel, ham_comm (1 : Equiv.Perm X)] using
        hd.trans (by linarith : 5 * S.a ≤ 8 * S.a)

/-- If an unrounded product is within `1/4` of a representative, the quotient
multiplication agrees exactly with that representative. -/
lemma mul_eq_of_near (g h k : S.Rep) (hk : ham (g.val * h.val) k.val ≤ 1 / 4) :
    S.classOf g * S.classOf h = S.classOf k := by
  rw [classOf_mul, classOf_eq_iff]
  apply S.close_of_lt
  have ht := ham_triangle (S.round g h).val (g.val * h.val) k.val
  rw [ham_comm (S.round g h).val (g.val * h.val)] at ht
  have hd := S.round_dist g h
  have ha := S.a_small
  linarith

end GapSystem
end LatinRepairCore
