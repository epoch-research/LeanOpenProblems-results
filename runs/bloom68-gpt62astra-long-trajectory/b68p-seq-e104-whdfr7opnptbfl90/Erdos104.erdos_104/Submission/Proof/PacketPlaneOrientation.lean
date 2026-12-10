import Submission.Proof.PacketPlaneFingerprint

/-! # The mixed orientation test, also with a curve decoration
This local statement needs no decoration rank. It can be used by a client
handling the separate no-plane–plane fingerprint. -/
namespace Audit104.PacketPlane
noncomputable section
open ChordDivisor IntermediateField RectangleIncidence Set
open scoped ComplexConjugate
variable {k : Subfield ℂ} [IsAlgClosed k] {P Q : IntermediateField k ℂ}

/-- A nonconstant plane pin cannot become stationary over any one scalar. -/
theorem Pin.plane_varies (a : Pin P) (s : P) (ap : a.Plane) (na : a.Nonconstant) :
    Varies (k := k) s a.p ∨ Varies (k := k) s a.q := by
  by_contra! h
  apply ap; change a.q ∈ acl k {a.p}; rw [CarrierLift.pure_eq_of_mem (a.trans na) h.1]; exact h.2

/-- If either coordinate of a nonconstant physical curve varies on a scalar
fiber, both do. -/
theorem Pin.curve_varies (a : Pin P) (stab : ∀ z∈k, conj z∈k) (na : a.Nonconstant) (c : ¬a.Plane) {s : P}
    (h : Varies (k := k) s a.p ∨ Varies (k := k) s a.q) : Varies (k := k) s a.p ∧ Varies (k := k) s a.q := by
  have eq := CarrierLift.pure_eq_of_mem (a.trans_dual stab na) (not_not.mp c)
  have le {z : P} (m : z∈curveField k s) := acl_le (k := k) (singleton_subset_iff.mpr m)
  have p : a.p∈curveField k a.q := by change a.p ∈ acl k {a.q}; rw [eq]; exact (clock k a.p).2
  exact ⟨fun m ↦ h.elim (· m) (· (le m (not_not.mp c))),fun m ↦ h.elim (· (le m p)) (· m)⟩

theorem opposite_mixed_apart [IsAlgClosed P] [IsAlgClosed Q] (ind : PairFree P Q) (stab : ∀ z∈k, conj z∈k)
    (a : Pin P) (b : Pin Q) (x : Pin P) (y : Pin Q) (na : a.Nonconstant) (nb : b.Nonconstant)
    (nx : x.Nonconstant) (ny : y.Nonconstant) (bp : b.Plane) (xp : x.Plane) (yc : ¬y.Plane) :
    ¬IsSquare (chord a.p a.q b.p b.q / chord x.p x.q y.p y.q) := by
  intro sq
  obtain ⟨j,hm⟩ := exists_match (a.trans na) (b.trans nb)
  obtain ⟨S⟩ := fiber (b.trans nb) ind ((curveField k a.p).val.comp j)
  have Y := y.curve_varies stab ny yc (b.movement stab y bp ny)
  rcases wall_match j S hm (.inr bp) (x.plane_varies a.p xp nx) (.inl Y.1) sq with e|e
  · exact Y.1 (S.fixed_of_eq j e).2.choose
  · exact Y.2 (S.fixed_of_eq j e).2.choose

/-- On the curve side the two positions read independent first clocks.
A plane at the opposite distinguished end is enough to separate the classes. -/
theorem same_mixed_apart [IsAlgClosed P] [IsAlgClosed Q] (ind : PairFree P Q) (stab : ∀ z∈k, conj z∈k)
    (a : Pin P) (b : Pin Q) (x : Pin P) (y : Pin Q) (na : a.Nonconstant) (nb : b.Nonconstant)
    (nx : x.Nonconstant) (ny : y.Nonconstant) (bp : b.Plane) (xc : ¬x.Plane) (ax : Varies (k := k) a.p x.p) :
    ¬IsSquare (chord a.p a.q b.p b.q / chord x.p x.q y.p y.q) := by
  intro sq
  obtain ⟨j,hm⟩ := exists_match (a.trans na) (b.trans nb)
  obtain ⟨S⟩ := fiber (b.trans nb) ind ((curveField k a.p).val.comp j)
  have X := x.curve_varies stab nx xc (.inl ax)
  rcases wall_match j S hm (.inr bp) (.inl ax) (b.movement stab y bp ny) sq with e|e
  · exact X.1 (S.fixed_of_eq j e).1
  · exact X.2 (S.fixed_of_eq j e).1

end
end Audit104.PacketPlane
