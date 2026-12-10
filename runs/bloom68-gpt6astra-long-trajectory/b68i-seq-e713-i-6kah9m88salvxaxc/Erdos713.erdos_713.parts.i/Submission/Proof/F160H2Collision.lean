import Submission.Proof.F160Data

/-! Generic actual-H2 point-collision API adapted from R126; the 21 certificates are independently
reconstructed. The new h is not a point of this H2 and never enters a closure. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
open Finite713
namespace F160

structure ClosureWitness where
  p : Fin 7
  q : Fin 7
  r : Fin 7
  s : Fin 7
  l : Fin 8
  m : Fin 8
  n : Fin 8
  o : Fin 8
  u : Fin 7
  v : Fin 7
  w : Fin 7
  z : Fin 7
  deriving DecidableEq

def ClosureWitness.Valid (c : ClosureWitness) : Prop :=
  Distinct4 c.p c.q c.r c.s ∧ c.l ≠ c.m ∧ c.n ≠ c.o ∧
  Inc c.r c.l ∧ Inc c.u c.l ∧ Inc c.r c.m ∧ Inc c.v c.m ∧
  Inc c.s c.n ∧ Inc c.w c.n ∧ Inc c.s c.o ∧ Inc c.z c.o ∧
  (c.u = c.p ∨ c.u = c.q) ∧ (c.v = c.p ∨ c.v = c.q) ∧
  (c.w = c.p ∨ c.w = c.q ∨ c.w = c.r) ∧
  (c.z = c.p ∨ c.z = c.q ∨ c.z = c.r)

instance (c : ClosureWitness) : Decidable c.Valid := by unfold ClosureWitness.Valid; infer_instance

def closure : Fin 21 → ClosureWitness :=
  ![⟨0, 1, 2, 3, 1, 2, 0, 5, 0, 1, 0, 2⟩, ⟨0, 2, 1, 3, 0, 2, 0, 5, 0, 2, 0, 2⟩, ⟨0, 3, 2, 1, 1, 5, 0, 2, 0, 3, 0, 2⟩, ⟨0, 4, 1, 2, 0, 4, 1, 2, 0, 4, 0, 1⟩, ⟨0, 5, 1, 2, 0, 2, 1, 2, 0, 5, 0, 1⟩, ⟨0, 6, 1, 2, 0, 4, 1, 2, 0, 6, 0, 1⟩, ⟨1, 2, 0, 3, 0, 1, 0, 5, 1, 2, 0, 2⟩, ⟨1, 3, 2, 0, 2, 5, 0, 1, 1, 3, 1, 2⟩, ⟨1, 4, 0, 2, 0, 1, 1, 2, 1, 4, 0, 1⟩, ⟨1, 5, 0, 2, 0, 3, 1, 2, 1, 5, 0, 1⟩, ⟨1, 6, 0, 2, 0, 3, 1, 2, 1, 6, 0, 1⟩, ⟨2, 3, 0, 1, 0, 1, 0, 2, 3, 2, 0, 2⟩, ⟨2, 4, 1, 0, 2, 4, 0, 1, 2, 4, 1, 2⟩, ⟨2, 5, 0, 1, 1, 3, 0, 2, 2, 5, 0, 2⟩, ⟨2, 6, 0, 1, 1, 3, 0, 2, 2, 6, 0, 2⟩, ⟨3, 4, 0, 1, 0, 1, 0, 4, 3, 4, 0, 4⟩, ⟨3, 5, 0, 1, 0, 3, 0, 2, 3, 5, 0, 5⟩, ⟨3, 6, 0, 1, 0, 3, 0, 4, 3, 6, 0, 6⟩, ⟨4, 5, 0, 1, 1, 3, 0, 2, 4, 5, 0, 5⟩, ⟨4, 6, 0, 1, 1, 3, 0, 4, 4, 6, 0, 4⟩, ⟨5, 6, 1, 0, 2, 4, 0, 3, 5, 6, 1, 5⟩]

theorem closure_valid : ∀ i, (closure i).Valid := by decide +kernel

theorem closure_covers : ∀ p q : Fin 7, p < q → ∃ i, (closure i).p = p ∧ (closure i).q = q := by decide +kernel

universe u
variable {β : Type u} {G : SimpleGraph β}

/-- C4-free forces a new point into an equality class supported by two
DISTINCT line images. All four edges are actual edges of G. -/
theorem force_point (hG : OppositeDiagonal G) (x : Fin 7 → β) (y : Fin 8 → β)
    (hy : Function.Injective y) (hi : ∀ p l, Inc p l → G.Adj (x p) (y l))
    (a : β) (r : Fin 7) (l m : Fin 8) (hlm : l ≠ m)
    (hrl : Inc r l) (hrm : Inc r m) (hal : G.Adj a (y l)) (ham : G.Adj a (y m)) :
    a = x r :=
  (hG a (y l) (x r) (y m) hal (hi r l hrl).symm (hi r m hrm) ham.symm).resolve_right (hy.ne hlm)

/-- Universal ordinary-target point-collision lemma for the actual H2.
The capacity bound is on the WHOLE point map, not a separate shore bound. -/
theorem original_points_injective (hG : OppositeDiagonal G)
    (x : Fin 7 → β) (y : Fin 8 → β) (hy : Function.Injective y)
    (hi : ∀ p l, Inc p l → G.Adj (x p) (y l)) (hc : Capacity3 x) :
    Function.Injective x := by
  have no_collision (p q : Fin 7) (hpq : p < q) (heq : x p = x q) : False := by
    obtain ⟨i,hp,hq⟩ := closure_covers p q hpq
    let c := closure i
    have he : x c.p = x c.q := by simpa only [c, hp, hq] using heq
    obtain ⟨hd,hlm,hno,hrl,hul,hrm,hvm,hsn,hwn,hso,hzo,hu,hv,hw,hz⟩ := closure_valid i
    have eq2 (a : Fin 7) (ha : a = c.p ∨ a = c.q) : x c.p = x a := by
      rcases ha with h | h
      · rw [h]
      · rw [h]; exact he
    have er : x c.p = x c.r := force_point hG x y hy hi (x c.p) c.r c.l c.m hlm hrl hrm
      (by rw [eq2 c.u hu]; exact hi c.u c.l hul)
      (by rw [eq2 c.v hv]; exact hi c.v c.m hvm)
    have eq3 (a : Fin 7) (ha : a = c.p ∨ a = c.q ∨ a = c.r) : x c.p = x a := by
      rcases ha with h | h | h
      · rw [h]
      · rw [h]; exact he
      · rw [h]; exact er
    have es : x c.p = x c.s := force_point hG x y hy hi (x c.p) c.s c.n c.o hno hsn hso
      (by rw [eq3 c.w hw]; exact hi c.w c.n hwn)
      (by rw [eq3 c.z hz]; exact hi c.z c.o hzo)
    exact hc c.p c.q c.r c.s hd he er es
  intro p q he
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact no_collision p q h he
  · exact no_collision q p h he.symm

end F160
