import Submission.PathCountingSelection

/-! Collision-free subdivision models and the global orientation of a connected copy. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan

open SimpleGraph

/-- Agreement of two proper boolean colours propagates along any walk. -/
theorem properBoolColor_agree_along_walk {V : Type*} {B : SimpleGraph V}
    {c d : V → Bool} (hc : ProperBoolColor B c) (hd : ProperBoolColor B d)
    {u v : V} (p : B.Walk u v) (hu : c u = d u) : c v = d v := by
  induction p with
  | nil => exact hu
  | @cons u w v huw p ih =>
    apply ih
    have h₁ := hc huw
    have h₂ := hd huw
    cases hcu : c u <;> cases hcw : c w <;>
      cases hdu : d u <;> cases hdw : d w <;> simp_all

/-- Connectedness is exactly what makes the orientation of a copy global.
For disconnected graphs the choices on different components need not agree. -/
theorem properBoolColor_eq_or_complement {V : Type*} {B : SimpleGraph V}
    (hB : B.Connected) {c d : V → Bool} (hc : ProperBoolColor B c)
    (hd : ProperBoolColor B d) :
    (∀ v, d v = c v) ∨ (∀ v, d v = !(c v)) := by
  obtain ⟨u⟩ := hB.nonempty
  by_cases hu : c u = d u
  · left
    intro v
    obtain ⟨p⟩ := hB u v
    exact (properBoolColor_agree_along_walk hc hd p hu).symm
  · right
    have hd' : ProperBoolColor B (fun v => !(d v)) := by
      intro v w hvw heq
      have hh := congrArg Bool.not heq
      simpa using hd hvw (by simpa using hh)
    have hu' : c u = !(d u) := by cases hc : c u <;> cases hd : d u <;> simp_all
    intro v
    obtain ⟨p⟩ := hB u v
    have hh := properBoolColor_agree_along_walk hc hd' p hu'
    cases hc : c v <;> cases hd : d v <;> simp_all

namespace PathCounting

/-- Explicit data for an injective, non-induced copy of the apex subdivision.
Only interiors must be fresh; endpoints are shared according to the old graph. -/
structure SubdivisionModel {V W : Type*} (B : SimpleGraph V) (c : V → Bool)
    (k : ℕ) (S : Set V) (G : SimpleGraph W) where
  apex : Bool → W
  old : V → W
  path : OrientedEdge B c → OrderedPath G k
  apex_injective : Function.Injective apex
  old_injective : Function.Injective old
  old_ne_apex : ∀ v b, old v ≠ apex b
  path_first : ∀ e, (path e).first = old e.val.1
  path_last : ∀ e, (path e).last = old e.val.2
  interior_ne_old : ∀ e i v, (path e).interior i ≠ old v
  interior_ne_apex : ∀ e i b, (path e).interior i ≠ apex b
  interior_injective : Function.Injective
    (fun ei : OrientedEdge B c × Fin (k - 1) => (path ei.1).interior ei.2)
  apex_adj : ∀ v ∈ S, G.Adj (apex (c v)) (old v)

namespace SubdivisionModel

variable {V W : Type*} {B : SimpleGraph V} {c : V → Bool} {k : ℕ} {S : Set V}
    {G : SimpleGraph W}

def vertexMap (M : SubdivisionModel B c k S G) : ApexVertex B c k → W
  | .inl b => M.apex b
  | .inr (.inl v) => M.old v
  | .inr (.inr (e, i)) => (M.path e).interior i

theorem vertexMap_injective (M : SubdivisionModel B c k S G) :
    Function.Injective M.vertexMap := by
  intro x y hh
  rcases x with b | (v | ⟨e, i⟩) <;>
    rcases y with b' | (v' | ⟨e', i'⟩) <;> simp only [vertexMap] at hh
  · exact congrArg Sum.inl (M.apex_injective hh)
  · exact False.elim (M.old_ne_apex v' b hh.symm)
  · exact False.elim (M.interior_ne_apex e' i' b hh.symm)
  · exact False.elim (M.old_ne_apex v b' hh)
  · exact congrArg (fun v => Sum.inr (Sum.inl v)) (M.old_injective hh)
  · exact False.elim (M.interior_ne_old e' i' v hh.symm)
  · exact False.elim (M.interior_ne_apex e i b' hh)
  · exact False.elim (M.interior_ne_old e i v' hh)
  · exact congrArg (fun ei => Sum.inr (Sum.inr ei)) (M.interior_injective hh)

theorem old_internal_adj (M : SubdivisionModel B c k S G) (hk : 1 ≤ k)
    (v : V) (e : OrientedEdge B c) (i : Fin (k - 1))
    (h : (v = e.val.1 ∧ i.val = 0) ∨ (v = e.val.2 ∧ i.val + 1 = k - 1)) :
    G.Adj (M.old v) ((M.path e).interior i) := by
  rcases h with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  · have hfirst := M.path_first e
    rw [← hfirst]
    have hh := (M.path e).adj ⟨0, by omega⟩
    simpa [OrderedPath.first, OrderedPath.interior, hi] using hh
  · have hlast := M.path_last e
    rw [← hlast]
    have hh := ((M.path e).adj ⟨k - 1, by omega⟩).symm
    have he : k - 1 + 1 = k := by omega
    simpa [OrderedPath.last, OrderedPath.interior, Fin.last, hi, he] using hh

theorem internal_adj (M : SubdivisionModel B c k S G)
    (e : OrientedEdge B c) (i j : Fin (k - 1)) (h : i.val + 1 = j.val) :
    G.Adj ((M.path e).interior i) ((M.path e).interior j) := by
  have hh := (M.path e).adj ⟨i.val + 1, by omega⟩
  have he : i.val + 1 + 1 = j.val + 1 := by omega
  simpa [OrderedPath.interior, he] using hh

theorem old_old_adj (M : SubdivisionModel B c k S G) (hc : ProperBoolColor B c)
    (hk : k = 1) {u v : V} (huv : B.Adj u v) : G.Adj (M.old u) (M.old v) := by
  have hcol := hc huv
  have hed (x y : V) (hxy : B.Adj x y) (hx : c x = false) (hy : c y = true) :
      G.Adj (M.old x) (M.old y) := by
    let e : OrientedEdge B c := ⟨(x, y), hxy, hx, hy⟩
    rw [← M.path_first e, ← M.path_last e]
    have hh := (M.path e).adj ⟨0, by omega⟩
    simpa [OrderedPath.first, OrderedPath.last, Fin.last, hk] using hh
  cases hu : c u <;> cases hv : c v
  · exact False.elim (hcol (hu.trans hv.symm))
  · exact hed u v huv hu hv
  · exact (hed v u huv.symm hv hu).symm
  · exact False.elim (hcol (hu.trans hv.symm))

/-- The collision conditions are sufficient for a literal copy of the shared
constructor, for every positive edge length. -/
def toCopy (M : SubdivisionModel B c k S G) (hc : ProperBoolColor B c) (hk : 1 ≤ k) :
    SimpleGraph.Copy (ApexSubdivision B c k S) G where
  toHom := {
    toFun := M.vertexMap
    map_rel' := by
      intro x y hxy
      rcases x with b | (v | ⟨e, i⟩) <;>
        rcases y with b' | (v' | ⟨e', i'⟩) <;>
        simp only [ApexSubdivision, ApexAdj] at hxy <;>
        simp only [vertexMap]
      · exact hxy.2 ▸ M.apex_adj v' hxy.1
      · exact hxy.2 ▸ (M.apex_adj v hxy.1).symm
      · exact M.old_old_adj hc hxy.1 hxy.2
      · exact M.old_internal_adj hk v e' i' hxy
      · exact (M.old_internal_adj hk v' e i hxy).symm
      · rcases hxy with ⟨rfl, hij | hji⟩
        · exact M.internal_adj _ i i' hij
        · exact (M.internal_adj _ i' i hji).symm }
  injective' := M.vertexMap_injective

theorem isContained (M : SubdivisionModel B c k S G) (hc : ProperBoolColor B c)
    (hk : 1 ≤ k) : ApexSubdivision B c k S ⊑ G := ⟨M.toCopy hc hk⟩

end SubdivisionModel
end PathCounting
end Turan
