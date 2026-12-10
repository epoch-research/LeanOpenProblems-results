import Submission.Lower.Generic.Union

/-!
# Edge-pair coordinates of a union of rooted copies

An ordered host edge has one `false` vertex and one `true` vertex. Forgetting
these two constant part labels leaves an injective tuple in the `2*b`
polynomial variables, exactly as required by interpolation.
-/

noncomputable section

namespace Submission.Lower.Generic

open Erdos571.Rooted

variable (F : Graph) {K : Type*}

abbrev HostVertex := Bool × (Fin F.b → K)

/-- The `2*b` scalar coordinates of a part-oriented host edge. -/
def edgeTuple (e : HostVertex F (K := K) × HostVertex F (K := K)) : EndpointCoord F → K :=
  fun j => if j.1 then e.2.2 j.2 else e.1.2 j.2

@[simp] theorem edgeTuple_false (e : HostVertex F (K := K) × HostVertex F (K := K))
    (j : Fin F.b) : edgeTuple F e (false, j) = e.1.2 j := rfl

@[simp] theorem edgeTuple_true (e : HostVertex F (K := K) × HostVertex F (K := K))
    (j : Fin F.b) : edgeTuple F e (true, j) = e.2.2 j := rfl

/-- The part labels can be recovered because the endpoints are oriented. -/
theorem edgeTuple_inj {e f : HostVertex F (K := K) × HostVertex F (K := K)}
    (he : e.1.1 = false ∧ e.2.1 = true) (hf : f.1.1 = false ∧ f.2.1 = true)
    (h : edgeTuple F e = edgeTuple F f) : e = f := by
  apply Prod.ext
  · apply Prod.ext (he.1.trans hf.1.symm)
    funext j
    exact congrFun h (false, j)
  · apply Prod.ext (he.2.trans hf.2.symm)
    funext j
    exact congrFun h (true, j)

@[simp] theorem edgeTuple_copyEdge (c : F.Bicoloring)
    (f : F.Vertex → HostVertex F (K := K)) (e : F.Edge) (j : EndpointCoord F) :
    edgeTuple F (copyEdge F c f e) j = (f (endpoint F c e j.1)).2 j.2 := by
  rcases j with ⟨s, j⟩
  cases s <;> rfl

/-- Every edge in the union really has the claimed fixed endpoint parts. -/
theorem edgeUnion_parts {I : Type*} (c : F.Bicoloring) (root : RootCoord F → K)
    (x : I → NonrootCoord F → K) (t : Finset I)
    (e : edgeUnion F c (fun i => hostVertex F c root (x i)) t) :
    e.val.1.1 = false ∧ e.val.2.1 = true := by
  obtain ⟨i, _, f, hf⟩ := (mem_edgeUnion F c _ t e.val).mp e.property
  rw [← hf]
  exact ⟨side_endpoint F c f false, side_endpoint F c f true⟩

end Submission.Lower.Generic
