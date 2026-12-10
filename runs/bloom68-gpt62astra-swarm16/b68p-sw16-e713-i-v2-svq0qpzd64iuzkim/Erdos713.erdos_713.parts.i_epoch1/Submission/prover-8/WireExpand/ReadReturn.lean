import Submission.WireExpand.Base
import Submission.WireReroute

/-! # Reading a decorated return as a skeleton

The omitted dart `e` is not prepended to the return word. Its source is the *last*
boundary of the return, although it is the *first* boundary in `SafeReturn.states`.
-/

namespace Erdos713.WireExpand

open WireConflict

variable {V D P S : Type*} {G : Net V D} {vertex : V → Finset P} {foot block : D → Finset P}
    {k : ℕ} {e : D}

private theorem connect_of_chain {a z : V} {w : List D} (h : G.Chain a w z) :
    a :: w.map G.dst = w.map G.src ++ [z] := by
  induction w generalizing a with
  | nil => exact congrArg (fun v => [v]) h
  | cons d w ih =>
    change a :: G.dst d :: w.map G.dst = G.src d :: (w.map G.src ++ [z])
    exact congr (congrArg List.cons h.1.symm) (ih h.2)

/-- Keep the actual f255 dart word and its orientation, including when its length is zero. -/
def Skeleton.ofSafeReturn (r : Net.SafeReturn (G := G) vertex foot block k e) :
    Skeleton G.src G.dst vertex foot (G.dst e) (G.src e) k (block e) := by
  have link := connect_of_chain r.path.property
  refine {
    word := r.path.1.1
    length_eq := r.path.1.2
    connect := link
    apart := ?_
    foot_apart := r.interiors
    cross := ?_
    safeFoot := r.unblockFoot
    safeState := ?_ }
  · rw [link]
    -- Move `[G.src e]` from the front to the back, using symmetry, not reversal of the word.
    apply (List.pairwise_append_comm (R := fun x y => Disjoint (vertex x) (vertex y))
      (fun h => h.symm)).mpr
    change ((e :: r.path.1.1).map G.src).Pairwise (fun x y => Disjoint (vertex x) (vertex y))
    exact List.pairwise_map.mpr (List.pairwise_map.mp r.states)
  · intro d hd x hx
    rw [link] at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact r.separate d hd b (.tail _ hb)
    · obtain rfl := List.mem_singleton.mp hx
      exact r.separate d hd e (.head _)
  · intro x hx
    rw [← List.map_tail] at hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact r.unblockState d hd

/-- Read a literal safe return, from the omitted dart's target to its source. -/
theorem readReturn (r : Net.SafeReturn (G := G) vertex foot block k e) :
    Nonempty (Skeleton G.src G.dst vertex foot (G.dst e) (G.src e) k (block e)) :=
  ⟨Skeleton.ofSafeReturn r⟩

/-- Map the boundary states, leaving every decorated dart and its footprint in place.
The map need not be injective: the assertions are about ordinary labels. -/
def Skeleton.mapStates {src dst : D → V} {a z : V} {avoid : Finset P}
    (sk : Skeleton src dst vertex foot a z k avoid)
    (φ : V → S) (lab : S → Finset P) (hφ : ∀ v, lab (φ v) = vertex v) :
    Skeleton (φ ∘ src) (φ ∘ dst) lab foot (φ a) (φ z) k avoid := by
  have bounds : φ a :: sk.word.map (φ ∘ dst) = (a :: sk.word.map dst).map φ := by
    simp only [List.map_cons, List.map_map]
  refine {
    word := sk.word
    length_eq := sk.length_eq
    connect := ?_
    apart := ?_
    foot_apart := sk.foot_apart
    cross := ?_
    safeFoot := sk.safeFoot
    safeState := ?_ }
  · simpa only [List.map_cons, List.map_append, List.map_nil, List.map_map] using
      congrArg (List.map φ) sk.connect
  · rw [bounds, List.pairwise_map]
    simpa only [hφ] using sk.apart
  · intro d hd x hx
    rw [bounds] at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact hφ v ▸ sk.cross d hd v hv
  · intro x hx
    have hx' : x ∈ (sk.word.map src).tail.map φ := by
      simpa only [List.map_tail, List.map_map] using hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx'
    exact hφ v ▸ sk.safeState v hv

/-- Read a return on net vertices as a skeleton on true states, with the same dart word. -/
theorem readReturn_map (r : Net.SafeReturn (G := G) vertex foot block k e)
    (φ : V → S) (lab : S → Finset P) (hφ : ∀ v, lab (φ v) = vertex v) :
    Nonempty (Skeleton (φ ∘ G.src) (φ ∘ G.dst) lab foot (φ (G.dst e)) (φ (G.src e)) k (block e)) :=
  ⟨(Skeleton.ofSafeReturn r).mapStates φ lab hφ⟩

end Erdos713.WireExpand
