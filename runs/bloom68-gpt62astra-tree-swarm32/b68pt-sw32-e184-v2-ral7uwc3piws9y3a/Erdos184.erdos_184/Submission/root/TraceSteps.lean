import Submission.QuotPath

/-! # Fin-indexed simple cluster steps, carrying original crossing edges -/
namespace EG184
open SimpleGraph

structure TraceSteps {V : Type*} {k : ℕ} (c : V → Fin k) {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) where
  len : ℕ
  node : Fin (len + 1) → Fin k
  injective : Function.Injective node
  start : node 0 = c a
  stop : node (Fin.last len) = c b
  x : Fin len → V
  y : Fin len → V
  xNode : ∀ i, c (x i) = node i.castSucc
  yNode : ∀ i, c (y i) = node i.succ
  witness : ∀ i, s(x i, y i) ∈ p.edgeSet

namespace TraceSteps
variable {V : Type*} {k : ℕ} {c : V → Fin k} {G : SimpleGraph V} {a b : V} {p : G.Walk a b}

/-- Number of visited nodes is at most the number of clusters. -/
theorem nodes_le (S : TraceSteps c p) : S.len + 1 ≤ k := by
  simpa using Fintype.card_le_of_injective _ S.injective

/-- Distinct steps use distinct unordered pairs of cluster indices. -/
theorem nodupEdge (S : TraceSteps c p) :
    Function.Injective (fun i : Fin S.len ↦ s(S.node i.castSucc, S.node i.succ)) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, h'⟩
  · exact Fin.castSucc_injective _ (S.injective h)
  · have h₁ := congrArg Fin.val (S.injective h)
    have h₂ := congrArg Fin.val (S.injective h')
    simp at h₁ h₂
    omega

/-- Extract `TraceSteps` for any walk (including a nil walk or equal endpoint clusters). -/
noncomputable def ofWalk (c : V → Fin k) (p : G.Walk a b) : TraceSteps c p := by
  let q := clusterPath p c
  choose x y hM hX hY using clusterPath_step p c
  refine {len := q.val.length, node := fun i => q.val.getVert i,
          injective := ?_, start := ?_, stop := ?_, x := x, y := y,
          xNode := hX, yNode := hY, witness := hM}
  · intro i j h
    exact Fin.ext <| q.property.getVert_injOn (by show i.val ≤ _; omega) (by show j.val ≤ _; omega) h
  · simp
  · simp

end TraceSteps
end EG184
