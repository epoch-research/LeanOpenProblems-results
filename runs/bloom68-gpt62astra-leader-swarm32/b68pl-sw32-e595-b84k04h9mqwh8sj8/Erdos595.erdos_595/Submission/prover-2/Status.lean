import Submission.Core
import Submission.StatusTest
import Submission.StatusGraph

/-! # The status-branch reduction

The generic trace registry supplies a coordinate order for the branch graph.
Its possible test requests are exactly a label and a triangle-free set of its
neighbors. Trace values are `none` on nonedges and record the edge color on edges. -/

namespace E595
universe u

private structure Request {L : Type u} (B : SimpleGraph L) where
  d : L
  leaves : E595Status.Center B
  near : ∀ l ∈ leaves.val, B.Adj d l

/-- A safe coloring of a certain tetrahedron-free graph would provide a local
blocked-colors relation on the given graph `B`. -/
theorem status_exists {L : Type u} (B : SimpleGraph L) [Nonempty L] :
    ∃ (V : Type u) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ c : V → V → ℕ, SymmColor c → Safe G c →
        ∃ R : L → L → Set ℕ, SymmColor R ∧
          ∀ d S, Wild B S → (∀ l ∈ S, B.Adj d l) →
            ∃ f : L → ℕ, (∀ l ∈ S, f l ∉ R d l) ∧
              ∀ l ∈ S, ∀ k ∈ S, f l = f k → f l ∈ R l k := by
  classical
  let Z := Request B
  obtain ⟨J, oJ, wfJ, hreg⟩ := E595Trace.extract L ℕ Z Request.d (fun z ↦ z.leaves.val)
  let _ : LinearOrder J := oJ
  let _ : WellFoundedLT J := wfJ
  let V := J → E595Status.Letter B
  let G := E595Status.graph J B
  refine ⟨V, G, E595Status.graph_free J B, ?_⟩
  intro c _hc hs
  let t (x y : V) : Option ℕ := if G.Adj x y then some (c x y) else none
  have spec {x y : V} {n : ℕ} : t x y = some n ↔ G.Adj x y ∧ c x y = n := by
    by_cases h : G.Adj x y <;> simp [t, h]
  have safe : ∀ w x y n, t w x = some n → t w y = some n → t x y ≠ some n := by
    intro w x y n hwx hwy hxy
    obtain ⟨hwx, h₁⟩ := spec.mp hwx
    obtain ⟨hwy, h₂⟩ := spec.mp hwy
    obtain ⟨hxy, h₃⟩ := spec.mp hxy
    exact hs w x y hwx hwy hxy (h₁.trans h₂.symm) (h₂.trans h₃.symm)
  let ctr (z : Z) := E595Status.centerSlot z.d z.leaves
  obtain ⟨R, sym, hgood⟩ := hreg (E595Status.Slot B) V (E595Status.pointSlot B)
    ctr E595Status.row t safe (by
      intro x y i z hpr hx hy l hl
      refine ⟨_, spec.mpr ⟨?_, rfl⟩⟩
      exact E595Status.row_adj i z.leaves hx hy hpr (z.near l hl) hl)
  refine ⟨R, sym, ?_⟩
  intro d S hS hN
  let z : Z := ⟨d, ⟨S, E595Status.isTF_of_cliqueFreeOn B S hS.1⟩, hN⟩
  exact hgood z

end E595
