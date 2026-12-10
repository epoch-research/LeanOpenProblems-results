import Submission.Frame
import Submission.E571LowerRootPower

/-! # Finite bipartite templates

An indexed description of edges is useful because each old edge acquires its own new
internal vertices. Endpoints in a `Net` are ordered from color `false` to color `true`.
-/
namespace E571
open SimpleGraph Finset

structure Net (V E : Type) where
  col : V → Bool
  src : E → V
  dst : E → V
  color_src : ∀ e, col (src e) = false
  color_dst : ∀ e, col (dst e) = true
  unique : Function.Injective (fun e => (src e, dst e))

namespace Net
variable {V E : Type} (N : Net V E)

def graph : SimpleGraph V where
  Adj x y := ∃ e, s(N.src e, N.dst e) = s(x,y)
  symm := ⟨fun _ _ ⟨e,h⟩ => ⟨e,h.trans Sym2.eq_swap⟩⟩
  loopless := ⟨by intro v ⟨e,h⟩; have hn := Sym2.eq_iff.mp h
                  rcases hn with ⟨he,hf⟩ | ⟨he,hf⟩ <;>
                    have hh := congrArg N.col (he.trans hf.symm) <;> simp [N.color_src,N.color_dst] at hh⟩

theorem edge_adj (e : E) : N.graph.Adj (N.src e) (N.dst e) := ⟨e,rfl⟩

theorem edge_inj : Function.Injective (fun e => s(N.src e,N.dst e)) := by
  intro a b h
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
  · exact N.unique (Prod.ext h₁ h₂)
  · have := congrArg N.col h₁
    simp [N.color_src,N.color_dst] at this

theorem different {x y : V} (h : N.graph.Adj x y) : N.col x ≠ N.col y := by
  obtain ⟨e,h⟩ := h
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [N.color_src,N.color_dst]

theorem bipartite : N.graph.IsBipartite := by
  refine ⟨⟨(fun v => if N.col v then (1 : Fin 2) else 0), ?_⟩⟩
  intro a b h
  have hh := N.different h
  cases ha : N.col a <;> cases hb : N.col b <;> simp_all

open scoped Classical in
@[simp] theorem edge_count [Fintype V] [Fintype E] : N.graph.edgeFinset.card = Fintype.card E := by
  rw [edgeFinset_card]
  let f (e : E) : N.graph.edgeSet := ⟨s(N.src e,N.dst e), N.edge_adj e⟩
  apply (Fintype.card_of_bijective (f := f) ?_).symm
  refine ⟨fun _ _ h => N.edge_inj (congrArg Subtype.val h), ?_⟩
  rintro ⟨z,hz⟩
  induction z using Sym2.inductionOn with | _ x y =>
    obtain ⟨e,he⟩ := hz
    exact ⟨e,Subtype.ext he⟩

/-- The positions on an edge with `l` private internal vertices. -/
def along {A : Type} {l : ℕ} (x y : A) (mid : Fin l → A) : Fin (l+2) → A :=
  Fin.cases x (Fin.lastCases y mid)

@[simp] theorem along_zero {A : Type} {l : ℕ} (x y : A) (mid : Fin l → A) : along x y mid 0 = x := rfl
@[simp] theorem along_last {A : Type} {l : ℕ} (x y : A) (mid : Fin l → A) :
    along x y mid (Fin.last (l+1)) = y := by
  change along x y mid (Fin.last l).succ = y
  simp only [along, Fin.cases_succ, Fin.lastCases_last]
@[simp] theorem along_mid {A : Type} {l : ℕ} (x y : A) (mid : Fin l → A) (i : Fin l) :
    along x y mid i.castSucc.succ = mid i := by simp [along]

/-- The vertex set of the unrestricted two-anchor subdivision. -/
abbrev SpanV (V E : Type) (l : ℕ) := Bool ⊕ (V ⊕ (E × Fin l))

def point (l : ℕ) (e : E) : Fin (l+2) → SpanV V E l :=
  along (.inr (.inl (N.src e))) (.inr (.inl (N.dst e))) (fun i => .inr (.inr (e,i)))

/-- Give each old edge `l` new internal vertices. Join all old vertices to the anchor
indexed by their old color. -/
def span (l : ℕ) : SimpleGraph (SpanV V E l) := SimpleGraph.fromRel fun x y =>
  (∃ v, x = .inl (N.col v) ∧ y = .inr (.inl v)) ∨
  (∃ (e : E) (i : Fin (l+1)), x = N.point l e i.castSucc ∧ y = N.point l e i.succ)

end Net

/-- A rooted template; every edge has an unrooted endpoint. -/
structure Tile where
  R : Type
  U : Type
  E : Type
  [finR : Fintype R]
  [finU : Fintype U]
  [finE : Fintype E]
  [neR : Nonempty R]
  [neU : Nonempty U]
  net : Net (R ⊕ U) E
  touches : ∀ e, ∃ u, net.src e = .inr u ∨ net.dst e = .inr u
  conn : net.graph.Preconnected
attribute [instance] Tile.finR Tile.finU Tile.finE Tile.neR Tile.neU

end E571
