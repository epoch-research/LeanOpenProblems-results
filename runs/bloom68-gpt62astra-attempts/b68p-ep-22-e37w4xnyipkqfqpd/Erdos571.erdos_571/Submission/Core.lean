import FormalConjecturesUtil

/-! Finite, oriented descriptions of bipartite forbidden graphs. -/
namespace E571
open Function SimpleGraph

structure Shape where
  V : Type
  E : Type
  fv : Fintype V
  fe : Fintype E
  side : V → Bool
  src : E → V
  dst : E → V
  src_side : ∀ i, side (src i) = false
  dst_side : ∀ i, side (dst i) = true
  pair_inj : Injective (fun i => (src i, dst i))
attribute [instance] Shape.fv Shape.fe
attribute [simp] Shape.src_side Shape.dst_side

namespace Shape
variable (P : Shape)

def graph : SimpleGraph P.V where
  Adj x y := ∃ e : P.E, (P.src e = x ∧ P.dst e = y) ∨ (P.src e = y ∧ P.dst e = x)
  symm := ⟨by rintro x y ⟨e, he⟩; exact ⟨e, he.symm⟩⟩
  loopless := ⟨by
    intro x
    rintro ⟨e, he | he⟩ <;> rcases he with ⟨hs, hd⟩ <;>
      have := congrArg P.side (hs.trans hd.symm) <;> simp at this⟩

/-- A copy whose two parts map to the specified parts, up to a global swap. -/
def Fits {W : Type} (G : SimpleGraph W) (color : W → Bool) : Prop :=
  ∃ (f : P.V → W) (s : Bool), Injective f ∧
    (∀ v, color (f v) = (if P.side v then !s else s)) ∧
    ∀ e, G.Adj (f (P.src e)) (f (P.dst e))

noncomputable def edges {W : Type} [Fintype W] (G : SimpleGraph W) : ℕ := by
  classical exact G.edgeFinset.card

/-- Uniform estimate against part-respecting containment in bipartite hosts. -/
def Upper (x : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : W → Bool),
    (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) → ¬ P.Fits G c →
    (edges G : ℝ) ≤ C * (Fintype.card W : ℝ) ^ (1+x)

end Shape

export Shape (edges)

/-- A rooted template. The roots induce the empty graph. -/
structure Rooted extends Shape where
  roots : Finset V
  root_indep : ∀ e, src e ∉ roots ∨ dst e ∉ roots


namespace Rooted
abbrev R (P : Rooted) := {v : P.V // v ∈ P.roots}
abbrev U (P : Rooted) := {v : P.V // v ∉ P.roots}
noncomputable def a (P : Rooted) : ℕ := Nat.card P.U
def b (P : Rooted) : ℕ := Fintype.card P.E
abbrev PV (P : Rooted) (t : ℕ) := P.R ⊕ Fin t × P.U
noncomputable def place (P : Rooted) {t : ℕ} (i : Fin t) (v : P.V) : P.PV t := by
  classical exact if h : v ∈ P.roots then Sum.inl ⟨v,h⟩ else Sum.inr (i,⟨v,h⟩)
def forget (P : Rooted) {t : ℕ} : P.PV t → P.V
  | .inl r => r.val
  | .inr p => p.2.val
@[simp] theorem forget_place (P : Rooted) {t} (i : Fin t) (v : P.V) :
    P.forget (P.place i v) = v := by classical simp [place]; split <;> rfl

theorem place_eq_index (P : Rooted) {t} {i j : Fin t} {v : P.V} (hv : v ∉ P.roots)
    (h : P.place i v = P.place j v) : i = j := by
  classical simpa [place, hv] using h

/-- Petals with corresponding roots identified and all other vertices private. -/
noncomputable def power (P : Rooted) (t : ℕ) : Shape := by
  classical
  refine { V := P.PV t, E := Fin t × P.E, fv := inferInstance, fe := inferInstance,
           side := fun v => P.side (P.forget v),
           src := fun e => P.place e.1 (P.src e.2), dst := fun e => P.place e.1 (P.dst e.2),
           src_side := ?_, dst_side := ?_, pair_inj := ?_ }
  · simp
  · simp
  · rintro ⟨i,e⟩ ⟨j,f⟩ he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change P.place i (P.src e) = P.place j (P.src f) at h1
    change P.place i (P.dst e) = P.place j (P.dst f) at h2
    have ef : e = f := P.pair_inj (Prod.ext (by simpa using congrArg P.forget h1)
      (by simpa using congrArg P.forget h2))
    subst f
    rcases P.root_indep e with g|g
    · rw [P.place_eq_index g h1]
    · rw [P.place_eq_index g h2]

end Rooted

/-- Positions including both ends on a chain with `m` private intermediate vertices. -/
def chain {m : ℕ} {X : Type} (x y : X) (interior : Fin m → X) (i : Fin (m+2)) : X :=
  Fin.cases x (Fin.lastCases y interior) i

abbrev SV (H : Shape) (m : ℕ) := Bool ⊕ H.V ⊕ H.E × Fin m

def vertexAt {H : Shape} {m : ℕ} (e : H.E) : Fin (m+2) → SV H m :=
  chain (Sum.inr (.inl (H.src e))) (Sum.inr (.inl (H.dst e)))
    (fun i => Sum.inr (.inr (e,i)))

/-- The two hubs, old vertices and interiors of all edge chains occur injectively. -/
def Routed (H : Shape) (m : ℕ) {W : Type} (G : SimpleGraph W) : Prop :=
  ∃ f : SV H m ↪ W,
    (∀ v : H.V, G.Adj (f (.inl (H.side v))) (f (.inr (.inl v)))) ∧
    ∀ (e : H.E) (i : Fin (m+1)), G.Adj (f (vertexAt e i.castSucc)) (f (vertexAt e i.succ))

end E571
