import Submission.Contracts

/-! Finite edge lists with a specified two-coloring. A pattern numbers the two
color classes separately; no assumption about connected components is needed. -/
namespace E571.CT
open SimpleGraph Function
noncomputable section

structure Layout (V E : Type) where
  fst : E → V
  snd : E → V
  col : V → Bool
  diff : ∀ e, col (fst e) ≠ col (snd e)
  uniq : Injective fun e ↦ s(fst e, snd e)

namespace Layout
variable {V E W : Type} (D : Layout V E)

def left (e : E) := if D.col (D.fst e) then D.snd e else D.fst e
def right (e : E) := if D.col (D.fst e) then D.fst e else D.snd e

@[simp] theorem col_left (e : E) : D.col (D.left e) = false := by
  have h := D.diff e
  cases h₁ : D.col (D.fst e) <;> cases h₂ : D.col (D.snd e) <;> simp_all [left]
@[simp] theorem col_right (e : E) : D.col (D.right e) = true := by
  have h := D.diff e
  cases h₁ : D.col (D.fst e) <;> cases h₂ : D.col (D.snd e) <;> simp_all [right]

theorem sorted (e : E) : s(D.left e,D.right e) = s(D.fst e,D.snd e) := by
  cases h : D.col (D.fst e) <;> simp only [left,right,h, Bool.false_eq_true, if_false, if_true]
  exact Sym2.eq_swap

theorem sorted_inj : Injective fun e ↦ (D.left e,D.right e) := by
  intro e f h
  apply D.uniq
  change s(D.fst e,D.snd e) = s(D.fst f,D.snd f)
  rw [← D.sorted e, ← D.sorted f, show D.left e = D.left f from congrArg Prod.fst h,
    show D.right e = D.right f from congrArg Prod.snd h]

def graph : SimpleGraph V := fromEdgeSet (Set.range fun e ↦ s(D.fst e,D.snd e))

theorem adjacent (e : E) : D.graph.Adj (D.fst e) (D.snd e) :=
  (fromEdgeSet_adj _).mpr ⟨⟨e,rfl⟩, fun h ↦ D.diff e (congrArg D.col h)⟩

theorem copy {G : SimpleGraph W} (z : V ↪ W) (hz : ∀ e, G.Adj (z (D.fst e)) (z (D.snd e))) :
    D.graph ⊑ G := by
  refine ⟨⟨⟨z, ?_⟩, z.injective⟩⟩
  intro x y h
  obtain ⟨⟨e, he⟩,_⟩ := (fromEdgeSet_adj _).mp h
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  exacts [hz e, (hz e).symm]

theorem bipartite : D.graph.IsBipartite := by
  let c (v : V) : Fin 2 := if D.col v then 1 else 0
  refine ⟨Coloring.mk c ?_⟩
  intro x y h
  obtain ⟨⟨e, he⟩,_⟩ := (fromEdgeSet_adj _).mp h
  have hd := D.diff e
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    cases h₁ : D.col (D.fst e) <;> cases h₂ : D.col (D.snd e) <;> simp_all [c]

variable [Fintype V] [Fintype E]
abbrev Side (b : Bool) := {v : V // D.col v = b}
def names (b : Bool) := Fintype.equivFin (D.Side b)
def number := Fintype.equivFin E

def pat : Pat where
  l := Fintype.card (D.Side false)
  r := Fintype.card (D.Side true)
  e := Fintype.card E
  left i := D.names false ⟨D.left ((number (E := E)).symm i), D.col_left _⟩
  right i := D.names true ⟨D.right ((number (E := E)).symm i), D.col_right _⟩

def decodeFn : D.pat.Vert → V := Sum.elim (fun i ↦ ((D.names false).symm i).val)
  (fun i ↦ ((D.names true).symm i).val)

def side {P : Pat} : P.Vert → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

theorem col_decodeFn (p : D.pat.Vert) : D.col (D.decodeFn p) = side p := by
  cases p with
  | inl i => exact ((D.names false).symm i).property
  | inr i => exact ((D.names true).symm i).property

def decode : D.pat.Vert ≃ V := Equiv.ofBijective D.decodeFn <| by
  constructor
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl ((D.names false).symm.injective (Subtype.ext h))
    · have he := congrArg D.col h; simp only [D.col_decodeFn, side, Sum.elim_inl, Sum.elim_inr] at he
      cases he
    · have he := congrArg D.col h; simp only [D.col_decodeFn, side, Sum.elim_inl, Sum.elim_inr] at he
      cases he
    · exact congrArg Sum.inr ((D.names true).symm.injective (Subtype.ext h))
  · intro v
    cases h : D.col v with
    | false => exact ⟨.inl (D.names false ⟨v,h⟩), congrArg Subtype.val ((D.names false).symm_apply_apply _)⟩
    | true => exact ⟨.inr (D.names true ⟨v,h⟩), congrArg Subtype.val ((D.names true).symm_apply_apply _)⟩

@[simp] theorem col_decode (p : D.pat.Vert) : D.col (D.decode p) = side p := D.col_decodeFn p
@[simp] theorem side_encode (v : V) : side (D.decode.symm v) = D.col v := by
  rw [← D.col_decode, Equiv.apply_symm_apply]

@[simp] theorem decode_left (i : Fin D.pat.e) : D.decode (.inl (D.pat.left i)) =
    D.left ((number (E := E)).symm i) := congrArg Subtype.val ((D.names false).symm_apply_apply _)
@[simp] theorem decode_right (i : Fin D.pat.e) : D.decode (.inr (D.pat.right i)) =
    D.right ((number (E := E)).symm i) := congrArg Subtype.val ((D.names true).symm_apply_apply _)

theorem pat_simple : Injective fun i ↦ (D.pat.left i, D.pat.right i) := by
  intro i j h
  apply (number (E := E)).symm.injective
  apply D.sorted_inj
  apply Prod.ext
  · simpa using congrArg (fun k ↦ D.decode (.inl k)) (congrArg Prod.fst h)
  · simpa using congrArg (fun k ↦ D.decode (.inr k)) (congrArg Prod.snd h)

theorem fits {G : SimpleGraph W} {c : W → Bool} (z : V ↪ W)
    (hz : ∀ e, G.Adj (z (D.fst e)) (z (D.snd e))) (b : Bool)
    (hc : ∀ v, c (z v) = (b ^^ D.col v)) : Fits D.pat G c := by
  refine ⟨D.decode.toEmbedding.trans z, ?_, b, ?_, ?_⟩
  · intro i
    change G.Adj (z (D.decode _)) (z (D.decode _))
    rw [D.decode_left, D.decode_right]
    let e := (number (E := E)).symm i
    change G.Adj (z (D.left e)) (z (D.right e))
    cases h : D.col (D.fst e) <;> simp only [left,right,h, Bool.false_eq_true, if_false, if_true]
    exacts [hz e, (hz e).symm]
  · intro i; simpa [side] using hc (D.decode (.inl i))
  · intro i; change c (z (D.decode (.inr i))) = !b
    simpa only [col_decode, side, Sum.elim_inr, Bool.xor_true] using hc (D.decode (.inr i))

end Layout
end
end E571.CT
