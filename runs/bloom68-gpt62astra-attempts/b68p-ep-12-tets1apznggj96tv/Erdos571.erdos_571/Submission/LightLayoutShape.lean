import Submission.LightLayoutPacking

/-!
# The bipartite endpoint shape of a packed family

The two vertex sets consist only of core endpoints actually used by the family.
Their union has at most `2D` elements. The edges are indexed by the packed paths
themselves, which give a layout of the entire endpoint shape in the original graph.
-/

namespace E571.LightLayoutAux

open Finset Route Function

variable {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj] {k D : ℕ}

theorem packed_shape {T : Finset (Route W (k+3))} (F : Packed G k T) (hne : T.Nonempty)
    (hdeg : ∀ v, G.degree v ≤ D) : ∃ P : Shape, Fintype.card P.V ≤ 2*D ∧
      T.card = Fintype.card P.E ∧ Nonempty (Layout P k G) := by
  classical
  let X := T.image coreL
  let Y := T.image coreR
  let a (r : ↥T) : X := ⟨coreL r.val, mem_image_of_mem _ r.property⟩
  let b (r : ↥T) : Y := ⟨coreR r.val, mem_image_of_mem _ r.property⟩
  let core : ↥X ⊕ ↥Y → W := Sum.elim Subtype.val Subtype.val
  let P : Shape := {
    V := ↥X ⊕ ↥Y, E := ↥T
    col := Sum.elim (fun _ => false) (fun _ => true)
    src := fun r => .inl (a r), dst := fun r => .inr (b r)
    src_col := fun _ => rfl, dst_col := fun _ => rfl
    simple := fun r s h => Subtype.ext (F.pairs r.property s.property
      (Prod.ext (congrArg core (congrArg Prod.fst h)) (congrArg core (congrArg Prod.snd h)))) }
  have hx (x : X) : F.level x = 1 ∧ G.Adj F.u x := by
    obtain ⟨r, hr, he⟩ := mem_image.mp x.property
    rw [← he, ← (F.caps r hr).1]
    exact ⟨F.levels r hr (0 : Fin (k+2)).succ.castSucc, (F.path r hr).1 0⟩
  have hy (y : Y) : F.level y = k+2 ∧ G.Adj F.v y := by
    obtain ⟨r, hr, he⟩ := mem_image.mp y.property
    rw [← he, ← (F.caps r hr).2]
    exact ⟨F.levels r hr (Fin.last (k+1)).succ.castSucc, ((F.path r hr).1 (Fin.last (k+2))).symm⟩
  have dx : X.card ≤ D := by
    refine (card_le_card (t := G.neighborFinset F.u) ?_).trans (hdeg _)
    intro x h; exact (G.mem_neighborFinset _ _).mpr (hx ⟨x,h⟩).2
  have dy : Y.card ≤ D := by
    refine (card_le_card (t := G.neighborFinset F.v) ?_).trans (hdeg _)
    intro y h; exact (G.mem_neighborFinset _ _).mpr (hy ⟨y,h⟩).2
  refine ⟨P, ?_, (Fintype.card_coe T).symm, ?_⟩
  · change Fintype.card (↥X ⊕ ↥Y) ≤ 2*D
    simp only [Fintype.card_sum, Fintype.card_coe]; omega
  obtain ⟨r₀, hr₀⟩ := hne
  have lu : F.level F.u = 0 := (F.caps r₀ hr₀).1 ▸ F.levels r₀ hr₀ 0
  have lv : F.level F.v = k+3 := (F.caps r₀ hr₀).2 ▸ F.levels r₀ hr₀ (Fin.last _)
  let cap (b : Bool) := if b then F.v else F.u
  let inside (p : ↥T × Fin k) := innerAt p.2 p.1.val
  have capPos (d : Bool) : F.level (cap d) = 0 ∨ F.level (cap d) = k+3 := by
    cases d
    · exact Or.inl lu
    · exact Or.inr lv
  have corePos (w : ↥X ⊕ ↥Y) : F.level (core w) = 1 ∨ F.level (core w) = k+2 := by
    cases w with
    | inl x => exact Or.inl (hx x).1
    | inr y => exact Or.inr (hy y).1
  have innerPos (p : ↥T × Fin k) : F.level (inside p) = p.2.val+2 :=
    F.levels p.1.val p.1.property p.2.castSucc.succ.succ.castSucc
  have hi : Injective inside := by
    rintro ⟨r,i⟩ ⟨s,j⟩ he
    have hpos := (innerPos (r,i)).symm.trans ((congrArg F.level he).trans (innerPos (s,j)))
    obtain rfl : i = j := Fin.ext (Nat.add_right_cancel hpos)
    exact Prod.ext (Subtype.ext (F.inner i r.property s.property he)) rfl
  have hv : Injective core := by
    refine Sum.elim_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective, ?_⟩
    intro x y h
    have he := ((hx x).1).symm.trans ((congrArg F.level h).trans (hy y).1)
    omega
  have hcap : Injective cap := by
    intro b d h
    have he := congrArg F.level h
    cases b <;> cases d <;> first | rfl | (dsimp [cap] at he; omega)
  let f : P.CapV k → W := Sum.elim cap (Sum.elim core inside)
  have hf : Injective f := by
    apply Sum.elim_injective.mpr
    refine ⟨hcap, Sum.elim_injective.mpr ⟨hv, hi, ?_⟩, ?_⟩
    · intro w p h
      have := congrArg F.level h; have := corePos w; have := innerPos p; omega
    · intro d w
      cases w with
      | inl w =>
        intro h; change cap d = core w at h
        have := congrArg F.level h; have := capPos d; have := corePos w; omega
      | inr p =>
        intro h; change cap d = inside p at h
        have := congrArg F.level h; have := capPos d; have := innerPos p; omega
  refine ⟨⟨⟨f, hf⟩, ?_, ?_⟩⟩
  · intro w
    cases w with
    | inl x => exact (hx x).2
    | inr y => exact (hy y).2
  · have step (r : ↥T) (i : Fin (k+2)) : f (P.stepV k r i) = body r.val i := by
      refine Fin.cases rfl (fun b => Fin.lastCases ?_ (fun j => ?_) b) i
      · rw [Shape.stepV, Fin.cases_succ, Fin.lastCases_last]; rfl
      · rw [Shape.stepV, Fin.cases_succ, Fin.lastCases_castSucc]; rfl
    intro r i
    change G.Adj (f _) (f _)
    rw [step, step]
    exact (F.path r.val r.property).1 i.succ.castSucc

end E571.LightLayoutAux
