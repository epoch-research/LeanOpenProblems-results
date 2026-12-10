import Submission.ShadowLiftAPI
import Submission.ShadowMomentPattern

/-! Indexing certificate for the closed card. Packets consist of a block
label (`none`) and its three private spokes (`some j`). -/
namespace Shadow713.Marked
open Function Finset SimpleGraph
noncomputable section

abbrev Header := (Fin 7 × Bool) ⊕ Unit
abbrev Packet := Option (Fin 3)
abbrev Places := Header ⊕ (Fin 7 × Packet)

def rt (i : Fin 7) : Header := .inl (i,false)
def rd (i : Fin 7) : Header := .inl (i,true)
def top : Header := .inr ()

private def br : Fin 15 → Places :=
  ![.inl (rt 0),.inl (rt 1),.inl (rt 2),.inl (rt 3),.inl (rt 4),.inl (rt 5),.inl (rt 6),
    .inr (0,none),.inr (1,none),.inr (2,none),.inr (3,none),.inr (4,none),.inr (5,none),.inr (6,none),.inl top]
private def md : Fin 28 → Places :=
  ![.inr (0,some 0),.inr (0,some 1),.inr (0,some 2),.inr (1,some 0),.inr (1,some 1),.inr (1,some 2),
    .inr (2,some 0),.inr (2,some 1),.inr (2,some 2),.inr (3,some 0),.inr (3,some 1),.inr (3,some 2),
    .inr (4,some 0),.inr (4,some 1),.inr (4,some 2),.inr (5,some 0),.inr (5,some 1),.inr (5,some 2),
    .inr (6,some 0),.inr (6,some 1),.inr (6,some 2),.inl (rd 0),.inl (rd 1),.inl (rd 2),.inl (rd 3),.inl (rd 4),.inl (rd 5),.inl (rd 6)]
private theorem br_inj : Injective br := by decide
private theorem md_inj : Injective md := by decide
private theorem br_md : ∀ i j, br i ≠ md j := by decide

/-- Assemble an ordinary `ClosedLift` and retain the given relation on its
actual closing flag. All seven block centers and the universal center occur. -/
theorem assemble {V : Type*} {G : SimpleGraph V} {R : Finset (V × V)}
    (h : Header → V) (p : Fin 7 → Packet → V) (hi : Injective (Sum.elim h (uncurry p)))
    (hh : ∀ i, G.Adj (h (rt i)) (h (rd i)) ∧ G.Adj (h top) (h (rd i)))
    (hp : ∀ l j, G.Adj (h (rt (rows l j))) (p l (some j)) ∧ G.Adj (p l none) (p l (some j)))
    (hm : (h (rt 6),p 6 none) ∈ R) : ∃ f : ClosedLift G, (f.role 6,f.role 13) ∈ R := by
  let g := Sum.elim h (uncurry p)
  let row (j : Fin 28) : Fin 7 := Fin.ofNat 7 (j.val/3)
  let pos (j : Fin 28) : Fin 3 := Fin.ofNat 3 j.val
  let rad (j : Fin 28) : Fin 7 := Fin.ofNat 7 j.val
  have tab : ∀ j, (let l := row j; let a := pos j; br (closedFst j) = .inl (rt (rows l a)) ∧ br (closedSnd j) = .inr (l,none) ∧ md j = .inr (l,some a)) ∨
    (let i := rad j; br (closedFst j) = .inl (rt i) ∧ br (closedSnd j) = .inl top ∧ md j = .inl (rd i)) := by
    intro j; fin_cases j <;> first | exact Or.inl ⟨rfl,rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl,rfl⟩
  refine ⟨⟨g ∘ br,g ∘ md,hi.comp br_inj,hi.comp md_inj,fun i j ↦ hi.ne (br_md i j),?_⟩,hm⟩
  intro j; rcases tab j with ⟨e₁,e₂,e₃⟩|⟨e₁,e₂,e₃⟩ <;> simp only [comp_apply,e₁,e₂,e₃]
  · exact hp ..
  · exact hh _

end
end Shadow713.Marked
