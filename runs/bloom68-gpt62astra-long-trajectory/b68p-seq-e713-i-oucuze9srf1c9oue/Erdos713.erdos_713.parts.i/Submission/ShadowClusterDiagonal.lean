import Submission.ShadowClusterFibres

/-! Triple-to-quartet reconstruction for majority-only diagonals. It costs
`|P| D`, not the pair-fibre bound `D⁴`, to recover the four corners. -/
namespace Shadow713.Trace.Cluster.Quartet
open Finset Function Pencil
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop}

def diagonals {q : Corner → P} (w : Open I q) := (w.anchor .row, w.anchor .col, w.anchor .symb)

def diagLoss (I : P → L → Prop) (W : Finset (P × P × P)) :=
  univ.filter fun q : Corner → P ↦ ∃ w : Open I q, diagonals w ∈ W

omit [Fintype L] in
theorem diag_cost {D : ℕ} (lin : LinearChart I) (hl : ∀ l, degree (dual I) l ≤ D) (W : Finset (P × P × P)) :
    (diagLoss I W).card ≤ W.card * (Fintype.card P * D) := by
  let s := diagLoss I W
  choose w hm using fun x : ↥s ↦ (mem_filter.mp x.property).2
  let A : Corner := (false,false); let B : Corner := (false,true)
  let C : Corner := (true,false); let E : Corner := (true,true)
  let aux (x : ↥s) := (x.val A,digit (w x) hl A .row)
  refine (charge s W (fun x ↦ diagonals (w x)) hm aux ?_).trans_eq (by simp)
  intro x y hd he
  have hu : (w x).anchor .row = (w y).anchor .row := congrArg Prod.fst hd
  have hv : (w x).anchor .col = (w y).anchor .col := congrArg (fun a : P × P × P ↦ a.2.1) hd
  have hw : (w x).anchor .symb = (w y).anchor .symb := congrArg (fun a : P × P × P ↦ a.2.2) hd
  have ha : x.val A = y.val A := congrArg Prod.fst he
  have hb : x.val B = y.val B := read_step (w x) (w y) lin hl ha hu (congrArg Prod.snd he)
  have hc : x.val C = y.val C := read_meet (w x) (w y) lin (by decide : Axis.col ≠ .symb)
    (read_side (z := A) (w x) (w y) lin ha hv) (read_side (z := B) (w x) (w y) lin hb hw)
  have hd' : x.val E = y.val E := read_meet (w x) (w y) lin (by decide : Axis.row ≠ .col)
    (read_side (z := C) (w x) (w y) lin hc hu) (read_side (z := B) (w x) (w y) lin hb hv)
  funext ⟨r,c⟩; cases r <;> cases c <;> assumption

theorem failure_budget {D : ℕ} (lin : LinearChart I) (hl : ∀ l, degree (dual I) l ≤ D) (hP : Fintype.card P ≤ D^2)
    (E : Finset (P × P)) (W : Finset (P × P × P)) (close : ∀ (q : Corner → P) (w : Open I q),
      (∀ a b, a ≠ b → (pt w a,pt w b) ∉ E) → diagonals w ∉ W → Nonempty (Diagram I q)) :
    failures I ≤ 6*((covered I)ᶜ.card*(Fintype.card P)^2) + 4*(Fintype.card L*(Fintype.card P*D^3)) +
      3*((covered (dual I))ᶜ.card*D^4) + 49*(E.card*D^4) + W.card*(Fintype.card P*D) := by
  refine (failure_budget_except lin hl hP E (diagLoss I W) ?_).trans (Nat.add_le_add_left (diag_cost lin hl W) _)
  exact fun q w hs clean ↦ close q w clean (fun he ↦ hs (mem_filter.mpr ⟨mem_univ _,w,he⟩))

end
end Shadow713.Trace.Cluster.Quartet
