import Submission.HTRecDefs713
import Submission.HTMaskLift713

/-! A finite palette for pairs of bounded patches. The color remembers the two exact
sizes and the whole padded adjacency matrix. At a bad occurrence, retain the actual
patch vertices as the row and column labels of the mask; their indices transport them
to every edge of a support copy of that color. -/

open Finset SimpleGraph HTTrain713 HTMaskLift713
open scoped Classical

namespace HTRec713

private abbrev Code (C : ℕ) :=
  Fin (C+2) × Fin (C+2) × (Fin (C+1) → Fin (C+1) → Bool)

section Encoding
variable {V : Type*} [Fintype V] {C : ℕ}

private theorem patch_bound {Γ : SimpleGraph V} (hΓ : ∀ x, Γ.degree x ≤ C) (x : V) :
    (patch Γ x).card ≤ C+1 :=
  (card_insert_le x (Γ.neighborFinset x)).trans (Nat.succ_le_succ (hΓ x))

/-- Read the patch enumeration, with the center as padding. -/
private noncomputable def get (Γ : SimpleGraph V) (x : V) (n : ℕ) : ↥(patch Γ x) :=
  if h : n < (patch Γ x).card then (patch Γ x).equivFin.symm ⟨n,h⟩
  else ⟨x, mem_insert_self _ _⟩

private noncomputable def code (G : SimpleGraph V) {Γ : SimpleGraph V}
    (hΓ : ∀ x, Γ.degree x ≤ C) (x y : V) : Code C :=
  (⟨(patch Γ x).card, Nat.lt_succ_of_le (patch_bound hΓ x)⟩,
   ⟨(patch Γ y).card, Nat.lt_succ_of_le (patch_bound hΓ y)⟩,
   fun i j => decide (G.Adj (get Γ x i.val).val (get Γ y j.val).val))

/-- Transport a label by its ordinal in the source patch enumeration. -/
private noncomputable def move (Γ : SimpleGraph V) (x u : V) (i : patch Γ x) : ↥(patch Γ u) :=
  get Γ u ((patch Γ x).equivFin i).val

private theorem move_self (Γ : SimpleGraph V) (x : V) (i : patch Γ x) : move Γ x x i = i := by
  simp [move, get, ((patch Γ x).equivFin i).isLt]

private theorem move_inj (Γ : SimpleGraph V) {x u : V} (hu : (patch Γ x).card ≤ (patch Γ u).card) :
    Function.Injective (fun i : patch Γ x => (move Γ x u i).val) := by
  intro i j e
  have eq : move Γ x u i = move Γ x u j := Subtype.ext e
  have hi := ((patch Γ x).equivFin i).isLt.trans_le hu
  have hj := ((patch Γ x).equivFin j).isLt.trans_le hu
  simp only [move, get, dif_pos hi, dif_pos hj, Equiv.apply_eq_iff_eq] at eq
  exact (patch Γ x).equivFin.injective (Fin.ext (congrArg (fun n : Fin (patch Γ u).card => n.val) eq))

private abbrev mask (G Γ : SimpleGraph V) (x y : V) (i : patch Γ x) (j : patch Γ y) :=
  G.Adj i.val j.val

private theorem code_adj (G : SimpleGraph V) {Γ : SimpleGraph V} (hΓ : ∀ x, Γ.degree x ≤ C)
    {x y u v : V} (e : code G hΓ u v = code G hΓ x y) (i : patch Γ x) (j : patch Γ y) :
    G.Adj (move Γ x u i).val (move Γ y v j).val ↔ mask G Γ x y i j := by
  let a := Fin.castLE (patch_bound hΓ x) ((patch Γ x).equivFin i)
  let b := Fin.castLE (patch_bound hΓ y) ((patch Γ y).equivFin j)
  have bit := congrArg (fun d : Code C => d.2.2 a b) e
  change decide (G.Adj (move Γ x u i).val (move Γ y v j).val) =
    decide (G.Adj (move Γ x x i).val (move Γ y y j).val) at bit
  simpa only [move_self] using decide_eq_decide.mp bit

end Encoding

/-- Each place has a twig neighbor of opposite parity. Roots use the branch `i₀`,
whereas all other places use their parent. Twig edges work in either ordering. -/
private theorem incident {b h : ℕ} (i₀ : Fin h) (q : Place b h) :
    ∃ z : Place b h, left z = !left q ∧ step q z ∧ step z q := by
  let mate : Twig h → Twig h
    | .root => .one i₀
    | .one _ => .root
    | .two i _ => .one i
    | .three i j _ => .two i j
  have next (t : Twig h) : Next t (mate t) ∨ Next (mate t) t := by
    cases t with
    | root => exact .inl (.one i₀)
    | one i => exact .inr (.one i)
    | two i j => exact .inr (.two i j)
    | three i j k => exact .inr (.three i j k)
  obtain ⟨c,t⟩ := q
  exact ⟨(c,mate t), by cases c <;> cases t <;> rfl,
    .inr ⟨rfl,next t⟩, .inr ⟨rfl,(next t).symm⟩⟩

section Support
variable {V : Type*} [Fintype V] {C b h : ℕ} {Γ : SimpleGraph V} {R : V → V → Prop}

/-- Equality of any two emitted patch vertices forces equality of their places. -/
private theorem same_place (T : SupportCopy b h R (Clashes Γ)) {q s : Place b h}
    {i : patch Γ (T.pt q)} {j : patch Γ (T.pt s)} (e : i.val = j.val) : q = s := by
  by_contra ne
  exact T.sep ne (Finset.not_disjoint_iff.mpr ⟨i.val,i.property,e ▸ j.property⟩)

private theorem side_inj (T : SupportCopy b h R (Clashes Γ)) (side : Bool) (x : V)
    (width : ∀ l : {q : Place b h // left q = side}, (patch Γ (T.pt l.val)).card = (patch Γ x).card) :
    Function.Injective (fun z : {q : Place b h // left q = side} × ↥(patch Γ x) =>
      (move Γ x (T.pt z.1.val) z.2).val) := by
  rintro ⟨l,i⟩ ⟨r,j⟩ e
  obtain rfl : l = r := Subtype.ext (same_place T e)
  exact Prod.ext rfl (move_inj Γ (width l).ge e)

/-- A support whose edges all have the source pair's code realizes its entire actual mask. -/
private noncomputable def realize (G : SimpleGraph V) (hΓ : ∀ x, Γ.degree x ≤ C) (x y : V)
    (hh : 0 < h) (T : SupportCopy b h R (Clashes Γ))
    (edges : ∀ (l : Row b h) (r : Col b h), step l.val r.val →
      code G hΓ (T.pt l.val) (T.pt r.val) = code G hΓ x y) :
    MaskCopy (b := b) (h := h) (mask G Γ x y) G := by
  have wl (l : Row b h) : (patch Γ (T.pt l.val)).card = (patch Γ x).card := by
    obtain ⟨z,hz,he,_⟩ := incident ⟨0,hh⟩ l.val
    let r : Col b h := ⟨z, by simpa only [l.property, Bool.not_true] using hz⟩
    exact congrArg (fun d : Code C => d.1.val) (edges l r he)
  have wr (r : Col b h) : (patch Γ (T.pt r.val)).card = (patch Γ y).card := by
    obtain ⟨z,hz,_,he⟩ := incident ⟨0,hh⟩ r.val
    let l : Row b h := ⟨z, by simpa only [r.property, Bool.not_false] using hz⟩
    exact congrArg (fun d : Code C => d.2.1.val) (edges l r he)
  refine {
    lo := fun z => (move Γ x (T.pt z.1.val) z.2).val
    ro := fun z => (move Γ y (T.pt z.1.val) z.2).val
    lo_inj := side_inj T true x wl
    ro_inj := side_inj T false y wr
    disjoint := ?_
    adjacent := fun l r i j hs => (code_adj G hΓ (edges l r hs) i j).mpr }
  rintro ⟨l,i⟩ ⟨r,j⟩ e
  have hs : l.val = r.val := same_place T e
  have hf : true = false := l.property.symm.trans ((congrArg left hs).trans r.property)
  contradiction

end Support

section Occurrence
variable {V : Type*} [Fintype V]

/-- Counting over a patch subtype gives exactly the intersection defining `p`. -/
private theorem count_patch (G Γ : SimpleGraph V) (x y : V) :
    (univ.filter (fun j : patch Γ y => G.Adj x j.val)).card = p G Γ x y := by
  refine card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ => Subtype.ext) ?_
  · intro j hj
    exact mem_inter.mpr ⟨(G.mem_neighborFinset x j.val).mpr (mem_filter.mp hj).2,j.property⟩
  · intro z hz
    obtain ⟨ha,hm⟩ := mem_inter.mp hz
    exact ⟨⟨z,hm⟩,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset x z).mp ha⟩,rfl⟩

private theorem lift_bad (G Γ : SimpleGraph V) {k : ℕ} {x y : V} (bad : Bad k G Γ x y)
    (T : MaskCopy (b := 100) (h := branches k) (mask G Γ x y) G) :
    Nonempty (Copy (HeavyTag713.graph k) G) := by
  obtain ⟨hxy,thick,sorted,enough,z,hxz,hyz,second⟩ := bad
  let a : patch Γ x := ⟨x,mem_insert_self _ _⟩
  let b : patch Γ y := ⟨y,mem_insert_self _ _⟩
  let b' : patch Γ y := ⟨z,mem_insert_of_mem ((Γ.mem_neighborFinset y z).mpr hyz)⟩
  have row : rowDeg (mask G Γ x y) a = p G Γ x y := count_patch G Γ x y
  have col (j : patch Γ y) : colDeg (mask G Γ x y) j = p G Γ j.val x := by
    rw [← count_patch G Γ j.val x]
    exact congrArg Finset.card (filter_congr (fun i _ => G.adj_comm i.val j.val))
  apply copy_of_row T (a := a) (b := b) (b' := b') hxy hxz
  · exact fun e => hyz.ne (congrArg Subtype.val e)
  · simpa only [row,col] using sorted
  · simpa only [col] using second
  · simpa only [row] using thick
  · simpa only [row,col] using enough

end Occurrence

-- Keep the degree hypothesis named for callers using a named argument.
set_option linter.unusedVariables false in
/-- Uniform finite colors on ordered pairs of patches. A bad occurrence of a color
and a separated support copy in that color compose to give a heavy-tag copy. -/
theorem exists_palette (k C : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ {V : Type} [Fintype V] (G Γ : SimpleGraph V) (hΓ : ∀ x, Γ.degree x ≤ C),
      ∃ color : V → V → Fin H, ∀ a : Fin H,
        (∃ x y, Bad k G Γ x y ∧ ¬Clashes Γ x y ∧ color x y = a) →
        Nonempty (SupportCopy 100 (branches k)
          (fun x y => Bad k G Γ x y ∧ ¬Clashes Γ x y ∧ color x y = a) (Clashes Γ)) →
        Nonempty (Copy (HeavyTag713.graph k) G) := by
  refine ⟨Fintype.card (Code C), Fintype.card_pos, ?_⟩
  intro V _ G Γ hΓ
  let color (x y : V) := Fintype.equivFin (Code C) (code G hΓ x y)
  refine ⟨color,?_⟩
  rintro a ⟨x,y,bad,_,hc⟩ ⟨T⟩
  apply lift_bad G Γ bad
  refine realize G hΓ x y ?_ T ?_
  · rw [branches_eq]; omega
  · intro l r hs
    exact (Fintype.equivFin (Code C)).injective ((T.edge l r hs).2.2.trans hc.symm)

end HTRec713
