import Submission.E713.FrameCode
/-! # From one diagonal frame to two families of permutations

Only cells observed in the fiber need be filled. Rows and columns are
completed independently; both completions agree on every observed cell.
-/
namespace E713.Frame
open SimpleGraph Finset
open scoped Classical

abbrev badCells {h : ℕ} (L : LatinInput h) := (univ.filter fun p : Fin h × Fin h => L.row p.1 p.2 ≠ L.col p.2 p.1).card
abbrev badSwaps {h : ℕ} (L : LatinInput h) := (univ.filter fun p : Fin h × Fin h × Fin h =>
  let f := (L.row p.1).trans (L.row p.2.1).symm; f (f p.2.2) ≠ p.2.2).card

private theorem extend_relation {A : Type*} {h : ℕ} (x y : A → Fin h)
    (H : ∀ a b, x a = x b ↔ y a = y b) : ∃ π : Equiv.Perm (Fin h), ∀ a, π (x a) = y a := by
  let pre (i : Set.range x) := i.property.choose
  have hp (i : Set.range x) : x (pre i) = i.val := i.property.choose_spec
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (fun i : Set.range x => i.val) (fun i => y (pre i))
    Subtype.val_injective (fun i j e => Subtype.ext <| (hp i).symm.trans (((H _ _).mpr e).trans (hp j)))
  refine ⟨π, fun a => ?_⟩
  let i : Set.range x := ⟨x a,a,rfl⟩
  exact (hπ i).trans ((H _ _).mp (hp i))

private theorem complete_slices {A : Type*} {h : ℕ} (r c s : A → Fin h)
    (H : ∀ a b, r a = r b → (c a = c b ↔ s a = s b)) :
    ∃ row : Fin h → Equiv.Perm (Fin h), ∀ a, row (r a) (c a) = s a := by
  have per (i : Fin h) := extend_relation (fun a : {a // r a = i} => c a.val) (fun a => s a.val)
    (fun a b => H a.val b.val (a.property.trans b.property.symm))
  choose row spec using per
  exact ⟨row, fun a => spec (r a) ⟨a,rfl⟩⟩

/-- Counting certificates: record the two rows and the initial column. -/
private theorem errors_of_packing {A : Type*} [Fintype A] {h : ℕ} (L : LatinInput h)
    (t : A → Fin h × Fin h × Fin h) (inj : Function.Injective t)
    (hc : ∀ a, L.row (t a).1 (t a).2.2 = L.col (t a).2.2 (t a).1)
    (hs : ∀ a, let f := (L.row (t a).1).trans (L.row (t a).2.1).symm; f (f (t a).2.2) = (t a).2.2) :
    badCells L * h + Fintype.card A ≤ h^3 ∧ badSwaps L + Fintype.card A ≤ h^3 := by
  let C (p : Fin h × Fin h) := L.row p.1 p.2 = L.col p.2 p.1
  let S (p : Fin h × Fin h × Fin h) := let f := (L.row p.1).trans (L.row p.2.1).symm; f (f p.2.2) = p.2.2
  let g (a : A) : ↥(univ.filter C) × Fin h := (⟨((t a).1,(t a).2.2),mem_filter.mpr ⟨mem_univ _,hc a⟩⟩,(t a).2.1)
  have hi : Function.Injective g := by
    intro a b e; apply inj
    have e₁ := congrArg (fun z : ↥(univ.filter C) × Fin h => z.1.val) e
    obtain ⟨eR,eC⟩ := Prod.mk.inj (show ((t a).1,(t a).2.2) = ((t b).1,(t b).2.2) from e₁)
    exact Prod.ext eR (Prod.ext (congrArg Prod.snd e) eC)
  have countC := Fintype.card_le_of_injective g hi
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at countC
  have eqC := univ.card_filter_add_card_filter_not C
  have eqS := univ.card_filter_add_card_filter_not S
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin] at eqC eqS
  have countS := Fintype.card_le_of_injective (fun a : A => (⟨t a,mem_filter.mpr ⟨mem_univ _,hs a⟩⟩ : univ.filter S))
    (fun a b e => inj (congrArg Subtype.val e))
  simp only [Fintype.card_coe] at countS
  change _ + badCells L = _ at eqC
  change _ + badSwaps L = _ at eqS
  constructor
  · calc
      _ ≤ badCells L*h + (univ.filter C).card*h := by omega
      _ = _ := by rw [← Nat.add_mul, add_comm, eqC]; ring
  · rw [show h^3 = h*(h*h) by ring, ← eqS]; omega

def ctr : Fin 3 → Fin 7 := ![4,5,6]
/-- For each corner: row, column, symbol. -/
def pencil : Fin 4 → Fin 3 → Fin 9 := ![![0,2,4], ![0,3,5], ![1,2,5], ![1,3,4]]
def vertex (i : Fin 4) : Fin 7 := ⟨i, by omega⟩
private theorem flags : ∀ a d, incD (ctr d) (pencil a d) ∧ incD (vertex a) (pencil a d) ∧ (pencil a d).val < 6 := by decide
private theorem pencils_ne : ∀ a d e, d ≠ e → pencil a d ≠ pencil a e := by decide

variable {V A : Type*} [Fintype V] [Fintype A] {G : SimpleGraph V} {h : ℕ}

theorem fiber_square (lin : Linear G) (cap : Capped G h) (b : A → Base V) (inj : Function.Injective b)
    (ok : ∀ a, Fine G (b a)) (fixed : ∀ a a' d, label G (b a) (pt (ctr d)) = label G (b a') (pt (ctr d))) :
    ∃ L : LatinInput h, badCells L * h + Fintype.card A ≤ h^3 ∧ badSwaps L + Fintype.card A ≤ h^3 := by
  let P (u : A × Fin 4) := b u.1 u.2
  let center (u : A × Fin 4) (d : Fin 3) := label G (b u.1) (pt (ctr d))
  let line (u : A × Fin 4) (d : Fin 3) := label G (b u.1) (ln (pencil u.2 d))
  have ep (u : A × Fin 4) (d : Fin 3) : G.Adj (P u) (line u d) := by
    have := (ok u.1).inc (flags u.2 d).2.1
    change G.Adj (label G (b u.1) (bp u.2)) _ at this
    simpa only [label_base] using this
  have ec (u : A × Fin 4) (d : Fin 3) : G.Adj (center u d) (line u d) := (ok u.1).inc (flags u.2 d).1
  let num (u : A × Fin 4) (d : Fin 3) := slot cap (ec u d)
  have eqLine (u v : A × Fin 4) (d : Fin 3) : num u d = num v d ↔ line u d = line v d := by
    have eqc : center u d = center v d := fixed u.1 v.1 d
    constructor
    · exact fun e => slot_unique cap eqc e
    · intro el
      have congrSlot {p x p' x' : V} (e : G.Adj p x) (e' : G.Adj p' x') (hp : p = p') (hx : x = x') : slot cap e = slot cap e' := by subst p'; subst x'; rfl
      exact congrSlot _ _ eqc el
  have point (u v : A × Fin 4) (d e : Fin 3) (de : d ≠ e) (hd : num u d = num v d) (he : num u e = num v e) : P u = P v := by
    have ld := (eqLine u v d).mp hd; have le := (eqLine u v e).mp he
    exact (lin (ep u d) (ep u e) (ld ▸ ep v d) (le ▸ ep v e)).resolve_right
      ((ok u.1).1.2 _ _ (flags u.2 d).2.2 (flags u.2 e).2.2 (pencils_ne _ _ _ de))
  have number (u v : A × Fin 4) (d : Fin 3) (hp : P u = P v) : num u d = num v d := by
    apply (eqLine u v d).mpr
    have eqc : center u d = center v d := fixed u.1 v.1 d
    apply (lin (ep u d) (hp ▸ ep v d) (ec u d) (eqc ▸ ec v d)).resolve_left
    have ne : ∀ a d, vertex a ≠ ctr d := by decide
    change b u.1 u.2 ≠ _
    rw [← label_base G (b u.1) u.2]
    exact (ok u.1).1.point_inj lin |>.ne (ne u.2 d)
  let r := fun u => num u 0; let c := fun u => num u 1; let s := fun u => num u 2
  obtain ⟨row,hr⟩ := complete_slices r c s (fun u v er =>
    ⟨fun e => number u v 2 (point u v 0 1 (by decide) er e), fun e => number u v 1 (point u v 0 2 (by decide) er e)⟩)
  obtain ⟨col,hc⟩ := complete_slices c r s (fun u v ec' =>
    ⟨fun e => number u v 2 (point u v 1 0 (by decide) ec' e), fun e => number u v 0 (point u v 1 2 (by decide) ec' e)⟩)
  let L : LatinInput h := ⟨row,col⟩
  let t (a : A) := (r (a,0),r (a,2),c (a,0))
  let f (a : A) := (row (r (a,0))).trans (row (r (a,2))).symm
  have h₀ (a) : f a (c (a,0)) = c (a,1) := by
    apply (row (r (a,2))).symm_apply_eq.mpr
    exact (hr (a,0)).trans (hr (a,3)).symm
  have h₁ (a) : f a (c (a,1)) = c (a,0) := by
    apply (row (r (a,2))).symm_apply_eq.mpr
    exact (hr (a,1)).trans (hr (a,2)).symm
  refine ⟨L, errors_of_packing L t ?_ (fun a => (hr (a,0)).trans (hc (a,0)).symm) ?_⟩
  · intro a a' he
    obtain ⟨er₀,ers⟩ := Prod.mk.inj he
    obtain ⟨er₂,ec₀⟩ := Prod.mk.inj ers
    have ef : f a = f a' := by dsimp only [f]; rw [er₀,er₂]
    have ec₁ : c (a,1) = c (a',1) := by rw [← h₀,← h₀,ef,ec₀]
    apply inj; funext i; apply point (a,i) (a',i) 0 1 (by decide) <;> fin_cases i <;> first | exact er₀ | exact er₂ | exact ec₀ | exact ec₁
  · intro a; change f a (f a (c (a,0))) = c (a,0); rw [h₀,h₁]

end E713.Frame
