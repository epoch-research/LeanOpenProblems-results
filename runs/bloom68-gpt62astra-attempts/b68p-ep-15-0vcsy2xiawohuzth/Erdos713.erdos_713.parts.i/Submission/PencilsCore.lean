import Submission.Counterbase

/-! # The split Fano diagram in three pencils

`rectangleCopy` is a copy in the ordinary graph, not in a bipartite double cover.
The input embedding of `Label` certifies separation even between *different* roles.
`table_of_chart` pads the three alphabets separately; its hole count is exact.
-/

namespace E713.Pencils
open Finset Function SimpleGraph
open scoped Classical

structure Closed {M : ℕ} (T : Fin M → Fin M → Option (Fin M)) : Prop where
  row : ∀ {i x y a}, T i x = some a → T i y = some a → x = y
  col : ∀ {i j x a}, T i x = some a → T j x = some a → i = j
  rect : ∀ {i j x y a b c}, T i x = some a → T j y = some a →
    T i y = some b → T j x = some c → b = c

noncomputable def holes {M : ℕ} (T : Fin M → Fin M → Option (Fin M)) : ℕ :=
  ∑ i, (univ.filter fun x => T i x = none).card

inductive Label (X R C S : Type*)
  | dir (d : Fin 3) | pt (x : X) | base | row (r : R) | col (c : C) | symb (s : S)

variable {V X R C S : Type*} {G : SimpleGraph V}

def Flag (r : X → R) (c : X → C) (s : X → S) : Label X R C S → Label X R C S → Prop
  | .dir _, .base => True
  | .dir d, .row _ => d = 0
  | .dir d, .col _ => d = 1
  | .dir d, .symb _ => d = 2
  | .pt x, .row a => r x = a
  | .pt x, .col a => c x = a
  | .pt x, .symb a => s x = a
  | _, _ => False

structure Chart (G : SimpleGraph V) (X R C S : Type*) where
  r : X → R
  c : X → C
  s : X → S
  rc : ∀ x y, r x = r y → c x = c y → x = y
  rs : ∀ x y, r x = r y → s x = s y → x = y
  cs : ∀ x y, c x = c y → s x = s y → x = y
  label : Label X R C S ↪ V
  flag : ∀ {a b}, Flag r c s a b → G.Adj (label a) (label b)

/-- The points, in `Counterbase` order, are `I,J,a,d,K,b,c`. The lines are the
base, the common symbol, the two opposite row/column pairs, and the two split symbols. -/
noncomputable def rectangleCopy (P : Chart G X R C S) {a b c d : X}
    (r₀ : P.r b = P.r a) (r₁ : P.r c = P.r d) (c₀ : P.c c = P.c a) (c₁ : P.c b = P.c d)
    (diag : P.s d = P.s a) (split : P.s b ≠ P.s c) : F.Copy G := by
  let point : Pt → Label X R C S := ![.dir 0, .dir 1, .pt a, .pt d, .dir 2, .pt b, .pt c]
  let line : Ln → Label X R C S := ![.base, .symb (P.s a), .row (P.r a), .col (P.c d),
    .row (P.r d), .col (P.c a), .symb (P.s b), .symb (P.s c)]
  let f : GroupId → Label X R C S := Sum.elim point line
  have hrc := P.rc
  have hrs := P.rs
  have hcs := P.cs
  have nr : P.r a ≠ P.r d := by grind
  have nc : P.c a ≠ P.c d := by grind
  have nsa : P.s a ≠ P.s b := by grind
  have nsb : P.s a ≠ P.s c := by grind
  have dist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by grind
  obtain ⟨nab, nac, nad, nbc, nbd, ncd⟩ := dist
  let read : Label X R C S → GroupId
    | .dir i => Sum.inl (![0,1,4] i)
    | .pt x => .inl (if x = a then 2 else if x = d then 3 else if x = b then 5 else 6)
    | .base => .inr 0
    | .row x => .inr (if x = P.r a then 2 else 4)
    | .col x => .inr (if x = P.c d then 3 else 5)
    | .symb x => .inr (if x = P.s a then 1 else if x = P.s b then 6 else 7)
  have left : LeftInverse read f := by
    intro u
    cases u with | inl i | inr i =>
      fin_cases i <;> simp [f, point, line, read, Ne.symm nad, Ne.symm nab, nbd, Ne.symm nac,
        ncd, Ne.symm nbc, Ne.symm nr, nc, Ne.symm nsa, Ne.symm nsb, Ne.symm split]
  have hf {p : Pt} {l : Ln} (h : (p,l) ∈ flags) : Flag P.r P.c P.s (point p) (line l) := by
    simp only [flags, mem_insert, mem_singleton] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      cases h <;> simp [point, line, Flag, r₀, r₁, c₀, c₁, diag]
  have hi {u v : GroupId} (h : incRel u v) : G.Adj (P.label (f u)) (P.label (f v)) := by
    cases u <;> cases v
    all_goals first | exact False.elim h | exact P.flag (hf h)
  exact { toHom := ⟨fun u => P.label (f u), fun h => h.2.elim hi (fun ht => (hi ht).symm)⟩
          injective' := P.label.injective.comp left.injective }

/-- Encode the three coordinate projections as a partial Latin square. -/
theorem table_of_chart [Fintype X] (P : Chart G X R C S) (free : F.Free G) {M : ℕ}
    (er : R ↪ Fin M) (ec : C ↪ Fin M) (es : S ↪ Fin M) :
    ∃ T : Fin M → Fin M → Option (Fin M), Closed T ∧ holes T + Fintype.card X = M^2 := by
  classical
  let pos (x : X) := (er (P.r x), ec (P.c x))
  have hi : Injective pos := fun x y h => P.rc x y (er.injective (congrArg Prod.fst h))
    (ec.injective (congrArg Prod.snd h))
  let T (i j : Fin M) := if h : ∃ x, pos x = (i,j) then some (es (P.s h.choose)) else none
  have spec {i j k} : T i j = some k ↔ ∃ x, pos x = (i,j) ∧ es (P.s x) = k := by
    dsimp only [T]; split
    · rename_i h
      constructor
      · intro e; exact ⟨_, h.choose_spec, Option.some.inj e⟩
      · rintro ⟨x, hx, hk⟩; rw [hi (h.choose_spec.trans hx.symm), hk]
    · rename_i h; simp only [reduceCtorEq, false_iff]; rintro ⟨x,hx,_⟩; exact h ⟨x,hx⟩
  have witness {i j k} (h : T i j = some k) : ∃ x, er (P.r x) = i ∧ ec (P.c x) = j ∧ es (P.s x) = k := by
    obtain ⟨x, hx, hs⟩ := spec.mp h
    exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx, hs⟩
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j k s hj hk
    obtain ⟨x, hr, hc, hs⟩ := witness hj
    obtain ⟨y, hr', hc', hs'⟩ := witness hk
    rw [← hc, ← hc', P.rs x y (er.injective (hr.trans hr'.symm)) (es.injective (hs.trans hs'.symm))]
  · intro i j k s hi' hj
    obtain ⟨x, hr, hc, hs⟩ := witness hi'
    obtain ⟨y, hr', hc', hs'⟩ := witness hj
    rw [← hr, ← hr', P.cs x y (ec.injective (hc.trans hc'.symm)) (es.injective (hs.trans hs'.symm))]
  · intro i j k l u v w ha hd hb hc
    obtain ⟨a, ra, ca, sa⟩ := witness ha
    obtain ⟨d, rd, cd, sd⟩ := witness hd
    obtain ⟨b, rb, cb, sb⟩ := witness hb
    obtain ⟨c, rc, cc, sc⟩ := witness hc
    by_contra h
    exact free ⟨rectangleCopy P (er.injective (rb.trans ra.symm)) (er.injective (rc.trans rd.symm))
      (ec.injective (cc.trans ca.symm)) (ec.injective (cb.trans cd.symm)) (es.injective (sd.trans sa.symm))
      (fun e => h (sb.symm.trans ((congrArg es e).trans sc)))⟩
  · let filled := univ.image pos
    have card : filled.card = Fintype.card X := (card_image_of_injective _ hi).trans card_univ
    have mem {i j} : (i,j) ∉ filled ↔ T i j = none := by simp [filled, T]
    have cnt := card_filter_add_card_filter_not (s := (univ : Finset (Fin M × Fin M))) (· ∈ filled)
    have filt : univ.filter (· ∈ filled) = filled := by ext; simp
    rw [filt, card, card_univ, Fintype.card_prod, Fintype.card_fin, card_filter, Fintype.sum_prod_type] at cnt
    simpa only [holes, card_filter, ← mem, add_comm (Fintype.card X), sq] using cnt

end E713.Pencils
