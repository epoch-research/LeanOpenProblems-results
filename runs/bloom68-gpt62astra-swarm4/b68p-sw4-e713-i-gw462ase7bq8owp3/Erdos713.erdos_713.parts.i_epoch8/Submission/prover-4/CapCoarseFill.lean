import Submission.CapCoarseSelect

/-! # Filling all private gadgets of `Cap713.H`

The construction extends a single ordinary injection in layers: the selected
principal rows and star columns, the full columns, the auxiliary rows, and the
remaining columns. Thus no collision between different sorts is permitted.
-/

namespace Cap713.Coarse
open SimpleGraph Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

private theorem pool_of_eligible (G : SimpleGraph V) {k : ℕ} {x y : V} (h : Eligible G k x y) :
    k ≤ (pool G x y).card := by
  apply h.trans (card_le_card ?_); intro l hl
  obtain ⟨-, h₁, h₂, -⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨mem_univ _, h₁, h₂⟩

private theorem from_pool {G : SimpleGraph V} {x y l : V} (h : l ∈ pool G x y) :
    G.Adj x l ∧ G.Adj y l := by
  obtain ⟨-, h₁, h₂⟩ := mem_filter.mp h
  exact ⟨h₁.symm, h₂.symm⟩

private def auxPool (G : SimpleGraph V) (k : ℕ) (x y l : V) :=
  Nhood G l \ ((Nhood G l).filter (Poor G k x) ∪ (Nhood G l).filter (Poor G k y))

private theorem aux_large (G : SimpleGraph V) {k : ℕ} {x y l : V}
    (hl : l ∈ middles G k x y) (hd : 2*k ≤ (Nhood G l).card) :
    k ≤ (auxPool G k x y l).card := by
  obtain ⟨-, -, -, hx, hy⟩ := mem_filter.mp hl
  unfold marked at hx hy
  have hu := card_union_le ((Nhood G l).filter (Poor G k x)) ((Nhood G l).filter (Poor G k y))
  have hb := card_le_card_sdiff_add_card (s := Nhood G l)
    (t := (Nhood G l).filter (Poor G k x) ∪ (Nhood G l).filter (Poor G k y))
  unfold auxPool; omega

private theorem from_aux {G : SimpleGraph V} {k : ℕ} {x y l a : V} (ha : a ∈ auxPool G k x y l) :
    G.Adj l a ∧ k ≤ (pool G x a).card ∧ k ≤ (pool G y a).card := by
  obtain ⟨hN, havoid⟩ := mem_sdiff.mp ha
  refine ⟨(mem_Nhood ..).mp hN, Nat.le_of_not_lt (fun h ↦ havoid ?_), Nat.le_of_not_lt (fun h ↦ havoid ?_)⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hN, h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hN, h⟩)

private def joinEmb {A B : Type*} (g : A ↪ V) (f : B ↪ V) (h : ∀ a b, g a ≠ f b) : A ⊕ B ↪ V :=
  ⟨Sum.elim g f, g.injective.sumElim f.injective h⟩

private abbrev Core := Pos ⊕ Fin 6
private abbrev WithFull := Core ⊕ Tie
private abbrev WithAux := WithFull ⊕ Tie
private abbrev All := WithAux ⊕ Col

/-- Each template vertex's label in the layered injection. (Only pair, pure,
left and right columns actually use the last layer.) -/
private def tag : Row ⊕ Col → All
  | .inl (.pt p) => .inl (.inl (.inl (.inl p)))
  | .inl (.aux e) => .inl (.inr e)
  | .inr (.star j) => .inl (.inl (.inl (.inr j)))
  | .inr (.full e) => .inl (.inl (.inr e))
  | .inr c => .inr c

private theorem tag_inj : Injective tag := by
  rintro (r|r) (c|c) h <;> cases r <;> cases c <;> cases h <;> rfl

private def tailPool {G : SimpleGraph V} {k : ℕ} (r : Roots G k) (full aux : Tie → V) : Col → Finset V
  | .pair z _ => pool G (r.pt (fstPos z)) (r.pt (sndPos z))
  | .pure e _ => pool G (r.pt (lo e)) (r.pt (hi e))
  | .left e => pool G (r.pt (lo e)) (aux e)
  | .right e => pool G (r.pt (hi e)) (aux e)
  | .star j => Nhood G (r.star j)
  | .full e => Nhood G (full e)

/-- Symbolic cardinal bounds, so we never have to enumerate the large template. -/
structure Budget (k : ℕ) : Prop where
  root : Fintype.card Pos + 6 ≤ k
  full : Fintype.card Core + Fintype.card Tie ≤ k
  aux : Fintype.card WithFull + Fintype.card Tie ≤ k
  tail : Fintype.card WithAux + Fintype.card Col ≤ k

private theorem four_bounds (a b c d : ℕ) : ∃ k, a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ d ≤ k :=
  ⟨a+b+c+d, by omega⟩

theorem exists_budget : ∃ k, Budget k := by
  obtain ⟨k, h₀, h₁, h₂, h₃⟩ := four_bounds (Fintype.card Pos + 6)
    (Fintype.card Core + Fintype.card Tie) (Fintype.card WithFull + Fintype.card Tie)
    (Fintype.card WithAux + Fintype.card Col)
  exact ⟨k, h₀, h₁, h₂, h₃⟩

/-- Any selected root configuration extends to an actual copy in the ordinary graph. -/
theorem fill_roots (G : SimpleGraph V) {k : ℕ} (r : Roots G k) (hk : Budget k)
    (hd : ∀ x, 2*k ≤ (Nhood G x).card) : H ⊑ G := by
  have tieRich (e : Tie) : Eligible G k (r.pt (lo e)) (r.pt (hi e)) := r.cross _ _ (by
    change e.2.val % 2 ≠ (e.2.val+1) % 2; omega)
  have pairRich (z : Pair) : Eligible G k (r.pt (fstPos z)) (r.pt (sndPos z)) := r.cross _ _ (by
    change (2*(6+z.val.2.val)) % 2 ≠ (2*(6+z.val.1.val)+1) % 2; omega)
  obtain ⟨-, b₁, b₂, b₃⟩ := hk
  let core := joinEmb r.pt r.star r.apart
  obtain ⟨full, hfull, hsep₁⟩ := pick_fresh (A := Core) (B := Tie) core
    (fun e ↦ middles G k (r.pt (lo e)) (r.pt (hi e))) (by
      intro e; apply Nat.le_trans b₁; exact tieRich e)
  let g₁ := joinEmb core full hsep₁
  obtain ⟨aux, haux, hsep₂⟩ := pick_fresh (A := WithFull) (B := Tie) g₁
    (fun e ↦ auxPool G k (r.pt (lo e)) (r.pt (hi e)) (full e))
    (by intro e; apply Nat.le_trans b₂; exact aux_large G (hfull e) (hd _))
  let g₂ := joinEmb g₁ aux hsep₂
  have mids (e : Tie) : G.Adj (r.pt (lo e)) (full e) ∧ G.Adj (r.pt (hi e)) (full e) := by
    obtain ⟨-, ha, hb, -⟩ := mem_filter.mp (hfull e); exact ⟨ha.symm, hb.symm⟩
  have hA (e : Tie) := from_aux (haux e)
  obtain ⟨tail, htail, hsep₃⟩ := pick_fresh (A := WithAux) (B := Col) g₂ (tailPool r full aux) (by
    intro c; apply Nat.le_trans b₃
    cases c with
    | pair z u => exact pool_of_eligible G (pairRich z)
    | pure e u => exact pool_of_eligible G (tieRich e)
    | left e => exact (hA e).2.1
    | right e => exact (hA e).2.2
    | star j => exact (show k ≤ 2*k by omega).trans (hd _)
    | full e => exact (show k ≤ 2*k by omega).trans (hd _))
  let g := joinEmb g₂ tail hsep₃
  have flags (a : Row) (b : Col) (h : req a b) : G.Adj (g (tag (.inl a))) (g (tag (.inr b))) := by
    rcases a with v|a <;> rcases b with j|⟨z,u⟩|e|⟨e,u⟩|e|e
    · change G.Adj (r.pt v) (r.star j)
      rw [h.2]; exact r.flags ..
    · rcases h with rfl|rfl
      · exact (from_pool (htail (.pair z u))).1
      · exact (from_pool (htail (.pair z u))).2
    · rcases h with rfl|rfl
      · exact (mids e).1
      · exact (mids e).2
    · rcases h with rfl|rfl
      · exact (from_pool (htail (.pure e u))).1
      · exact (from_pool (htail (.pure e u))).2
    · subst v; exact (from_pool (htail (.left e))).1
    · subst v; exact (from_pool (htail (.right e))).1
    · exact False.elim h
    · exact False.elim h
    · subst a; exact (hA e).1.symm
    · exact False.elim h
    · subst a; exact (from_pool (htail (.left e))).2
    · subst a; exact (from_pool (htail (.right e))).2
  refine ⟨⟨⟨(fun i ↦ g (tag i)), ?_⟩, g.injective.comp tag_inj⟩⟩
  rintro (a|b) (u|v) h
  · exact False.elim h
  · exact flags a v h
  · exact (flags u b h).symm
  · exact False.elim h

end
end Cap713.Coarse
