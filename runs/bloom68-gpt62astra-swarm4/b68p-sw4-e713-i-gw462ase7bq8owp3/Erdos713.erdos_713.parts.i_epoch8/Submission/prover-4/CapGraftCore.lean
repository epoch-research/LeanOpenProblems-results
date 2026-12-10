import Submission.CapPreparationDefs

/-! Graft indices and the deterministic assembly of an ordinary (not induced) copy. -/
namespace Cap713.Sample
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- The source of each gadget is its even root, not necessarily its low endpoint. -/
def tieKey (e : Tie) : Ev × Od :=
  if h : evenPos (lo e) then
    (⟨lo e,h⟩, ⟨hi e, by change (e.2.val+1)%2 ≠ 0; change e.2.val%2 = 0 at h; omega⟩)
  else
    (⟨hi e, by change (e.2.val+1)%2 = 0; change e.2.val%2 ≠ 0 at h; omega⟩, ⟨lo e,h⟩)

def bunchKey (z : Pair) : Ev × Od :=
  (⟨fstPos z, by change (2*_)%2 = 0; omega⟩, ⟨sndPos z, by change (2*_+1)%2 ≠ 0; omega⟩)

def crossKey : Pair ⊕ Tie → Ev × Od := Sum.elim bunchKey tieKey

lemma tieKey_even (e : Tie) (h : evenPos (lo e)) : (tieKey e).1.val = lo e ∧ (tieKey e).2.val = hi e := by
  unfold tieKey; rw [dif_pos h]; exact ⟨rfl,rfl⟩
lemma tieKey_odd (e : Tie) (h : ¬evenPos (lo e)) : (tieKey e).1.val = hi e ∧ (tieKey e).2.val = lo e := by
  unfold tieKey; rw [dif_neg h]; exact ⟨rfl,rfl⟩

lemma tie_source_unique {e f : Tie} (he : evenPos (lo e) ↔ evenPos (lo f))
    (hs : (tieKey e).1 = (tieKey f).1) : e = f := by
  have hp := congrArg Subtype.val hs
  by_cases h : evenPos (lo e)
  · rw [(tieKey_even _ h).1,(tieKey_even _ (he.mp h)).1] at hp
    exact Prod.ext (congrArg (fun p : Pos => p.1) hp) (Fin.ext (congrArg (fun p : Pos => p.2.val) hp))
  · rw [(tieKey_odd _ h).1,(tieKey_odd _ (mt he.mpr h)).1] at hp
    exact Prod.ext (congrArg (fun p : Pos => p.1) hp) (Fin.ext (Nat.succ.inj (congrArg (fun p : Pos => p.2.val) hp)))

lemma crossKey_injective : Function.Injective crossKey := by
  have first (e : Tie) : (tieKey e).1.val.1 = e.1 ∧ (tieKey e).2.val.1 = e.1 := by
    by_cases h : evenPos (lo e)
    · rw [(tieKey_even _ h).1,(tieKey_even _ h).2]; exact ⟨rfl,rfl⟩
    · rw [(tieKey_odd _ h).1,(tieKey_odd _ h).2]; exact ⟨rfl,rfl⟩
  have cross (z : Pair) (e : Tie) : bunchKey z ≠ tieKey e := by
    intro h
    have h₁ := congrArg (fun p : Ev × Od => p.1.val.1) h
    have h₂ := congrArg (fun p : Ev × Od => p.2.val.1) h
    change z.val.1 = (tieKey e).1.val.1 at h₁
    change z.val.2 = (tieKey e).2.val.1 at h₂
    exact z.property.ne (h₁.trans ((first e).1.trans ((first e).2.symm.trans h₂.symm)))
  rintro (z|e) (y|f) h
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext
      (congrArg (fun p : Ev × Od => p.1.val.1) h) (congrArg (fun p : Ev × Od => p.2.val.1) h)))
  · exact (cross z f h).elim
  · exact (cross y e h.symm).elim
  · change tieKey e = tieKey f at h
    apply congrArg Sum.inr
    apply tie_source_unique _ (congrArg Prod.fst h)
    have h₁ := congrArg (fun p : Ev × Od => p.1.val.2.val) h
    have h₂ := congrArg (fun p : Ev × Od => p.2.val.2.val) h
    by_cases a : evenPos (lo e) <;> by_cases b : evenPos (lo f)
    · exact iff_of_true a b
    · simp only [(tieKey_even _ a).1,(tieKey_odd _ b).1] at h₁
      simp only [(tieKey_even _ a).2,(tieKey_odd _ b).2] at h₂
      change e.2.val = f.2.val + 1 at h₁; change e.2.val + 1 = f.2.val at h₂; omega
    · simp only [(tieKey_odd _ a).1,(tieKey_even _ b).1] at h₁
      simp only [(tieKey_odd _ a).2,(tieKey_even _ b).2] at h₂
      change e.2.val + 1 = f.2.val at h₁; change e.2.val = f.2.val + 1 at h₂; omega
    · exact iff_of_false a b

/-- One independent choice per piece. Points and stars are deterministic pieces. -/
inductive Piece where
  | points | stars | cross (k : Pair ⊕ Tie)
  deriving DecidableEq, Fintype

def Slot : Piece → Type
  | .points => Pos
  | .stars => Fin 6
  | .cross (.inl z) => Fin (mult z)
  | .cross (.inr _) => LocalIdx

instance (b : Piece) : Fintype (Slot b) := by
  rcases b with _ | _ | (z|e) <;> dsimp [Slot] <;> infer_instance

abbrev Place := Sigma Slot

/-- Enumeration by pieces before orienting the two side slots. -/
def placeEquiv : (Row ⊕ Col) ≃ Place where
  toFun
    | .inl (.pt p) => ⟨.points,p⟩
    | .inl (.aux e) => ⟨.cross (.inr e),.inr 3⟩
    | .inr (.star j) => ⟨.stars,j⟩
    | .inr (.pair z u) => ⟨.cross (.inl z),u⟩
    | .inr (.full e) => ⟨.cross (.inr e),.inr 0⟩
    | .inr (.pure e u) => ⟨.cross (.inr e),.inl u⟩
    | .inr (.left e) => ⟨.cross (.inr e),.inr 1⟩
    | .inr (.right e) => ⟨.cross (.inr e),.inr 2⟩
  invFun
    | ⟨.points,p⟩ => .inl (.pt p)
    | ⟨.stars,j⟩ => .inr (.star j)
    | ⟨.cross (.inl z),u⟩ => .inr (.pair z u)
    | ⟨.cross (.inr e),.inl i⟩ => .inr (.pure e i)
    | ⟨.cross (.inr e),.inr 0⟩ => .inr (.full e)
    | ⟨.cross (.inr e),.inr 1⟩ => .inr (.left e)
    | ⟨.cross (.inr e),.inr 2⟩ => .inr (.right e)
    | ⟨.cross (.inr e),.inr 3⟩ => .inl (.aux e)
  left_inv := by rintro (_|_) <;> rename_i v <;> cases v <;> rfl
  right_inv := by
    rintro ⟨b,i⟩; rcases b with _ | _ | (z|e) <;> try rfl
    change LocalIdx at i
    rcases i with i|j
    · rfl
    · fin_cases j <;> rfl

abbrev graftSize := Fintype.card (Row ⊕ Col)

lemma card_place : Fintype.card Place = graftSize := (Fintype.card_congr placeEquiv).symm

variable {n : ℕ} {G : Graph n}

def crossPool (pos : Pos ↪ Fin n) (k : Pair ⊕ Tie) :=
  pool G (pos (crossKey k).1.val) (pos (crossKey k).2.val)

def crossHot (pos : Pos ↪ Fin n) (τ : ℝ) (k : Pair ⊕ Tie) :=
  poolHot G τ (pos (crossKey k).1.val) (pos (crossKey k).2.val)

lemma mem_pool_iff {x y v : Fin n} : v ∈ pool G x y ↔ G.Adj x v ∧ G.Adj y v := by
  simp [pool]

lemma pool_sub_hot (x y : Fin n) (τ : ℝ) : pool G x y ⊆ poolHot G τ x y :=
  fun v hv => mem_biUnion.mpr ⟨v,hv,mem_insert_self ..⟩

lemma mult_le_t (z : Pair) : mult z ≤ t := by unfold mult; split <;> decide

lemma pool_ge_code (x y : Fin n) : code G x y ≤ (pool G x y).card := by
  by_cases h : x=y <;> simp [code,h]

/-- Choose a specified number of different members of a list. -/
def takeMembers {α : Type*} (S : Finset α) (m : ℕ) (h : m ≤ S.card) : Fin m ↪ S :=
  (Fin.castLEEmb (show m ≤ Fintype.card S by simpa using h)).trans (Fintype.equivFin S).symm.toEmbedding

abbrev Bunches (G : Graph n) (pos : Pos ↪ Fin n) := ∀ z : Pair, Fin (mult z) ↪ crossPool (G:=G) pos (.inl z)
abbrev TieLocals (G : Graph n) (pos : Pos ↪ Fin n) := ∀ e : Tie,
  Local G (pos (tieKey e).1.val) (pos (tieKey e).2.val)

/-- The labels in canonical even-to-odd order. -/
def graftMap (pos : Pos ↪ Fin n) (star : Fin 6 ↪ Fin n) (bch : Bunches G pos)
    (w : TieLocals G pos) : Place → Fin n
  | ⟨.points,i⟩ => pos i
  | ⟨.stars,j⟩ => star j
  | ⟨.cross (.inl z),k⟩ => bch z k
  | ⟨.cross (.inr e),k⟩ => (w e).label k

def swapSides : Equiv.Perm LocalIdx := Equiv.swap (.inr 1) (.inr 2)

/-- Reverse the roots of a local certificate, interchanging only the two side columns. -/
def Local.flip {p q : Fin n} (w : Local G p q) : Local G q p where
  label := swapSides.toEmbedding.trans w.label
  pureP i := by simpa [swapSides,Equiv.swap_apply_def] using w.pureQ i
  pureQ i := by simpa [swapSides,Equiv.swap_apply_def] using w.pureP i
  fullP := by simpa [swapSides,Equiv.swap_apply_def] using w.fullQ
  fullQ := by simpa [swapSides,Equiv.swap_apply_def] using w.fullP
  leftP := by simpa [swapSides] using w.rightQ
  rightQ := by simpa [swapSides] using w.leftP
  auxF := by simpa [swapSides,Equiv.swap_apply_def] using w.auxF
  auxL := by simpa [swapSides,Equiv.swap_apply_def] using w.auxR
  auxR := by simpa [swapSides,Equiv.swap_apply_def] using w.auxL
  freshP i := w.freshQ _
  freshQ i := w.freshP _

def Local.rebase {p q p' q' : Fin n} (w : Local G p q) (hp : p=p') (hq : q=q') : Local G p' q' :=
  hp ▸ hq ▸ w

@[simp] lemma Local.rebase_label {p q p' q' : Fin n} (w : Local G p q) (hp : p=p') (hq : q=q') :
    (w.rebase hp hq).label = w.label := by subst p' q'; rfl

def loHiLocal {pos : Pos ↪ Fin n} (w : TieLocals G pos) (e : Tie) : Local G (pos (lo e)) (pos (hi e)) :=
  if h : evenPos (lo e) then (w e).rebase (by simp only [tieKey,dif_pos h]) (by simp only [tieKey,dif_pos h])
  else (w e).flip.rebase (by simp only [tieKey,dif_neg h]) (by simp only [tieKey,dif_neg h])

private def orientSlot : ∀ b : Piece, Equiv.Perm (Slot b)
  | .points | .stars | .cross (.inl _) => Equiv.refl _
  | .cross (.inr e) => if evenPos (lo e) then Equiv.refl _ else swapSides

private def orientPlace : Place ≃ Place := Equiv.sigmaCongrRight orientSlot

private lemma orient_label {pos : Pos ↪ Fin n} (w : TieLocals G pos) (e : Tie) (i : LocalIdx) :
    (w e).label (orientSlot (.cross (.inr e)) i) = (loHiLocal w e).label i := by
  unfold loHiLocal; split
  · rename_i h
    have he : orientSlot (.cross (.inr e)) = Equiv.refl _ := if_pos h
    rw [he,Local.rebase_label]; rfl
  · rename_i h
    have he : orientSlot (.cross (.inr e)) = swapSides := if_neg h
    rw [he,Local.rebase_label]; rfl

/-- Generic assembler. No separation of *nonedges* in the host is required. -/
def copyOfGraft (pos : Pos ↪ Fin n) (star : Fin 6 ↪ Fin n)
    (hs : ∀ (j : Fin 6) (p : Fin 7), p ∈ block ⟨j.val,by omega⟩ → G.Adj (pos (starPos j p)) (star j))
    (bch : Bunches G pos) (w : TieLocals G pos) (inj : Function.Injective (graftMap pos star bch w)) :
    H.Copy G := by
  let f := graftMap pos star bch w ∘ orientPlace ∘ placeEquiv
  have hlink (e : Tie) (i : LocalIdx) : graftMap pos star bch w (orientPlace ⟨.cross (.inr e),i⟩) =
      (loHiLocal w e).label i := orient_label w e i
  have hreq (r : Row) (c : Col) : req r c → G.Adj (f (.inl r)) (f (.inr c)) := by
    cases r with
    | pt p =>
      cases c with
      | star j =>
        rintro ⟨hb,hp⟩; change G.Adj (pos p) (star j); rw [hp]; exact hs _ _ hb
      | pair z i =>
        have h := mem_pool_iff.mp (bch z i).property
        rintro (rfl|rfl); exact h.1; exact h.2
      | full e =>
        change _ → G.Adj (pos p) (graftMap _ _ _ _ (orientPlace ⟨.cross (.inr e),(.inr 0)⟩)); rw [hlink]
        rintro (rfl|rfl); exact (loHiLocal w e).fullP; exact (loHiLocal w e).fullQ
      | pure e i =>
        change _ → G.Adj (pos p) (graftMap _ _ _ _ (orientPlace ⟨.cross (.inr e),(.inl i)⟩)); rw [hlink]
        rintro (rfl|rfl); exact (loHiLocal w e).pureP i; exact (loHiLocal w e).pureQ i
      | left e =>
        change _ → G.Adj (pos p) (graftMap _ _ _ _ (orientPlace ⟨.cross (.inr e),(.inr 1)⟩)); rw [hlink]
        rintro rfl; exact (loHiLocal w e).leftP
      | right e =>
        change _ → G.Adj (pos p) (graftMap _ _ _ _ (orientPlace ⟨.cross (.inr e),(.inr 2)⟩)); rw [hlink]
        rintro rfl; exact (loHiLocal w e).rightQ
    | aux a =>
      cases c <;> intro h <;> try exact False.elim h
      all_goals change a = _ at h; subst a; dsimp only [f,Function.comp_apply,placeEquiv,Equiv.coe_fn_mk]; rw [hlink,hlink]
      · exact (loHiLocal w _).auxF
      · exact (loHiLocal w _).auxL
      · exact (loHiLocal w _).auxR
  refine ⟨⟨f,?_⟩,inj.comp (orientPlace.injective.comp placeEquiv.injective)⟩
  rintro (r|c) (s|d) h
  · exact False.elim h
  · exact hreq r d h
  · exact (hreq s c h).symm
  · exact False.elim h

variable {R : Fin n → Fin n → Prop} {τ : ℝ} {assist : Fin n → Finset (Fin n)}

lemma Screen.crossRel (cfg : Screen G R τ assist) (k : Pair ⊕ Tie) :
    R (cfg.pos (crossKey k).1.val) (cfg.pos (crossKey k).2.val) := cfg.allRel _ _

lemma Screen.crossSep (cfg : Screen G R τ assist) {k l : Pair ⊕ Tie} (h : k ≠ l) :
    Disjoint (crossHot (G:=G) cfg.pos τ k) (crossHot (G:=G) cfg.pos τ l) :=
  cfg.sep _ _ _ _ (fun he => h (crossKey_injective he))

def Screen.bunches (cfg : Screen G R τ assist) (hc : ∀ x y, R x y → t ≤ code G x y) : Bunches G cfg.pos :=
  fun z => takeMembers _ _ ((mult_le_t z).trans ((hc _ _ (cfg.crossRel _)).trans (pool_ge_code ..)))

end
end Cap713.Sample
