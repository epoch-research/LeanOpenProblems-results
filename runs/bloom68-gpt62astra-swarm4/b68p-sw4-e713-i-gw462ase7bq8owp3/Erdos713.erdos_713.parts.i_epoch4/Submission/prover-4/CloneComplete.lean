import Submission.Encoding

/-! # Completeness of the eight-clone encoding

First embed a base template by extending a copy of `B` in three rounds: link witnesses,
book hubs, and one new neighbor per page. Only after these distinct base labels have been
chosen do we assign sheets to the vertices of `J`.
-/

open SimpleGraph Finset

namespace E713

/-- Greedy choice: after choosing the tail, fewer than `#(S 0)` labels are used. -/
private theorem greedyFin {V : Type*} {n : ℕ} (S : Fin n → Finset V)
    (h : ∀ i, n ≤ (S i).card) : ∃ g : Fin n ↪ V, ∀ i, g i ∈ S i := by
  induction n with
  | zero => exact ⟨.ofIsEmpty, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih (fun i ↦ S i.succ) (fun i ↦ (Nat.le_succ n).trans (h i.succ))
    have hlt : (univ.map g).card < (S 0).card := by simpa using h 0
    obtain ⟨x, hx, hnew⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hnot : x ∉ Set.range g := by
      rintro ⟨i, rfl⟩
      exact hnew (mem_map_of_mem g (mem_univ i))
    refine ⟨Fin.Embedding.cons g hnot, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact hg i

private theorem greedy {I V : Type*} [Fintype I] (S : I → Finset V)
    (h : ∀ i, Fintype.card I ≤ (S i).card) : ∃ g : I ↪ V, ∀ i, g i ∈ S i := by
  let e := Fintype.equivFin I
  obtain ⟨g, hg⟩ := greedyFin (fun i ↦ S (e.symm i)) (fun i ↦ h (e.symm i))
  exact ⟨e.toEmbedding.trans g, fun i ↦ by simpa using hg (e i)⟩

/-- Attach one new leaf for each index, adjacent to its specified parent. -/
private def withLeaves {A I : Type*} (G : SimpleGraph A) (par : I → A) : SimpleGraph (A ⊕ I) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr i | .inr i, .inl a => a = par i
    | .inr _, .inr _ => False
  symm.symm := by
    rintro (a|i) (b|j) h
    · exact (show G.Adj a b from h).symm
    all_goals exact h
  loopless.irrefl := by
    rintro (a|i)
    · exact G.loopless.irrefl a
    · exact id

private abbrev Supported {A : Type*} (G : SimpleGraph A) := ∀ a, ∃ b, G.Adj a b

private theorem supported_withLeaves {A I : Type*} {G : SimpleGraph A} (par : I → A)
    (hs : Supported G) : Supported (withLeaves G par) := by
  rintro (a|i)
  · obtain ⟨b, hb⟩ := hs a
    exact ⟨.inl b, hb⟩
  · exact ⟨.inl (par i), rfl⟩

/-- Extend a copy on the nonisolated support: exclude all old labels from each candidate
set, then select distinct representatives. No disjointness of the neighborhoods is needed. -/
private theorem withLeaves_contained {A I V : Type*} [Fintype A] [Fintype I] [Fintype V]
    {G : SimpleGraph A} {F : SimpleGraph V} [DecidableRel F.Adj] {d : ℕ} (par : I → A)
    (hdeg : ∀ v, (∃ w, F.Adj v w) → d ≤ F.degree v) (hcap : Fintype.card A + Fintype.card I ≤ d)
    (hs : Supported G) (hG : G ⊑ F) : withLeaves G par ⊑ F := by
  classical
  obtain ⟨f⟩ := hG
  let used := univ.map f.toEmbedding
  let S (i : I) := F.neighborFinset (f (par i)) \ used
  have hused : used.card = Fintype.card A := by simp [used]
  have hsize (i : I) : Fintype.card I ≤ (S i).card := by
    obtain ⟨b, hb⟩ := hs (par i)
    have hd := hdeg (f (par i)) ⟨f b, f.toHom.map_adj hb⟩
    have hle := card_le_card_sdiff_add_card (s := F.neighborFinset (f (par i))) (t := used)
    rw [card_neighborFinset_eq_degree, hused] at hle
    dsimp only [S]
    omega
  obtain ⟨g, hg⟩ := greedy S hsize
  have hadj (i : I) : F.Adj (f (par i)) (g i) :=
    (F.mem_neighborFinset _ _).mp (mem_sdiff.mp (hg i)).1
  refine ⟨⟨⟨Sum.elim f g, ?_⟩, ?_⟩⟩
  · rintro (a|i) (b|j) h
    · exact f.toHom.map_adj (show G.Adj a b from h)
    · change a = par j at h
      subst a
      exact hadj j
    · change b = par i at h
      subst b
      exact (hadj i).symm
    · exact False.elim h
  · refine f.injective.sumElim g.injective ?_
    intro a i he
    exact (mem_sdiff.mp (hg i)).2 (mem_map.mpr ⟨a, mem_univ _, he⟩)

/- The three rounds of fresh base labels. -/

private abbrev Witness := Link ⊕ Link
private abbrev Core := BV ⊕ Witness
private abbrev Centres := Core ⊕ Rt
private abbrev Leaf := (Rt × Fin 7) ⊕ (Rt × Fin 7)
private abbrev Label := Centres ⊕ Leaf

private def linkParent : Witness → BV
  | .inl e | .inr e => .inl e.1

private def bookRoot : Rt → Core
  | .inl l => .inl (.inr l)
  | .inr e => .inr (.inl e)

private def pageParent : Leaf → Centres
  | .inl (r, _) => .inl (bookRoot r)
  | .inr (r, _) => .inr r

private abbrev coreGraph := withLeaves B linkParent
private abbrev centreGraph := withLeaves coreGraph bookRoot
private abbrev template : SimpleGraph Label := withLeaves centreGraph pageParent

private theorem supported_B : Supported B := by
  rintro (p|l)
  · obtain ⟨l, hl⟩ := (by decide : ∀ p, ∃ l, incB p l) p
    exact ⟨.inr l, hl⟩
  · obtain ⟨p, hp⟩ := (by decide : ∀ l, ∃ p, incB p l) l
    exact ⟨.inl p, hp⟩

private theorem template_contained {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ v, (∃ w, F.Adj v w) → 10000 ≤ F.degree v) (hB : B ⊑ F) : template ⊑ F := by
  have hc : coreGraph ⊑ F := withLeaves_contained linkParent hdeg
    (by norm_num [BV, Witness, Link, Fintype.card_prod]) supported_B hB
  have sc := supported_withLeaves linkParent supported_B
  have hh : centreGraph ⊑ F := withLeaves_contained bookRoot hdeg
    (by norm_num [Core, BV, Witness, Rt, Link, Fintype.card_prod]) sc hc
  exact withLeaves_contained pageParent hdeg
    (by norm_num [Centres, Core, BV, Witness, Rt, Link, Leaf, Fintype.card_prod])
    (supported_withLeaves bookRoot sc) hh

/- Coordinates in the clone of the template. In each book, the first seven pages use
root siblings and the last seven use hub siblings. `j.succ` is always a nonzero sheet. -/

private abbrev coreLabel (c : Core) : Label := .inl (.inl c)
private abbrev hubLabel (r : Rt) : Label := .inl (.inr r)

private def pointCoord : JP → Label × Fin 8
  | .port p a => (coreLabel (.inl (.inl p)), a)
  | .hub r => (hubLabel r, 0)
  | .bookA r i => Fin.addCases (m := 7) (n := 7) (motive := fun _ ↦ Label × Fin 8)
      (fun j ↦ (.inr (.inl (r, j)), 0)) (fun j ↦ (hubLabel r, j.succ)) i

private def lineCoord : JL → Label × Fin 8
  | .old l => (coreLabel (.inl (.inr l)), 0)
  | .first e => (coreLabel (.inr (.inl e)), 0)
  | .second e => (coreLabel (.inr (.inr e)), 0)
  | .bookB r i => Fin.addCases (m := 7) (n := 7) (motive := fun _ ↦ Label × Fin 8)
      (fun j ↦ (coreLabel (bookRoot r), j.succ)) (fun j ↦ (.inr (.inr (r, j)), 0)) i

/-- Decode a sheet above a root: zero is the root itself, and the other sheets are `bookB`. -/
private def readRoot (r : Rt) : Fin 8 → JV :=
  Fin.cases (motive := fun _ ↦ JV) (.inr (rootLine r)) (fun j ↦ .inr (.bookB r (j.castAdd 7)))

private def readSlot : Label × Fin 8 → JV
  | (.inl (.inl (.inl (.inl p))), a) => .inl (.port p a)
  | (.inl (.inl (.inl (.inr l))), a) => readRoot (.inl l) a
  | (.inl (.inl (.inr (.inl e))), a) => readRoot (.inr e) a
  | (.inl (.inl (.inr (.inr e))), _) => .inr (.second e)
  | (.inl (.inr r), a) => Fin.cases (motive := fun _ ↦ JV) (.inl (.hub r))
      (fun j ↦ .inl (.bookA r (Fin.natAdd 7 j))) a
  | (.inr (.inl (r, j)), _) => .inl (.bookA r (j.castAdd 7))
  | (.inr (.inr (r, j)), _) => .inr (.bookB r (Fin.natAdd 7 j))

private theorem coord_injective : Function.Injective (Sum.elim pointCoord lineCoord) := by
  have hinv : Function.LeftInverse readSlot (Sum.elim pointCoord lineCoord) := by
    rintro (p|l)
    · cases p with
      | bookA r i =>
        cases i using Fin.addCases (m := 7) (n := 7) <;>
          simp only [Sum.elim_inl, pointCoord, Fin.addCases_left, Fin.addCases_right] <;> rfl
      | _ => rfl
    · cases l with
      | bookB r i =>
        cases r <;> cases i using Fin.addCases (m := 7) (n := 7) <;>
          simp only [Sum.elim_inr, lineCoord, Fin.addCases_left, Fin.addCases_right] <;> rfl
      | _ => rfl
  exact hinv.injective

private theorem lineCoord_of_root {r : Rt} {l : JL} (h : rootLine r = l) :
    lineCoord l = (coreLabel (bookRoot r), 0) := by
  subst l
  cases r <;> rfl

private theorem template_inc (p : JP) (l : JL) :
    incJ p l → template.Adj (pointCoord p).1 (lineCoord l).1 := by
  cases p with
  | port p a =>
    cases l with
    | old l => exact fun h ↦ h.1
    | bookB r i => exact False.elim
    | _ => exact fun h ↦ congrArg Sum.inl h.1
  | hub r =>
    cases l with
    | bookB s j =>
      intro h
      change r = s at h
      subst s
      cases j using Fin.addCases (m := 7) (n := 7) <;>
        simp only [pointCoord, lineCoord, Fin.addCases_left, Fin.addCases_right] <;> rfl
    | _ =>
      intro h
      rw [lineCoord_of_root (r := r) h]
      rfl
  | bookA r i =>
    cases l with
    | bookB s j =>
      rintro ⟨hs, hi⟩
      subst s
      subst j
      cases i using Fin.addCases (m := 7) (n := 7) <;>
        simp only [pointCoord, lineCoord, Fin.addCases_left, Fin.addCases_right] <;> rfl
    | _ =>
      intro h
      rw [lineCoord_of_root (r := r) h]
      cases i using Fin.addCases (m := 7) (n := 7) <;>
        simp only [pointCoord, Fin.addCases_left, Fin.addCases_right] <;> rfl

private theorem in_template : J ⊑ eightClone template := by
  refine ⟨⟨⟨Sum.elim pointCoord lineCoord, ?_⟩, coord_injective⟩⟩
  rintro (p|l) (q|m) h
  · exact False.elim h
  · exact template_inc p m h
  · exact (template_inc q l h).symm
  · exact False.elim h

private theorem eightClone_mono {A V : Type*} {G : SimpleGraph A} {F : SimpleGraph V}
    (h : G ⊑ F) : eightClone G ⊑ eightClone F := by
  obtain ⟨f⟩ := h
  let g : A × Fin 8 ↪ V × Fin 8 := f.toEmbedding.prodMap (.refl _)
  refine ⟨⟨⟨g, ?_⟩, g.injective⟩⟩
  intro u v huv
  exact f.toHom.map_adj (show G.Adj u.1 v.1 from huv)

/-- A copy of `B` in a graph of sufficiently high degree on its nonisolated support
extends to an injective copy of `J` in its eight-clone. -/
theorem clone_complete {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ v, (∃ w, F.Adj v w) → 10000 ≤ F.degree v) (hB : B ⊑ F) : J ⊑ eightClone F :=
  in_template.trans (eightClone_mono (template_contained F hdeg hB))

end E713
