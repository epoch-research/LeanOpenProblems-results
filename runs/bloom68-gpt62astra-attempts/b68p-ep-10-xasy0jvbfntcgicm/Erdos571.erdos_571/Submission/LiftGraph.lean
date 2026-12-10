import Submission.LiftPacking

/-! The branch graph on the two colored neighborhoods. Each packed path gives a
distinct edge; the edges of a copy of the pattern lift simultaneously, with a
single global decision about which way to read the paths. -/

namespace Erdos571.Lifting

open Function SimpleGraph

variable {X : Type} {G : SimpleGraph X} {k M : ℕ} {col : X → Fin (k+4)} {a b : X}

/-- Only vertices in the two appropriate color classes and neighborhoods are used. -/
abbrev BranchV (G : SimpleGraph X) (k : ℕ) (col : X → Fin (k+4)) (a b : X) :=
  {u : X // G.Adj a u ∧ col u = lp k} ⊕ {v : X // G.Adj b v ∧ col v = rp k}
local notation "Y" => BranchV G k col a b

private def value : Y → X := Sum.elim Subtype.val Subtype.val
private def part : Y → Bool := Sum.elim (fun _ => false) (fun _ => true)
private def apex (a b : X) : Bool → X
  | false => a
  | true => b

private theorem value_inj : Injective (value (G := G) (k := k) (col := col) (a := a) (b := b)) := by
  apply Subtype.val_injective.sumElim Subtype.val_injective
  intro u v he
  have hc : lp k = rp k := (u.property.2.symm.trans (congrArg col he)).trans v.property.2
  have hv := congrArg Fin.val hc
  change 1 = k+2 at hv; omega

private theorem value_color (y : Y) : (col (value y)).val = 1 ∨ (col (value y)).val = k+2 := by
  cases y with
  | inl u => exact Or.inl (congrArg Fin.val u.property.2)
  | inr v => exact Or.inr (congrArg Fin.val v.property.2)

private theorem adj_value (y : Y) : G.Adj (apex a b (part y)) (value y) := by
  cases y with
  | inl u => exact u.property.1
  | inr v => exact v.property.1

variable [Fintype X]
local notation "P" => GoodSeq G k M col a b

/-- The vertex bound uses maximum degree, not the order of the host. -/
theorem branch_card (G : SimpleGraph X) [DecidableRel G.Adj] (k : ℕ) (col : X → Fin (k+4)) (a b : X) :
    Fintype.card (BranchV G k col a b) ≤ G.degree a + G.degree b := by
  have hc (v : X) (j : Fin (k+4)) : Fintype.card {u : X // G.Adj v u ∧ col u = j} ≤ G.degree v := by
    let f (u : {u : X // G.Adj v u ∧ col u = j}) : G.neighborSet v := ⟨u.val, u.property.1⟩
    have hf : Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : G.neighborSet v => z.val) h)
    exact (Fintype.card_le_of_injective f hf).trans_eq (G.card_neighborSet_eq_degree v)
  rw [Fintype.card_sum]; exact Nat.add_le_add (hc a _) (hc b _)

private theorem adj_left (p : P) : G.Adj a (node p (lp k)) := by
  have h := p.val.property (0 : Fin (k+3))
  change G.Adj (p.val.val 0) (node p (lp k)) at h
  rwa [p.property.1] at h

private theorem adj_right (p : P) : G.Adj b (node p (rp k)) := by
  have h := (p.val.property (Fin.last (k+2))).symm
  change G.Adj (p.val.val (Fin.last (k+3))) (node p (rp k)) at h
  rwa [p.property.2.1] at h

private def tag (p : P) : Bool → Y
  | false => .inl ⟨node p (lp k), adj_left p, color_node p _⟩
  | true => .inr ⟨node p (rp k), adj_right p, color_node p _⟩

private theorem part_tag (p : P) (t : Bool) : part (tag p t) = t := by cases t <;> rfl

/-- Put an unordered edge between the branch tags of every selected path. -/
def branchGraph (S : Finset P) : SimpleGraph Y where
  Adj y z := ∃ p : S, ∃ t : Bool, y = tag p.val t ∧ z = tag p.val (!t)
  symm := ⟨by
    rintro y z ⟨p,t,hy,hz⟩; exact ⟨p,!t,hz,by simpa only [Bool.not_not] using hy⟩⟩
  loopless := ⟨by
    rintro y ⟨p,t,hy,hz⟩
    have h := congrArg part (hy.symm.trans hz)
    simp only [part_tag] at h
    cases t <;> contradiction⟩

private theorem branches_inj {S : Finset P} (hs : (S : Set P).Pairwise (fun p q => ¬ Clash p q)) :
    Injective (fun p : S => branches p.val) := by
  intro p q he; apply Subtype.ext; by_contra hn
  exact hs p.property q.property hn (Or.inl he.symm)

/-- Each packed path gives a different unordered edge. -/
theorem packed_edges {S : Finset P} [Fintype (branchGraph S).edgeSet] (hs : (S : Set P).Pairwise (fun p q => ¬ Clash p q)) :
    S.card ≤ (branchGraph S).edgeFinset.card := by
  let f (p : S) : (branchGraph S).edgeFinset := ⟨s(tag p.val false, tag p.val true),
    SimpleGraph.mem_edgeFinset.mpr ((branchGraph S).mem_edgeSet.mpr ⟨p,false,rfl,rfl⟩)⟩
  have hf : Injective f := by
    intro p q he
    rcases Sym2.eq_iff.mp (congrArg (fun z : (branchGraph S).edgeFinset => z.val) he) with h | h
    · exact branches_inj hs (Prod.ext (congrArg value h.1) (congrArg value h.2))
    · exact False.elim (Sum.inl_ne_inr h.1)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

private theorem middle_inj {S : Finset P} (hs : (S : Set P).Pairwise (fun p q => ¬ Clash p q)) :
    Injective (fun z : S × Fin k => node z.1.val (mp z.2)) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ he
  change node p.val (mp i) = node q.val (mp j) at he
  have hc : mp i = mp j := ((color_node p.val _).symm.trans (congrArg col he)).trans (color_node q.val _)
  have hij : i = j := Fin.ext (Nat.add_right_cancel (show i.val+2 = j.val+2 from congrArg Fin.val hc))
  subst j
  have hp : p = q := by
    apply Subtype.ext; by_contra hn
    exact hs p.property q.property hn (Or.inr ⟨i,he.symm⟩)
  cases hp; rfl

private def vertices (S : Finset P) : Bool ⊕ (Y ⊕ (S × Fin k)) → X :=
  Sum.elim (apex a b) (Sum.elim value (fun z => node z.1.val (mp z.2)))

/-- All possible usable vertices of the lifting, indexed without any collisions.
Within a middle color class this uses packing; between roles it only uses colors. -/
private theorem vertices_inj (p₀ : P) {S : Finset P} (hs : (S : Set P).Pairwise (fun p q => ¬ Clash p q)) :
    Injective (vertices S) := by
  have ha : col a = 0 := by simpa only [node, p₀.property.1] using color_node p₀ 0
  have hb : col b = Fin.last (k+3) := by simpa only [node, p₀.property.2.1] using color_node p₀ (Fin.last (k+3))
  have hab : a ≠ b := by
    intro h; have hnum := congrArg Fin.val ((ha.symm.trans (congrArg col h)).trans hb)
    change 0 = k+3 at hnum; omega
  have hap (t : Bool) : (col (apex a b t)).val = 0 ∨ (col (apex a b t)).val = k+3 := by
    cases t
    · exact Or.inl (congrArg Fin.val ha)
    · exact Or.inr (congrArg Fin.val hb)
  have hm (p : S) (i : Fin k) : (col (node p.val (mp i))).val = i.val+2 := congrArg Fin.val (color_node p.val _)
  apply Injective.sumElim (Bool.injective_iff.mpr hab)
  · apply value_inj.sumElim (middle_inj hs)
    rintro y ⟨p,i⟩ he
    have hy := value_color y
    change value y = node p.val (mp i) at he
    rw [he] at hy; have := hm p i; omega
  · intro t z
    have ht := hap t
    rcases z with y | ⟨p,i⟩
    · intro he; change apex a b t = value y at he
      rw [he] at ht; have := value_color y; omega
    · intro he; change apex a b t = node p.val (mp i) at he
      rw [he] at ht; have := hm p i; omega

/-- Increase an index by one, leaving room for endpoints on both sides. -/
private def shift {n : ℕ} (i : Fin n) : Fin (n+2) := ⟨i.val+1, by omega⟩

private def flip {n : ℕ} (s : Bool) (i : Fin n) := if s then i.rev else i
private theorem flip_inj {n : ℕ} (s : Bool) : Injective (flip (n := n) s) := by
  cases s
  · exact injective_id
  · exact Fin.rev_injective

private def straight (p : P) : WalkSeq G (k+1) :=
  ⟨fun j => node p (shift j), fun j => p.val.property ⟨j.val+1, by omega⟩⟩

private def backwards {n : ℕ} (w : WalkSeq G n) : WalkSeq G n :=
  ⟨fun i => w.val i.rev, fun i => by
    change G.Adj (w.val i.castSucc.rev) (w.val i.succ.rev)
    rw [Fin.rev_castSucc, Fin.rev_succ]; exact (w.property i.rev).symm⟩

/-- A branch-to-branch walk, read from the side selected by alignment. -/
private def road (s : Bool) (p : P) : WalkSeq G (k+1) :=
  if s then backwards (straight p) else straight p

private theorem road_first (s : Bool) (p : P) : (road s p).val 0 = value (tag p s) := by
  cases s
  · rfl
  · change node p (shift (0 : Fin (k+2)).rev) = node p (rp k)
    rw [Fin.rev_zero]; rfl

private theorem road_last (s : Bool) (p : P) : (road s p).val (Fin.last (k+1)) = value (tag p (!s)) := by
  cases s
  · rfl
  · change node p (shift (Fin.last (k+1)).rev) = node p (lp k)
    rw [Fin.rev_last]; rfl

private theorem road_mid (s : Bool) (p : P) (i : Fin k) :
    (road s p).val (shift i) = node p (mp (flip s i)) := by
  cases s
  · rfl
  · change node p (shift (shift i).rev) = node p (mp i.rev)
    apply congrArg (node p); apply Fin.ext
    simp only [shift, mp, Fin.val_rev]; omega

private theorem xor_injective (s : Bool) : Injective (Bool.xor s) := by
  apply Bool.injective_iff.mpr; cases s <;> decide

/-- A not-necessarily-induced copy in the branch graph gives the entire hub.
`p₀` supplies the distinct apex colors even if the pattern itself has no edges. -/
theorem hub_of_copy (F : Pat) (ha : F.Aligned) (si : Injective (fun e => (F.l e, F.r e)))
    (p₀ : P) {S : Finset P} (hs : (S : Set P).Pairwise (fun p q => ¬ Clash p q))
    (hin : F.In (branchGraph S)) : HubIn F k G := by
  obtain ⟨f,hf,hadj⟩ := hin
  let c (v : F.V) := part (f v)
  have hc (e : F.E) : c (F.l e) ≠ c (F.r e) := by
    obtain ⟨p,t,h₁,h₂⟩ := hadj e
    dsimp only [c]; rw [h₁,h₂,part_tag,part_tag]; cases t <;> decide
  obtain ⟨s,hal⟩ := ha c hc
  have oriented (e : F.E) : ∃ p : S, f (F.l e) = tag p.val s ∧ f (F.r e) = tag p.val (!s) := by
    obtain ⟨p,t,h₁,h₂⟩ := hadj e
    have ht : t = s := calc
      _ = part (tag p.val t) := (part_tag p.val t).symm
      _ = c (F.l e) := (congrArg part h₁).symm
      _ = s := by rw [hal,F.side_l,Bool.xor_false]
    exact ⟨p, ht ▸ h₁, ht ▸ h₂⟩
  choose path hl hr using oriented
  have hp : Injective path := by
    intro e e' h
    apply si; apply Prod.ext
    · apply hf; rw [hl e, hl e', h]
    · apply hf; rw [hr e, hr e', h]
  let idx := Sum.map (Bool.xor s) (Sum.map f (Prod.map path (flip (n := k) s)))
  let emb : HubV F k → X := vertices S ∘ idx
  have hidx : Injective idx := (xor_injective s).sumMap (hf.sumMap (hp.prodMap (flip_inj s)))
  refine ⟨emb, (vertices_inj p₀ hs).comp hidx, ?_, ?_⟩
  · intro v
    change G.Adj (apex a b (s ^^ F.side v)) (value (f v))
    rw [← hal v]; exact adj_value (f v)
  · have pos (e : F.E) (j : Fin (k+2)) : emb (hubPos F k e j.val) = (road s (path e).val).val j := by
      unfold hubPos
      split_ifs with hz hle
      · have hj : j = 0 := Fin.ext hz
        subst j; change value (f (F.l e)) = _
        rw [hl e]; exact (road_first s (path e).val).symm
      · let i : Fin k := ⟨j.val-1, by omega⟩
        have hij : shift i = j := Fin.ext (by dsimp [shift,i]; omega)
        change node (path e).val (mp (flip s i)) = _
        exact (road_mid s (path e).val i).symm.trans (congrArg (road s (path e).val).val hij)
      · have hj : j = Fin.last (k+1) := Fin.ext (by change j.val = k+1; omega)
        subst j; change value (f (F.r e)) = _
        rw [hr e]; exact (road_last s (path e).val).symm
    intro e j hj
    let i : Fin (k+1) := ⟨j,by omega⟩
    change G.Adj (emb (hubPos F k e i.castSucc.val)) (emb (hubPos F k e i.succ.val))
    rw [pos, pos]; exact (road s (path e).val).property i

end Erdos571.Lifting
