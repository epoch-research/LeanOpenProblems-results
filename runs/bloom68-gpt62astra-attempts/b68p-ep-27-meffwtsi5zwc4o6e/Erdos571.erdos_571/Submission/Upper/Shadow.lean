import Submission.Upper.MomWalks

/-! # Extracting an expanded shadow graph

Count conflicts inside one layered family, pack paths with no conflicts, and
use their actual vertices in the host graph to realize the expansion. -/
namespace TuranLift
namespace ShadowProof
open Finset Function MomProof SimpleGraph
open scoped Classical

private abbrev Path (V : Type) (h : ℕ) := Word V (h+3)
private abbrev Pos (h : ℕ) := Fin (h+4)
private abbrev loPos (h : ℕ) : Pos h := ⟨1, by omega⟩
private abbrev hiPos (h : ℕ) : Pos h := ⟨h+2, by omega⟩
private abbrev midPos {h : ℕ} (i : Fin h) : Pos h := ⟨i.val+2, by omega⟩
private abbrev hubs {V : Type} {h : ℕ} (p : Path V h) := (p (loPos h), p (hiPos h))

private structure Family {V : Type} [Fintype V] {h : ℕ} (G : SimpleGraph V) (M : ℕ)
    (S : Finset (Path V h)) (x y : V) (col : V → Pos h) : Prop where
  good : ∀ p ∈ S, GoodPath G (h+1) M p
  first : ∀ p ∈ S, p 0 = x
  last : ∀ p ∈ S, p (Fin.last _) = y
  color : ∀ p ∈ S, ∀ i, col (p i) = i

section Cut
variable {V : Type} {n : ℕ}

/-- Restriction including both specified positions. -/
private def cut (i j : Fin (n+1)) (hij : i ≤ j) (p : Word V n) : Word V (j.val-i.val) :=
  seg p i.val (j.val-i.val) (by have : i.val ≤ j.val := hij; omega)

private theorem cut_mem [Fintype V] {G : SimpleGraph V} {p : Word V n} (hw : WalkOK G p)
    (i j : Fin (n+1)) (hij : i ≤ j) : cut i j hij p ∈ walks G (j.val-i.val) (p i) (p j) := by
  apply mem_walks_iff.mpr
  refine ⟨seg_ok p hw _ _ _, rfl, congrArg p (Fin.ext ?_)⟩
  change i.val + (j.val-i.val) = j.val
  have : i.val ≤ j.val := hij
  omega

private theorem read_cut {p q : Word V n} {i j : Fin (n+1)} {hij : i ≤ j}
    (he : cut i j hij p = cut i j hij q) (t : Fin (n+1)) (hi : i ≤ t) (hj : t ≤ j) : p t = q t := by
  have hit : i.val ≤ t.val := hi
  have htj : t.val ≤ j.val := hj
  let u : Fin (j.val-i.val+1) := ⟨t.val-i.val, by omega⟩
  have idx : i.val + u.val = t.val := by dsimp [u]; omega
  simpa only [cut, seg, MomProof.get, idx] using congrFun he u

end Cut

section Count
variable {V : Type} [Fintype V] {G : SimpleGraph V} {h M : ℕ} {S : Finset (Path V h)}
  {x y : V} {col : V → Pos h} (F : Family G M S x y col)
include F

/-- For an ordered pair of hubs the intervening walk determines the whole
path: only the two already fixed pivots lie outside the walk. -/
private theorem hub_count {p : Path V h} (hp : p ∈ S) :
    (S.filter fun q => hubs q = hubs p).card ≤ M := by
  have hij : loPos h ≤ hiPos h := by change 1 ≤ h+2; omega
  let U := walks G ((hiPos h).val-(loPos h).val) (p (loPos h)) (p (hiPos h))
  have bound : U.card ≤ M := (F.good p hp).2.2 _ _ hij (by change h+2-1 ≤ h+1; omega)
  refine le_trans ?_ bound
  apply card_le_card_of_injOn (cut (loPos h) (hiPos h) hij)
  · intro q hq
    obtain ⟨hq,e⟩ := mem_filter.mp hq
    have h1 : q (loPos h) = p (loPos h) := congrArg Prod.fst e
    have h2 : q (hiPos h) = p (hiPos h) := congrArg Prod.snd e
    change cut _ _ hij q ∈ U
    simpa only [U, ← h1, ← h2] using cut_mem (F.good q hq).1 _ _ hij
  · intro q hq r hr e
    have hqS := (mem_filter.mp hq).1
    have hrS := (mem_filter.mp hr).1
    funext t
    by_cases hz : t.val = 0
    · have ht : t = 0 := Fin.ext hz
      simpa only [ht] using (F.first q hqS).trans (F.first r hrS).symm
    by_cases hl : t.val = h+3
    · have ht : t = Fin.last (h+3) := Fin.ext hl
      simpa only [ht] using (F.last q hqS).trans (F.last r hrS).symm
    exact read_cut e t (by change 1 ≤ t.val; omega) (by change t.val ≤ h+2; omega)

/-- Fix a middle vertex. Both pieces from that vertex to the pivots are short
windows of a good path through it, and the pair of pieces determines a path. -/
private theorem middle_count {p : Path V h} (hp : p ∈ S) (i : Fin h) :
    (S.filter fun q => q (midPos i) = p (midPos i)).card ≤ M^2 := by
  let a : Pos h := 0
  let b := midPos i
  let z := Fin.last (h+3)
  have hab : a ≤ b := Fin.zero_le _
  have hbz : b ≤ z := Fin.le_last _
  let L := walks G (b.val-a.val) (p a) (p b)
  let R := walks G (z.val-b.val) (p b) (p z)
  have hL : L.card ≤ M := (F.good p hp).2.2 _ _ hab (by change i.val+2-0 ≤ h+1; omega)
  have hR : R.card ≤ M := (F.good p hp).2.2 _ _ hbz (by change h+3-(i.val+2) ≤ h+1; omega)
  calc
    _ ≤ (L ×ˢ R).card := by
      apply card_le_card_of_injOn (fun q => (cut a b hab q, cut b z hbz q))
      · intro q hq
        obtain ⟨hq,e⟩ := mem_filter.mp hq
        have ha : q a = p a := (F.first q hq).trans (F.first p hp).symm
        have hz : q z = p z := (F.last q hq).trans (F.last p hp).symm
        have hb : q b = p b := e
        exact mem_product.mpr ⟨by simpa only [L, ← ha, ← hb] using cut_mem (F.good q hq).1 a b hab,
          by simpa only [R, ← hb, ← hz] using cut_mem (F.good q hq).1 b z hbz⟩
      · intro q _ r _ e
        funext t
        rcases le_total t b with ht | ht
        · exact read_cut (hij := hab) (congrArg Prod.fst e) t (Fin.zero_le _) ht
        · exact read_cut (hij := hbz) (congrArg Prod.snd e) t ht (Fin.le_last _)
    _ = L.card * R.card := card_product ..
    _ ≤ M^2 := by rw [sq]; exact Nat.mul_le_mul hL hR

/-- Layer colors already rule out middle collisions at *different* positions. -/
private def clash (p q : Path V h) : Prop := hubs q = hubs p ∨ ∃ i : Fin h, q (midPos i) = p (midPos i)

private theorem clash_count {p : Path V h} (hp : p ∈ S) :
    (S.filter (clash p)).card ≤ M + h*M^2 := by
  let H := S.filter fun q => hubs q = hubs p
  let B (i : Fin h) := S.filter fun q => q (midPos i) = p (midPos i)
  have cover : S.filter (clash p) ⊆ H ∪ univ.biUnion B := by
    intro q hq
    obtain ⟨hq, hq'⟩ := mem_filter.mp hq
    rcases hq' with e | ⟨i, e⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,e⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hq,e⟩⟩)
  have hm := univ.card_biUnion_le_card_mul B (M^2) (fun i _ => middle_count F hp i)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add (hub_count F hp) (by simpa using hm)))

end Count

/-- A maximum-cardinality separated subfamily covers the entire family by
its conflict neighborhoods; counting that cover gives the packing bound. -/
private theorem pack {A : Type} (S : Finset A) (r : A → A → Prop) (rr : ∀ a, r a a)
    (rs : ∀ a b, r a b → r b a) (c : ℕ) (bound : ∀ a ∈ S, (S.filter (r a)).card ≤ c) :
    ∃ T ⊆ S, (∀ p ∈ T, ∀ q ∈ T, r p q → p = q) ∧ S.card ≤ c*T.card := by
  let fam : Finset (Finset A) := S.powerset.filter fun T : Finset A => (T : Set A).Pairwise (fun a b => ¬r a b)
  obtain ⟨T,hT,hmax⟩ := fam.exists_max_image card ⟨∅, by simp [fam]⟩
  obtain ⟨hTs, sep⟩ := mem_filter.mp hT
  have hsub := mem_powerset.mp hTs
  let N (a : A) := S.filter (r a)
  have cover : S ⊆ T.biUnion N := by
    intro q hq
    by_contra miss
    have no (p : A) (hp : p ∈ T) : ¬r p q := fun e =>
      miss (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hq,e⟩⟩)
    have fresh : q ∉ T := fun h => no q h (rr q)
    have he : insert q T ∈ fam := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hq hsub), ?_⟩
      rw [coe_insert, Set.pairwise_insert]
      exact ⟨sep, fun p hp _ => ⟨fun e => no p hp (rs _ _ e), no p hp⟩⟩
    simpa only [card_insert_of_notMem fresh, Nat.not_succ_le_self] using hmax _ he
  refine ⟨T, hsub, fun p hp q hq e => by_contra fun hn => sep hp hq hn e, ?_⟩
  exact (card_le_card cover).trans ((T.card_biUnion_le_card_mul N c (fun p hp => bound p (hsub hp))).trans_eq (mul_comm ..))

section Place
variable {V : Type} {h : ℕ} {H : Finset V} {T : Finset (Path V h)}

private def pivot (x y : V) : Bool → V | false => x | true => y
private def interior (u : ↥T × Fin h) : V := u.1.val (midPos u.2)
private def place (x y : V) : EV (↥H) (↥T) h → V :=
  Sum.elim (pivot x y) (Sum.elim Subtype.val interior)

/-- Colors separate the three sorts of vertices. Within the middle sort,
they recover the position and the packing recovers the edge. -/
private theorem place_inj (x y : V) (col : V → Pos h) (cx : col x = 0) (cy : col y = Fin.last _)
    (cw : ∀ w : H, col w.val = loPos h ∨ col w.val = hiPos h)
    (cp : ∀ e : T, ∀ i, col (e.val i) = i) (uniq : ∀ e d : T, clash e.val d.val → e = d) :
    Injective (place (H := H) (T := T) x y) := by
  let role (v : V) := (col v).val
  have rx : role x = 0 := congrArg Fin.val cx
  have ry : role y = h+3 := congrArg Fin.val cy
  have xy : x ≠ y := by intro e; have := congrArg role e; omega
  have pi : Injective (pivot x y) := by
    intro b c e
    cases b <;> cases c <;> first | rfl | exact (xy e).elim | exact (xy e.symm).elim
  have rp (b : Bool) : role (pivot x y b) = 0 ∨ role (pivot x y b) = h+3 := by
    cases b
    · exact Or.inl rx
    · exact Or.inr ry
  have rw' (w : H) : role w.val = 1 ∨ role w.val = h+2 :=
    (cw w).imp (congrArg Fin.val) (congrArg Fin.val)
  have rm (u : ↥T × Fin h) : role (interior u) = u.2.val+2 := congrArg Fin.val (cp u.1 (midPos u.2))
  have mi : Injective (interior (T := T)) := by
    rintro ⟨p,i⟩ ⟨q,j⟩ e
    have ep := congrArg role e
    rw [rm, rm] at ep
    have hij : i = j := Fin.ext (by change i.val+2 = j.val+2 at ep; omega)
    subst j
    exact Prod.ext (uniq p q (Or.inr ⟨i,e.symm⟩)) rfl
  have disj (w : H) (u : ↥T × Fin h) : w.val ≠ interior u := by
    intro e
    have := congrArg role e
    have := rw' w
    have := rm u
    have := u.2.isLt
    omega
  apply pi.sumElim (Subtype.val_injective.sumElim mi disj)
  rintro b (w | u) e
  · have eq : role (pivot x y b) = role w.val := congrArg role e
    have := rp b
    have := rw' w
    omega
  · have eq : role (pivot x y b) = role (interior u) := congrArg role e
    have := rp b
    have := rm u
    have := u.2.isLt
    omega

private abbrev strandPos (j : Fin (h+2)) : Pos h := ⟨j.val+1, by omega⟩

private theorem read_strand (x y : V) (P : Pattern (↥H) (↥T)) (e : T)
    (hlo : (P.lo e).val = e.val (loPos h)) (hhi : (P.hi e).val = e.val (hiPos h)) (j : Fin (h+2)) :
    place x y (P.strand h e j) = e.val (strandPos j) := by
  cases j using Fin.cases with
  | zero => exact hlo
  | succ j =>
    cases j using Fin.lastCases with
    | last => simp only [Pattern.strand, chain, Fin.cons_succ, Fin.snoc_last]; exact hhi
    | cast i => simp only [Pattern.strand, chain, Fin.cons_succ, Fin.snoc_castSucc]; rfl

private theorem contains_expansion (G : SimpleGraph V) (P : Pattern (↥H) (↥T)) (x y : V)
    (hlo : ∀ e, (P.lo e).val = e.val (loPos h)) (hhi : ∀ e, (P.hi e).val = e.val (hiPos h))
    (hw : ∀ e : T, WalkOK G e.val) (base : ∀ w : H, G.Adj (pivot x y (P.side w)) w.val)
    (inj : Injective (place (H := H) (T := T) x y)) : P.expanded h ⊑ G := by
  refine ⟨⟨⟨place x y, ?_⟩, inj⟩⟩
  intro v w hvw
  rw [Pattern.expanded, fromEdgeSet_adj] at hvw
  rcases hvw.1 with ⟨w, he⟩ | ⟨⟨e,i⟩, he⟩
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact base w
    · exact (base w).symm
  · have ha : G.Adj (place x y (P.strand h e i.castSucc)) (place x y (P.strand h e i.succ)) := by
      simp only [read_strand x y P e (hlo e) (hhi e)]
      exact hw e ⟨i.val+1, by omega⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ha
    · exact ha.symm

end Place
end ShadowProof

open ShadowProof Finset SimpleGraph in
/-- Retain one path per selected hub pair with disjoint middle interiors.
The two hub classes are contained in the neighborhoods of the two pivots. -/
protected theorem shadowExtraction : TuranLift.ShadowExtraction := by
  classical
  intro h M
  refine ⟨M + h*M^2, ?_⟩
  intro V _ G _ S D hne hLayers hD
  obtain ⟨hgood,x,y,col,hcol⟩ := hLayers
  let F : Family G M S x y col := ⟨hgood, fun p hp => (hcol p hp).1,
    fun p hp => (hcol p hp).2.1, fun p hp => (hcol p hp).2.2⟩
  have symm (p q : Fin (h+4) → V) (he : clash p q) : clash q p := by
    rcases he with e | ⟨i,e⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨i,e.symm⟩
  obtain ⟨T, hT, hsep, hsize⟩ := pack S clash (fun _ => Or.inl rfl) symm _ (fun p hp => clash_count F hp)
  have uniq (e d : T) : clash e.val d.val → e = d := fun he =>
    Subtype.ext (hsep _ e.property _ d.property he)
  have cp (e : T) (i : Pos h) := F.color e.val (hT e.property) i
  let L := T.image (fun p => p (loPos h))
  let R := T.image (fun p => p (hiPos h))
  let H := L ∪ R
  have leftInfo (v : V) (hv : v ∈ L) : G.Adj x v ∧ col v = loPos h := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    have ha : G.Adj (p 0) (p (loPos h)) := (F.good p (hT hp)).1 0
    exact ⟨F.first p (hT hp) ▸ ha, F.color p (hT hp) _⟩
  have rightInfo (v : V) (hv : v ∈ R) : G.Adj y v ∧ col v = hiPos h := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    have ha : G.Adj (p (Fin.last _)) (p (hiPos h)) := ((F.good p (hT hp)).1 (Fin.last (h+2))).symm
    exact ⟨F.last p (hT hp) ▸ ha, F.color p (hT hp) _⟩
  have info (w : H) := (mem_union.mp w.property).imp (leftInfo w.val) (rightInfo w.val)
  have hL : L.card ≤ D := (card_le_card (show L ⊆ G.neighborFinset x from
    fun v hv => (G.mem_neighborFinset x v).mpr (leftInfo v hv).1)).trans (hD x)
  have hR : R.card ≤ D := (card_le_card (show R ⊆ G.neighborFinset y from
    fun v hv => (G.mem_neighborFinset y v).mpr (rightInfo v hv).1)).trans (hD y)
  let P : Pattern (↥H) (↥T) := {
    lo := fun e => ⟨e.val (loPos h), mem_union_left _ (mem_image_of_mem _ e.property)⟩
    hi := fun e => ⟨e.val (hiPos h), mem_union_right _ (mem_image_of_mem _ e.property)⟩
    side := fun w => if col w.val = loPos h then false else true }
  have hiNeLo : hiPos h ≠ loPos h := by intro e; have he := congrArg Fin.val e; change h+2 = 1 at he; omega
  have sideLo (e : T) : P.side (P.lo e) = false := if_pos (cp e _)
  have sideHi (e : T) : P.side (P.hi e) = true := if_neg (fun he => hiNeLo ((cp e _).symm.trans he))
  refine ⟨↥H, ↥T, inferInstance, inferInstance, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro e d eq
    rcases Sym2.eq_iff.mp eq with ⟨el,eh⟩ | ⟨el,_⟩
    · exact uniq e d (Or.inl (Prod.ext (congrArg Subtype.val el.symm) (congrArg Subtype.val eh.symm)))
    · have he := (sideLo e).symm.trans ((congrArg P.side el).trans (sideHi d))
      contradiction
  · intro e
    rw [sideLo, sideHi]; decide
  · rw [Fintype.card_coe]
    exact (card_union_le L R).trans (by omega)
  · simpa only [Fintype.card_coe] using hsize
  · obtain ⟨p,hp⟩ := hne
    have cx : col x = 0 := F.first p hp ▸ F.color p hp 0
    have cy : col y = Fin.last _ := F.last p hp ▸ F.color p hp (Fin.last _)
    apply contains_expansion G P x y (fun _ => rfl) (fun _ => rfl) (fun e => (F.good _ (hT e.property)).1) _
      (place_inj x y col cx cy (fun w => (info w).imp And.right And.right) cp uniq)
    intro w
    change G.Adj (pivot x y (if col w.val = loPos h then false else true)) w.val
    rcases info w with ⟨hadj, hc⟩ | ⟨hadj, hc⟩
    · rw [if_pos hc]; exact hadj
    · rw [if_neg (fun he => hiNeLo (hc.symm.trans he))]; exact hadj

end TuranLift

theorem shadowExtraction : TuranLift.ShadowExtraction := TuranLift.shadowExtraction
