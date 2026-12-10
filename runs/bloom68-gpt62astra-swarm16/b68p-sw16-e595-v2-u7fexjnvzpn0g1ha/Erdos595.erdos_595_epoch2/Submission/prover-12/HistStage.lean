import Submission.HistoryGraph
import Submission.SpareMask
import Submission.RowTest
import Submission.FinishGraph

/-! # Selection of masks and assembly of a coherent history -/
namespace Erdos595.History
noncomputable section
universe u
open Function

/-- A product has a monochromatic section over one coordinate. -/
lemma monoBatch {X P : Type u} (d : (P → X) → P) [Nonempty X] :
    ∃ f : X ↪ (P → X), ∀ x y, d (f x) = d (f y) := by
  classical
  by_contra h
  have miss (p : P) : ∃ x, ∀ v : P→X, d v = p → v p ≠ x := by
    by_contra! hn
    choose t hd ht using hn
    let e : X ↪ (P→X) := ⟨t, fun a b he => (ht a).symm.trans ((congrFun he p).trans (ht b))⟩
    exact h ⟨e,fun a b => (hd a).trans (hd b).symm⟩
  choose m hm using miss
  exact hm (d m) m rfl rfl

variable {I J K : Type u} [LinearOrder I] [LinearOrder J]
abbrev Hist (I J K : Type u) [LT J] (z : J) := (x : J) → x < z → Frame I J K
abbrev Profile (I J : Type u) := J → J → I → ℕ → ℕ → Prop
abbrev Resize (I J K : Type u) :=
  ∀ p : I → Mask I K → Profile I J, ∃ m : Mask I K, ∀ i,
    ∃ w : Mask I K, (∀ j, w j = m j ↔ j=i) ∧ p i w = p i m

variable {z : J} (H : Hist I J K z)
private def oldV {x : J} (hx : x < z) (u : Mask I K) (s : Slot I J K) : V I J K :=
  ⟨x, fun t h => H t (h.trans hx), u, (H x hx).batch u s⟩
private def oldClone {x : J} (hx : x < z) (e : Code I J K) : V I J K :=
  oldV H hx ((H x hx).spare e.lo) (some e)
private def oldRow (c : V I J K → V I J K → ℕ) {x y : J} (hx : x < z) (hy : y < z)
    (e : Code I J K) := c (oldClone H hx e) (oldV H hy ((H y hy).spare e.hi) none)
private def nowV (u : Mask I K) (b : Dup I J K) : V I J K := ⟨z,H,u,b⟩
private def Live (x : J) (e : Code I J K) :=
  ∀ y (_ : x < y) (hy : y < z), e.key y = (H y hy).main e.hi
variable (c : V I J K → V I J K → ℕ)

private theorem chooseBatch (u : Mask I K) :
    ∃ f : Slot I J K ↪ Dup I J K, ∀ {x : J} (hx : x < z) (e : Code I J K) s,
      c (oldClone H hx e) (nowV H u (f s)) = c (oldClone H hx e) (nowV H u (f none)) := by
  classical
  let d (b : Dup I J K) (q : Obs I J K) : ℕ :=
    if h : q.1 < z then c (oldClone H h q.2) (nowV H u b) else 0
  obtain ⟨f,hf⟩ := monoBatch d
  refine ⟨f, fun {x} hx e s => ?_⟩
  simpa only [d, dif_pos hx] using congrFun (hf s none) (x,e)

private def Prof (B : ∀ u : Mask I K, Slot I J K ↪ Dup I J K)
    (j : I) (u : Mask I K) : Profile I J := fun x y i m n =>
  ∃ (hx : x < z) (hy : y < z) (k : J → K),
    Live H x (Code.mk i j k) ∧ k z = u j ∧ oldRow H c hx hy (Code.mk i j k) = m ∧
      c (oldClone H hx (Code.mk i j k)) (nowV H u (B u none)) = n

/-- Contracts on a new frame: colors agree across selected duplicate IDs, and
replacing its spare mask by its main one preserves all two-ray tests. -/
private def Good (F : Frame I J K) : Prop :=
  (∀ u {x : J} (hx : x < z) (e : Code I J K) s,
    c (oldClone H hx e) (nowV H u (F.batch u s)) =
      c (oldClone H hx e) (nowV H u (F.batch u none))) ∧
  ∀ j, Prof H c F.batch j (F.spare j) = Prof H c F.batch j F.main

private theorem next (a : Resize I J K) : ∃ F : Frame I J K, Good H c F := by
  classical
  choose B hB using chooseBatch H c
  obtain ⟨m, w⟩ := a (Prof H c B)
  choose s hs hsp using w
  exact ⟨⟨m,s,hs,B⟩, hB,hsp⟩

variable [WellFoundedLT J] (a : Resize I J K)
private def frames : J → Frame I J K :=
  wellFounded_lt.fix (fun z H => (next (z := z) H c a).choose)

private theorem good (z : J) : Good (z:=z) (fun x _ => frames c a x) c (frames c a z) := by
  have he (y : J) : frames c a y = (next (z:=y) (fun x _ => frames c a x) c a).choose :=
    WellFounded.fix_eq ..
  exact (he z).symm ▸ (next (z:=z) (fun x _ => frames c a x) c a).choose_spec

variable (F : J → Frame I J K)
private def vtx (x : J) (u : Mask I K) (s : Slot I J K) : V I J K :=
  nowV (z:=x) (fun y _ => F y) u ((F x).batch u s)
private def clone (x : J) (e : Code I J K) : V I J K :=
  vtx F x ((F x).spare e.lo) (some e)
private def row (x : J) (i j : I) (t : J → K) (y : J) :=
  c (clone F x ⟨i,j,t⟩) (vtx F y ((F y).spare j) none)
private def ray (x : J) (i j : I) (t : J → K) (y : J) :=
  c (clone F x ⟨i,j,t⟩) (vtx F y (F y).main none)
private abbrev msk (x : J) := (F x).main

private lemma cloneAdj {x z : J} (hx : x < z) (e : Code I J K) (he : e.lo < e.hi)
    (u : Mask I K) (s : Slot I J K)
    (hact : ∀ y (_ : x < y) (_ : y < z), e.key y = (F y).main e.hi) (hz : e.key z = u e.hi) :
    (graph I J K).Adj (clone F x e) (vtx F z u s) :=
  Or.inl ⟨hx, fun _ _ => rfl, e,he,⟨rfl,rfl⟩,hact,hz⟩

private theorem extract
    (hF : ∀ z, Good (z:=z) (fun x _ => F x) c (F z)) (hc : AvoidsTriangles (graph I J K) c) :
    ∃ d : I → I → J → J → ℕ, ∀ ⦃i j k : I⦄, i < j → j < k →
      ∀ ⦃x y z : J⦄, x < y → y < z → d i j x y = d i j x z →
        d i j x z = d j k y z → False := by
  refine RowFinal.exists_noRowFork (msk F) (row c F) (ray c F) ?_ ?_
  · intro z x y hx hy i j hij t hact
    let m := row c F x i j t y
    let n := row c F x i j t z
    have eqmask := (hF z).2 j
    have hmem : Prof (z:=z) (fun x _ => F x) c (F z).batch j ((F z).spare j) x y i m n :=
      ⟨hx,hy,t,fun a hax haz => hact a hax haz.le,
        (hact z hx le_rfl).trans (((F z).agree j j).2 rfl).symm,rfl,rfl⟩
    rw [eqmask] at hmem
    obtain ⟨_, _, t', ha', hz', hr', hn'⟩ := hmem
    refine ⟨t', fun a hax haz => ?_,hr',hn'⟩
    rcases haz.lt_or_eq with hl|rfl
    · exact ha' a hax hl
    · exact hz'
  · intro x y z hxy hyz i j k hij hjk t s ht hs h₁ h₂
    let A := clone F x ⟨i,j,t⟩
    let B := clone F y ⟨j,k,s⟩
    let C := vtx F z (F z).main none
    have hab : (graph I J K).Adj A B :=
      cloneAdj F hxy _ hij _ _ (fun b hb hby => ht b hb (hby.trans hyz).le)
        ((ht y hxy hyz.le).trans (((F y).agree j j).2 rfl).symm)
    have hac : (graph I J K).Adj A C := cloneAdj F (hxy.trans hyz) _ hij _ _
      (fun b hb hbz => ht b hb hbz.le) (ht z (hxy.trans hyz) le_rfl)
    have hbc : (graph I J K).Adj B C := cloneAdj F hyz _ hjk _ _
      (fun b hb hbz => hs b hb hbz.le) (hs z hyz le_rfl)
    have heq : c A B = row c F x i j t y := (hF y).1 _ hxy ⟨i,j,t⟩ _
    exact hc.2 A B C hab hac hbc (heq.trans h₁) ((heq.trans h₁).trans h₂)

/-- There exists a layered history graph satisfying the partition property. -/
theorem exists_history : ∃ (W : Type u) (G : SimpleGraph W),
    G.CliqueFree 4 ∧ ¬ ∃ c : W → W → ℕ, AvoidsTriangles G c := by
  classical
  obtain ⟨θ, ι, hfork⟩ := RowFinal.exists_rowFork.{u}
  let I := ι.ToType
  let J := θ.ToType
  obtain ⟨K, _, hK⟩ := Mask.exists_alphabet I (Profile I J)
  refine ⟨V I J K, graph I J K, freeFour I J K, ?_⟩
  rintro ⟨c,hc⟩
  obtain ⟨d,hd⟩ := extract c (frames c hK) (good c hK) hc
  obtain ⟨i,j,k,x,y,z,hij,hjk,hxy,hyz,h₁,h₂⟩ := hfork d
  exact hd hij hjk hxy hyz h₁ h₂

end
end Erdos595.History
