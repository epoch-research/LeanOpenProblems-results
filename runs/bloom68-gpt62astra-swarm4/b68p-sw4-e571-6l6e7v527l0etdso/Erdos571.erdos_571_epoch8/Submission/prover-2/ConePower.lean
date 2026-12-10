import Submission.ApexGraph
import Submission.RootedLower

/-! Rooted powers and the two-apex subdivision. The apices and old roots are
shared between branches; the old nonroots and subdivision vertices are private. -/

open SimpleGraph Function Erdos571.Lower

namespace Erdos571.Apex

variable {R U J : Type}

/-- Forget which branch a vertex of a rooted power came from. -/
def untag : PowerV R U J → R ⊕ U := Sum.map id Prod.snd

@[simp] lemma untag_tag (j : J) (x : R ⊕ U) : untag (tag j x) = x := by
  cases x <;> rfl

variable (S : Skel (R ⊕ U))

/-- The rooted power inherits the side of each template vertex. -/
def Skel.powerSkel (J : Type) : Skel (PowerV R U J) where
  G := power S.G J
  side x := S.side (untag x)
  proper := by
    intro a b h
    obtain ⟨j, x, y, hxy, rfl, rfl⟩ := (power_adj_iff _ _).mp h
    simpa only [untag_tag] using S.proper hxy

@[simp] lemma Skel.powerSkel_G (J : Type) : (S.powerSkel J).G = power S.G J := rfl

@[simp] lemma Skel.powerSkel_side_tag (j : J) (x : R ⊕ U) :
    (S.powerSkel J).side (tag j x) = S.side x := congrArg S.side (untag_tag j x)

/-- The two apices join the old roots in the shared part of the new template. -/
abbrev NewR (R : Type) := Bool ⊕ R

/-- The old nonroots and all subdivision vertices are private in the new template. -/
abbrev NewU (S : Skel (R ⊕ U)) (m : ℕ) := U ⊕ (S.Edge × Fin m)

/-- Permute the four vertex kinds from root/nonroot order to cone order. -/
def Skel.relabel (m : ℕ) : (NewR R ⊕ NewU S m) ≃ S.ConeV m where
  toFun
    | .inl (.inl b) => ax b
    | .inl (.inr r) => tip (.inl r)
    | .inr (.inl u) => tip (.inr u)
    | .inr (.inr (e, i)) => mid e i
  invFun
    | .inl b => .inl (.inl b)
    | .inr (.inl (.inl r)) => .inl (.inr r)
    | .inr (.inl (.inr u)) => .inr (.inl u)
    | .inr (.inr p) => .inr (.inr p)
  left_inv := by rintro ((b | r) | u | ⟨e, i⟩) <;> rfl
  right_inv := by rintro (b | (r | u) | ⟨e, i⟩) <;> rfl

/-- Only old nonroots receive apex edges in the transformed rooted template. -/
def Skel.nextGraph (m : ℕ) : SimpleGraph (NewR R ⊕ NewU S m) :=
  (S.coneOn m (fun x => x.isRight)).comap (S.relabel m)

namespace Skel

/-- A copy of an oriented template edge in branch `j`, with the same orientation. -/
def powerEdge (j : J) (e : S.Edge) : (S.powerSkel J).Edge :=
  ⟨(tag j e.1.1, tag j e.1.2), tag_adj e.2.1 j, (S.powerSkel_side_tag j _).trans e.2.2⟩

/-- Untagging determines the old edge. At least one endpoint is a nonroot,
so its tag also determines the branch. -/
lemma powerEdge_injective (J : Type) (hR : ∀ r s : R, ¬S.G.Adj (.inl r) (.inl s)) :
    Injective (fun p : J × S.Edge => S.powerEdge p.1 p.2) := by
  rintro ⟨j, e⟩ ⟨k, f⟩ h
  have hx : tag j e.1.1 = tag k f.1.1 := congrArg (fun p : (S.powerSkel J).Edge => p.1.1) h
  have hy : tag j e.1.2 = tag k f.1.2 := congrArg (fun p : (S.powerSkel J).Edge => p.1.2) h
  have he : e = f := Subtype.ext (Prod.ext
    (by simpa only [untag_tag] using congrArg untag hx)
    (by simpa only [untag_tag] using congrArg untag hy))
  subst f
  refine Prod.ext ?_ rfl
  have branch {x y : R ⊕ U} (hxy : S.G.Adj x y) (hx : tag j x = tag k x)
      (hy : tag j y = tag k y) : j = k := by
    cases x with
    | inr u => exact congrArg Prod.fst (Sum.inr.inj hx)
    | inl r =>
      cases y with
      | inr v => exact congrArg Prod.fst (Sum.inr.inj hy)
      | inl s => exact (hR r s hxy).elim
  exact branch e.2.1 hx hy

variable {m : ℕ}

/-- Embed a single branch's vertex labels in the cone of the power. -/
private def tagCone (j : J) : S.ConeV m → (S.powerSkel J).ConeV m
  | .inl b => ax b
  | .inr (.inl x) => tip (tag j x)
  | .inr (.inr (e, i)) => mid (S.powerEdge j e) i

private lemma tagCone_pos (j : J) (e : S.Edge) (i : Fin (m + 2)) :
    S.tagCone j (S.pos m e i) = (S.powerSkel J).pos m (S.powerEdge j e) i := by
  refine Fin.cases rfl (fun k => ?_) i
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp only [Fin.succ_last, pos_last]; rfl
  · simp only [pos_mid]; rfl

private lemma tagCone_map (j : J) {attach : R ⊕ U → Prop} {a b : S.ConeV m} :
    (S.coneOn m attach).Adj a b →
      ((S.powerSkel J).cone m).Adj (S.tagCone j a) (S.tagCone j b) := by
  refine S.coneOn_map (S.tagCone j) (fun x _ => ?_) (fun e i => ?_)
  · change ((S.powerSkel J).cone m).Adj (ax (S.side x)) (tip (tag j x))
    rw [← S.powerSkel_side_tag j x]
    exact (S.powerSkel J).apex_adj _ trivial
  · rw [tagCone_pos, tagCone_pos]
    exact (S.powerSkel J).step_adj _ _ _

/-- Combine the single-branch maps, sharing the apices and the tips of old roots. -/
private def nextPowerMap (m : ℕ) : PowerV (NewR R) (NewU S m) J → (S.powerSkel J).ConeV m
  | .inl (.inl b) => ax b
  | .inl (.inr r) => tip (.inl r)
  | .inr (j, .inl u) => tip (.inr (j, u))
  | .inr (j, .inr (e, i)) => mid (S.powerEdge j e) i

private lemma nextPowerMap_tag (j : J) (x : NewR R ⊕ NewU S m) :
    S.nextPowerMap m (tag j x) = S.tagCone j (S.relabel m x) := by
  rcases x with (b | r) | u | ⟨e, i⟩ <;> rfl

private lemma nextPowerMap_injective (m : ℕ) (J : Type)
    (hR : ∀ r s : R, ¬S.G.Adj (.inl r) (.inl s)) : Injective (S.nextPowerMap (J := J) m) := by
  have he (j k : J) (e f : S.Edge) : S.powerEdge j e = S.powerEdge k f ↔ j = k ∧ e = f := by
    simpa only [Prod.mk.injEq] using (S.powerEdge_injective J hR).eq_iff (a := (j, e)) (b := (k, f))
  rintro ((a | r) | ⟨j, u | ⟨e, i⟩⟩) ((b | s) | ⟨k, v | ⟨f, l⟩⟩) <;>
    simp [nextPowerMap, ax, tip, mid, he, and_assoc]

/-- A rooted power of the transformed template is contained in the full cone of
the old power. The root-independence hypothesis ensures that separate private
subdivision vertices do not collapse onto the same tagged edge. -/
theorem power_nextGraph_le_cone (m : ℕ) (J : Type)
    (hR : ∀ r s : R, ¬S.G.Adj (.inl r) (.inl s)) :
    power (S.nextGraph m) J ⊑ (S.powerSkel J).cone m := by
  refine ⟨⟨⟨S.nextPowerMap m, ?_⟩, S.nextPowerMap_injective m J hR⟩⟩
  intro v w h
  obtain ⟨j, x, y, hxy, rfl, rfl⟩ := (power_adj_iff _ _).mp h
  rw [nextPowerMap_tag, nextPowerMap_tag]
  exact S.tagCone_map j hxy

/-- In cone coordinates, the new roots are the apices and the tips of old roots. -/
private def isNewRoot : S.ConeV m → Prop
  | .inl _ => True
  | .inr (.inl x) => x.isLeft
  | .inr (.inr _) => False

private lemma not_forward_of_isNewRoot (hR : ∀ r s : R, ¬S.G.Adj (.inl r) (.inl s))
    {a b : S.ConeV m} (ha : S.isNewRoot a) (hb : S.isNewRoot b) :
    ¬S.forward m (fun x => x.isRight) a b := by
  rintro (⟨x, hx, rfl, rfl⟩ | ⟨e, i, rfl, rfl⟩)
  · exact not_isLeft_and_isRight ⟨hb, hx⟩
  · -- If either end of a forward step is a root, it must be a tip (not a
    -- private mid), hence the corresponding old endpoint must be a root.
    have left (k : Fin (m + 1)) : S.isNewRoot (S.pos m e k.castSucc) → e.1.1.isLeft := by
      refine Fin.cases (fun h => h) (fun l => ?_) k
      simp [Fin.castSucc_succ, isNewRoot, mid]
    have right (k : Fin (m + 1)) : S.isNewRoot (S.pos m e k.succ) → e.1.2.isLeft := by
      refine Fin.lastCases ?_ (fun l => ?_) k
      · simp [isNewRoot, tip]
      · simp [isNewRoot, mid]
    obtain ⟨r, hr⟩ := Sum.isLeft_iff.mp (left i ha)
    obtain ⟨s, hs⟩ := Sum.isLeft_iff.mp (right i hb)
    exact hR r s (by simpa only [hr, hs] using e.2.1)

/-- Root independence is preserved, including in the unsubdivided case `m = 0`. -/
theorem nextGraph_root_independent (m : ℕ) (hR : ∀ r s : R, ¬S.G.Adj (.inl r) (.inl s))
    (r s : NewR R) : ¬(S.nextGraph m).Adj (.inl r) (.inl s) := by
  have hr (q : NewR R) : S.isNewRoot (S.relabel m (.inl q)) := by cases q <;> trivial
  exact not_or.mpr ⟨S.not_forward_of_isNewRoot hR (hr r) (hr s),
    S.not_forward_of_isNewRoot hR (hr s) (hr r)⟩

/-- Every branch is connected to the same root, so the power is connected. -/
theorem powerSkel_connected (J : Type) [Nonempty R] [Nonempty J] (hconn : S.G.Connected) :
    (S.powerSkel J).G.Connected := by
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl r, ?_⟩
  have reach (j : J) (x : R ⊕ U) : (S.powerSkel J).G.Reachable (.inl r) (tag j x) := by
    let f : S.G →g (S.powerSkel J).G := ⟨tag j, fun h => tag_adj h j⟩
    exact (hconn (.inl r) x).map f
  rintro (s | ⟨j, u⟩)
  · exact reach j₀ (.inl s)
  · exact reach j (.inr u)

end Skel
end Erdos571.Apex
