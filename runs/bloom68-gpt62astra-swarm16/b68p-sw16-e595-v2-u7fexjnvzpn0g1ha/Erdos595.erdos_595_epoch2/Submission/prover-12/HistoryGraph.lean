import Submission.GraphInterfaces

/-! # Layered graph of histories

Each history records a batch of clones with distinct keys for each arc. Two selected
clones pointing up through another common stage must use composable arcs. The arc
shift is triangle-free, so no vertex has a triangle of incoming neighbors.
-/
namespace Erdos595.History
universe u

structure Code (I J K : Type u) where
  lo : I
  hi : I
  key : J → K

abbrev Mask (I K : Type u) := I → K
abbrev Slot (I J K : Type u) := Option (Code I J K)
abbrev Obs (I J K : Type u) := J × Code I J K
abbrev Dup (I J K : Type u) := (Obs I J K → ℕ) → Slot I J K

structure Frame (I J K : Type u) where
  main : Mask I K
  spare : I → Mask I K
  agree : ∀ i j, spare i j = main j ↔ j = i
  batch : Mask I K → Slot I J K ↪ Dup I J K

structure V (I J K : Type u) [LT J] where
  lvl : J
  hist : (x : J) → x < lvl → Frame I J K
  mask : Mask I K
  dup : Dup I J K

variable {I J K : Type u} [LinearOrder I] [LinearOrder J]

/-- Recognition of a clone stamp in a frame. The key and the arc of a recognized
clone are unique for its stamp. -/
def Stamp (a : V I J K) (F : Frame I J K) (e : Code I J K) : Prop :=
  a.mask = F.spare e.lo ∧ a.dup = F.batch a.mask (some e)

lemma stamp_unique {a : V I J K} {F : Frame I J K} {e e' : Code I J K}
    (he : Stamp a F e) (he' : Stamp a F e') : e=e' :=
  Option.some.inj ((F.batch a.mask).injective (he.2.symm.trans he'.2))

/-- An upward edge is certified by one of the lower frame's live clones. -/
structure Edge (a b : V I J K) : Prop where
  lt : a.lvl < b.lvl
  coh : ∀ x (hx : x < a.lvl), b.hist x (hx.trans lt) = a.hist x hx
  dec : ∃ e : Code I J K, e.lo < e.hi ∧ Stamp a (b.hist a.lvl lt) e ∧
      (∀ y (h1 : a.lvl < y) (h2 : y < b.lvl), e.key y = (b.hist y h2).main e.hi) ∧
      e.key b.lvl = b.mask e.hi

def graph (I J K : Type u) [LinearOrder I] [LinearOrder J] : SimpleGraph (V I J K) where
  Adj a b := Edge a b ∨ Edge b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => (lt_irrefl _ e.lt)) (fun e => lt_irrefl _ e.lt)⟩

/-- Inside the lower neighborhood of `z`, every upward edge has composable decoded arcs. -/
lemma comp_in_fan {a b z : V I J K} (ab : Edge a b) (az : Edge a z) (bz : Edge b z)
    {e f : Code I J K} (ea : Stamp a (z.hist a.lvl az.lt) e)
    (ea' : ∀ y (hay : a.lvl < y) (hyz : y < z.lvl), e.key y = (z.hist y hyz).main e.hi)
    (fb : Stamp b (z.hist b.lvl bz.lt) f) : e.hi = f.lo := by
  obtain ⟨g, _, hg, _, hgb⟩ := ab.dec
  have hsg : Stamp a (z.hist a.lvl az.lt) g := (bz.coh _ ab.lt) ▸ hg
  have eq := stamp_unique hsg ea
  subst g
  apply ((z.hist b.lvl bz.lt).agree _ _).mp
  calc
    _ = b.mask e.hi := congrFun fb.1.symm _
    _ = e.key b.lvl := hgb.symm
    _ = _ := ea' b.lvl ab.lt bz.lt

lemma noUpFour {a b c d : V I J K} (ab : Edge a b) (ac : Edge a c) (ad : Edge a d)
    (bc : Edge b c) (bd : Edge b d) (cd : Edge c d) : False := by
  obtain ⟨e, _, he, he', _⟩ := ad.dec
  obtain ⟨f, hf_lt, hf, hf', _⟩ := bd.dec
  obtain ⟨g, _, hg, _, _⟩ := cd.dec
  exact (hf_lt.ne ((comp_in_fan ab ad bd he he' hf).symm.trans
    ((comp_in_fan ac ad cd he he' hg).trans (comp_in_fan bc bd cd hf hf' hg).symm)))

lemma freeFour (I J K : Type u) [LinearOrder I] [LinearOrder J] : (graph I J K).CliqueFree 4 := by
  rw [noFourClique]
  intro a b c d ab ac ad bc bd cd
  change Edge a b ∨ Edge b a at ab
  change Edge a c ∨ Edge c a at ac
  change Edge a d ∨ Edge d a at ad
  change Edge b c ∨ Edge c b at bc
  change Edge b d ∨ Edge d b at bd
  change Edge c d ∨ Edge d c at cd
  have hcyc {p q r : V I J K} (h : Edge p q) (k : Edge q r) (l : Edge r p) : False :=
    l.lt.not_ge (h.lt.trans k.lt).le
  cases ab <;> cases ac <;> cases ad <;> cases bc <;> cases bd <;> cases cd <;>
    solve_by_elim (maxDepth := 8) [noUpFour, hcyc]

end Erdos595.History
