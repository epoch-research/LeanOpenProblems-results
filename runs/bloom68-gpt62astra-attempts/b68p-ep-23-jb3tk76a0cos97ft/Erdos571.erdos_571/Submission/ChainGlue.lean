import Submission.ChainWord

/-!
# Unions, restrictions and pasting of actual clean copies

A power name is `(none,role)` for a shared root, `(some slice,role)` otherwise.
It does not involve a proof of membership in the current piece. `Live` says
exactly which names exist (including shared roots at power zero). `Placement`
is equivalent to an ordinary non-induced copy of `Erdos571Clean.cleanPower`.
It is convenient for joining pieces with different supports.
-/
namespace E571.Chain.Piece
open Finset SimpleGraph Erdos571Clean

@[simp] theorem verts_union (S T : Piece) (k : ℕ) : (S ∪ T).verts k = S.verts k ∪ T.verts k := by
  ext; simp only [mem_verts,mem_union]; grind

@[simp] theorem verts_empty (k : ℕ) : (∅ : Piece).verts k = ∅ := by simp [verts]

theorem verts_mono {S T : Piece} (h : S ⊆ T) (k : ℕ) : S.verts k ⊆ T.verts k := by
  intro x hx; obtain ⟨s,hs,d,hd,rfl⟩ := mem_verts.mp hx; exact point_mem (h hs) hd

theorem Step.mono {S T : Piece} {k : ℕ} {x y : Role} (a : Step S k x y) (h : S ⊆ T) : Step T k x y := by
  obtain ⟨s,hs,d,hd,h₁,h₂⟩ := a; exact ⟨s,h hs,d,hd,h₁,h₂⟩

/-- Label-preserving inclusion of one unpowered test, even when its root
set is *not* the restriction of the larger test's roots. -/
def inclusion {S T : Piece} (h : S ⊆ T) (k : ℕ) : (S.graph k).Copy (T.graph k) where
  toHom := ⟨fun v => ⟨v.val,verts_mono h k v.property⟩,by
    rintro u v (a|a); exacts [Or.inl (a.mono h),Or.inr (a.mono h)]⟩
  injective' := fun _ _ he => Subtype.ext (congrArg (fun v : T.Vertex k => v.val) he)

abbrev Name (t : ℕ) := Option (Fin t) × Role

variable {V : Type*} {G : SimpleGraph V} {S T : Piece} {k t q : ℕ} {r : Role → Prop}

def stamp (r : Role → Prop) [DecidablePred r] (i : Fin t) (v : Role) : Name t :=
  (if r v then none else some i, v)

@[simp] theorem stamp_snd [DecidablePred r] (i : Fin t) (v : Role) : (stamp r i v).2 = v := rfl

def Live (S : Piece) (k : ℕ) (r : Role → Prop) {t : ℕ} (p : Name t) :=
  p.2 ∈ S.verts k ∧ (p.1 = none ↔ r p.2)
instance (p : Name t) [DecidablePred r] : Decidable (Live S k r p) := instDecidableAnd

theorem stamp_live [DecidablePred r] (i : Fin t) {v : Role} (hv : v ∈ S.verts k) : Live S k r (stamp r i v) := by
  refine ⟨hv,?_⟩; by_cases h : r v <;> simp [stamp,h]

@[simp] theorem live_union {p : Name t} : Live (S ∪ T) k r p ↔ Live S k r p ∨ Live T k r p := by
  simp only [Live,verts_union,mem_union,or_and_right]

theorem Live.mono {p : Name t} (a : Live S k r p) (h : S ⊆ T) : Live T k r p := ⟨verts_mono h k a.1,a.2⟩

/-- Ambient name of an ordinary clean-power vertex. -/
def name [DecidablePred r] : RootPowerVertex (S.roots k r) t → Name t
  | .inl v => (none,v.val.val)
  | .inr (i,v) => (some i,v.val.val)

@[simp] theorem name_slice [DecidablePred r] (i : Fin t) (v : S.Vertex k) :
    name (rootSlice (S.roots k r) i v) = stamp r i v.val := by
  by_cases h : r v.val <;> simp [rootSlice,h,name,stamp]

@[simp] theorem name_snd [DecidablePred r] (v : RootPowerVertex (S.roots k r) t) :
    (name v).2 = (rootForget v).val := by cases v <;> rfl

theorem name_live [DecidablePred r] (v : RootPowerVertex (S.roots k r) t) : Live S k r (name v) := by
  cases v with
  | inl v => exact ⟨v.val.property,by simp only [name,true_iff]; exact mem_roots.mp v.property⟩
  | inr p => exact ⟨p.2.val.property,by simp only [name,Option.some_ne_none,false_iff]; exact fun h => p.2.property (mem_roots.mpr h)⟩

def decode [DecidablePred r] (p : Name t) (hp : Live S k r p) : RootPowerVertex (S.roots k r) t :=
  match p,hp with
  | (none,x), h => .inl ⟨⟨x,h.1⟩,mem_roots.mpr (h.2.mp rfl)⟩
  | (some i,x), h => .inr (i,⟨⟨x,h.1⟩,fun he => Option.some_ne_none i (h.2.mpr (mem_roots.mp he))⟩)

@[simp] theorem name_decode [DecidablePred r] (p : Name t) (hp : Live S k r p) : name (decode p hp) = p := by
  rcases p with ⟨_|i,x⟩ <;> rfl
@[simp] theorem decode_name [DecidablePred r] (v : RootPowerVertex (S.roots k r) t) : decode (name v) (name_live v) = v := by
  cases v <;> rfl

theorem name_injective [DecidablePred r] : Function.Injective (@name S k t r _) := by
  intro v w he; simpa using (show decode (name v) (name_live v) = decode (name w) (name_live w) by simp [he])

@[simp] theorem decode_stamp [DecidablePred r] (i : Fin t) (v : S.Vertex k) :
    decode (stamp r i v.val) (stamp_live i v.property) = rootSlice (S.roots k r) i v :=
  name_injective (by rw [name_decode,name_slice])

/-- A partial injective labelling of exactly the supported power names. Values
off support are immaterial. There is one edge condition per strand position. -/
structure Placement (G : SimpleGraph V) (S : Piece) (k : ℕ) (r : Role → Prop) [DecidablePred r] (t : ℕ) where
  get : Name t → V
  clean : Set.InjOn get {p | Live S k r p}
  edge : ∀ (i : Fin t) (s : Strand), s ∈ S → ∀ d < s.len k,
    G.Adj (get (stamp r i (s.point k d))) (get (stamp r i (s.point k (d+1))))

namespace Placement
variable [DecidablePred r]

def toCopy (f : Placement G S k r t) : (S.Power k r t).Copy G where
  toHom := ⟨fun v => f.get (name v),by
    rintro _ _ ⟨i,v,w,h,rfl,rfl⟩; simp only [name_slice]
    rcases h with ⟨s,hs,d,hd,hv,hw⟩|⟨s,hs,d,hd,hw,hv⟩ <;> rw [← hv,← hw]
    · exact f.edge i s hs d hd
    · exact (f.edge i s hs d hd).symm⟩
  injective' := fun v w he => name_injective (f.clean (name_live v) (name_live w) he)

open scoped Classical in
noncomputable def ofCopy [Nonempty V] (f : (S.Power k r t).Copy G) : Placement G S k r t where
  get p := if h : Live S k r p then f (decode p h) else Classical.arbitrary V
  clean := by
    intro p hp q hq he; change Live S k r p at hp; change Live S k r q at hq
    simp only [dif_pos hp,dif_pos hq] at he
    simpa using congrArg name (f.injective he)
  edge := by
    intro i s hs d hd
    let v := pos s hs d hd.le; let w := pos s hs (d+1) hd
    change G.Adj (if _ : Live S k r (stamp r i v.val) then _ else _) (if _ : Live S k r (stamp r i w.val) then _ else _)
    simp only [dif_pos (stamp_live i v.property),dif_pos (stamp_live i w.property)]
    change G.Adj (f (decode (stamp r i v.val) _)) (f (decode (stamp r i w.val) _))
    rw [decode_stamp i v,decode_stamp i w]
    exact f.toHom.map_adj ⟨i,v,w,adj_pos hs hd,rfl,rfl⟩

theorem nonempty_iff [Nonempty V] : Nonempty (Placement G S k r t) ↔ S.Power k r t ⊑ G :=
  ⟨Nonempty.map toCopy, Nonempty.map ofCopy⟩

def restrict (f : Placement G T k r t) (h : S ⊆ T) : Placement G S k r t where
  get := f.get
  clean := f.clean.mono (fun _ hp => Live.mono hp h)
  edge i s hs := f.edge i s (h hs)

/-- Selection and reordering of slices, including from a larger satellite power. -/
def select (f : Placement G S k r q) (e : Fin t ↪ Fin q) : Placement G S k r t where
  get p := f.get (p.1.map e,p.2)
  clean := by
    have live (p : Name t) (hp : Live S k r p) : Live S k r (p.1.map e,p.2) :=
      ⟨hp.1,by simpa using hp.2⟩
    intro x hx y hy he; have hh := f.clean (live x hx) (live y hy) he
    exact Prod.ext (Option.map_injective e.injective (congrArg Prod.fst hh)) (congrArg (fun p : Name q => p.2) hh)
  edge := by intro i s hs d hd; simpa [stamp,apply_ite] using f.edge (e i) s hs d hd

/-- Compatibility on the intersection *and* avoidance of all unintended
cross-piece collisions. These are conditions on images, not extra edges. -/
structure Matches (f : Placement G S k r t) (g : Placement G T k r t) : Prop where
  agree : ∀ p, Live S k r p → Live T k r p → f.get p = g.get p
  separate : ∀ p, Live S k r p → ∀ q, Live T k r q → f.get p = g.get q → p = q

def paste (f : Placement G S k r t) (g : Placement G T k r t) (p : Name t) : V :=
  if p.2 ∈ S.verts k then f.get p else g.get p

theorem paste_left (f : Placement G S k r t) (g : Placement G T k r t) {p : Name t}
    (h : Live S k r p) : f.paste g p = f.get p := if_pos h.1

theorem paste_right {f : Placement G S k r t} {g : Placement G T k r t} (m : f.Matches g) {p : Name t}
    (h : Live T k r p) : f.paste g p = g.get p := by
  unfold paste; split_ifs with hs; exacts [m.agree p ⟨hs,h.2⟩ h,rfl]

/-- Pasting produces a non-induced copy of the actual union power. In
particular, use the **permanent** shared names when pasting fresh tiles. -/
def glue (f : Placement G S k r t) (g : Placement G T k r t) (m : f.Matches g) : Placement G (S ∪ T) k r t where
  get := f.paste g
  clean := by
    intro p hp q hq he
    rcases live_union.mp hp with hp|hp <;> rcases live_union.mp hq with hq|hq
    · rw [paste_left _ _ hp,paste_left _ _ hq] at he; exact f.clean hp hq he
    · rw [paste_left _ _ hp,paste_right m hq] at he; exact m.separate p hp q hq he
    · rw [paste_right m hp,paste_left _ _ hq] at he; exact (m.separate q hq p hp he.symm).symm
    · rw [paste_right m hp,paste_right m hq] at he; exact g.clean hp hq he
  edge := by
    intro i s hs d hd; rcases mem_union.mp hs with hs|hs
    · rw [paste_left _ _ (stamp_live i (point_mem hs hd.le)),paste_left _ _ (stamp_live i (point_mem hs hd))]
      exact f.edge i s hs d hd
    · rw [paste_right m (stamp_live i (point_mem hs hd.le)),paste_right m (stamp_live i (point_mem hs hd))]
      exact g.edge i s hs d hd

def Oriented {n : ℕ} {H : Host n} (f : Placement H.G S k r t) (b : Bool) :=
  ∀ p, Live S k r p → H.side (f.get p) = side k b p.2

theorem Oriented.glue {n : ℕ} {H : Host n} {f : Placement H.G S k r t} {g : Placement H.G T k r t}
    {b : Bool} (hf : Oriented (H := H) f b) (hg : Oriented (H := H) g b) (m : f.Matches g) : Oriented (H := H) (f.glue g m) b := by
  intro p hp; change H.side (f.paste g p) = _
  rcases live_union.mp hp with h|h
  · rw [paste_left f g h]; exact hf p h
  · rw [paste_right m h]; exact hg p h

/-- The exact sliced-copy criterion. No identification of outside cores across
slices follows just because they were roots in a *test*. -/
noncomputable def ofSlices [Nonempty V] (ht : 0 < t) (f : Fin t → (S.graph k).Copy G)
    (clean : ∀ i j (v w : S.Vertex k), f i v = f j w ↔ v = w ∧ (i = j ∨ r v.val)) : Placement G S k r t := by
  classical
  let get (z : RootPowerVertex (S.roots k r) t) := match z with
    | .inl v => f ⟨0,ht⟩ v.val
    | .inr (i,v) => f i v.val
  have atSlice (i : Fin t) (v : S.Vertex k) : get (rootSlice (S.roots k r) i v) = f i v := by
    by_cases h : r v.val
    · simpa [rootSlice,h,get] using (clean ⟨0,ht⟩ i v v).mpr ⟨rfl,Or.inr h⟩
    · simp [rootSlice,h,get]
  apply ofCopy
  refine ⟨⟨get,?_⟩,?_⟩
  · rintro _ _ ⟨i,v,w,h,rfl,rfl⟩; rw [atSlice,atSlice]; exact (f i).toHom.map_adj h
  · rintro (v|⟨i,v⟩) (w|⟨j,w⟩) he
    · exact congrArg Sum.inl (Subtype.ext ((clean ..).mp he).1)
    · exact (w.property (((clean ..).mp he).1 ▸ v.property)).elim
    · exact (v.property (((clean ..).mp he).1.symm ▸ w.property)).elim
    · obtain ⟨hv,hh⟩ := (clean ..).mp he
      exact congrArg Sum.inr (Prod.ext (hh.resolve_right (fun h => v.property (mem_roots.mpr h))) (Subtype.ext hv))

end Placement
end E571.Chain.Piece
