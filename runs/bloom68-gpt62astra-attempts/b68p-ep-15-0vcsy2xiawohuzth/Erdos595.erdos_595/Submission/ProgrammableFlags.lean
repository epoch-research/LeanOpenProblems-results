import Mathlib

/-!
# A partition theorem for tagged branches

A row is a branch with a tag. A token specifies a height, a stem up to that height,
and a function from entries to tags. For differently tagged rows to accept the same
token, its height must be their first split. Thus two tokens of *different heights*
cannot both be accepted by both rows (`height_unique`). At a single height, however,
we can choose a query hitting any family of rows with distinct entries there.

For any labeling `f` of flags, `run` constructs a branch one entry at a time. At
each prefix, save a maximal library of rows no two of which can be hit by one query
with equal color vectors against the earlier libraries. One query can hit the entire
library; its size is therefore bounded by the number of color vectors. Continue through
a fresh entry. The resulting branch, given a fresh tag, has a matching library row at
every height. The outgoing-color-set argument `shift_pair` selects three heights that
give the equal-colored flags in `flag_arrow`.
-/
namespace Programmable595
open Set Function
noncomputable section

/-- One simultaneous query on a transversal bounds a maximal incompatible library. -/
theorem library {R D K : Type} [Inhabited D] (S : Set R) (m g : R → D)
    (h : R → (D → D) → K) : ∃ L : Set R, L ⊆ S ∧ Nonempty (L ↪ K) ∧
      ∀ z ∈ S, (∀ l ∈ L, m l ≠ m z) → (∀ l ∈ L, g l ≠ g z) →
      ∃ l ∈ L, ∃ q : D → D, q (m l) = g l ∧ q (m z) = g z ∧ h l q = h z q := by
  classical
  let matchQ (a b : R) := ∃ q : D → D, q (m a) = g a ∧ q (m b) = g b ∧ h a q = h b q
  let r (a b : R) := m a ≠ m b ∧ g a ≠ g b ∧ ¬matchQ a b
  have rs {a b} (hr : r a b) : r b a := by
    refine ⟨hr.1.symm,hr.2.1.symm,?_⟩
    rintro ⟨q,hb,ha,eq⟩; exact hr.2.2 ⟨q,ha,hb,eq.symm⟩
  obtain ⟨L,hL⟩ := zorn_subset {L : Set R | L ⊆ S ∧ L.Pairwise r} (by
    intro C hC hc
    refine ⟨⋃₀ C, ⟨?_,?_⟩, fun A hA => subset_sUnion_of_mem hA⟩
    · rintro x ⟨A,hA,hx⟩; exact (hC hA).1 hx
    · rintro x ⟨A,hA,hx⟩ y ⟨B,hB,hy⟩ ne
      rcases eq_or_ne A B with rfl|hab
      · exact (hC hA).2 hx hy ne
      rcases hc hA hB hab with ab|ba
      · exact (hC hB).2 (ab hx) hy ne
      · exact (hC hA).2 hx (ba hy) ne)
  obtain ⟨sub,pair⟩ := hL.prop
  have inj : Injective (fun a : L => m a) := by
    intro a b eq; by_contra ne; exact (pair a.2 b.2 (fun hab => ne (Subtype.ext hab))).1 eq
  let q := extend (fun a : L => m a) (fun a : L => g a) (fun _ => default)
  have hit (a : L) : q (m a) = g a := inj.extend_apply _ _ a
  refine ⟨L,sub,⟨⟨fun a => h a q,?_⟩⟩,?_⟩
  · intro a b eq; by_contra ne
    exact (pair a.2 b.2 (fun hab => ne (Subtype.ext hab))).2.2 ⟨q,hit a,hit b,eq⟩
  · intro z hz dm dg; by_contra hm
    have bad (l) (hl : l ∈ L) : r l z := ⟨dm l hl,dg l hl,fun hh => hm ⟨l,hl,hh⟩⟩
    have ins : insert z L ⊆ S ∧ (insert z L).Pairwise r := by
      refine ⟨insert_subset hz sub,?_⟩
      rintro x (rfl|hx) y (rfl|hy) neq
      · exact (neq rfl).elim
      · exact rs (bad y hy)
      · exact bad x hx
      · exact pair hx hy neq
    have hzL : z ∈ L := hL.le_of_ge ins (subset_insert z L) (mem_insert z L)
    exact dm z hzL rfl

structure Row (I D : Type) where
  path : I → D
  tag : D
structure Token (I D : Type) where
  ht : I
  stem : I → D
  qry : D → D

def Hit {I D} [LT I] (r : Row I D) (t : Token I D) :=
  (∀ j < t.ht, r.path j = t.stem j) ∧ t.qry (r.path t.ht) = r.tag

def F {I D} [LT I] (a r : Row I D) (t : Token I D) :=
  a.tag ≠ r.tag ∧ Hit r t ∧ ∃ j < t.ht, a.path j ≠ r.path j

theorem height_unique {I D} [LinearOrder I] {c d : Row I D} (ne : c.tag ≠ d.tag)
    {t v : Token I D} (ct : Hit c t) (dt : Hit d t) (cv : Hit c v) (dv : Hit d v) : t.ht = v.ht := by
  rcases lt_trichotomy t.ht v.ht with lt|eq|gt
  · exact (ne (ct.2.symm.trans ((congrArg t.qry ((cv.1 _ lt).trans (dv.1 _ lt).symm)).trans dt.2))).elim
  · exact eq
  · exact (ne (cv.2.symm.trans ((congrArg v.qry ((ct.1 _ gt).trans (dt.1 _ gt).symm)).trans dv.2))).elim

theorem flag_no_four {I D} [LinearOrder I] (a b c d : Row I D) (t v w : Token I D)
    (ab : F a b t) (ac : F a c t) (ad : F a d t) (bc : F b c v) (bd : F b d v) (cd : F c d w) : False := by
  have eq := height_unique cd.1 ac.2.1 ad.2.1 bc.2.1 bd.2.1
  obtain ⟨j,hj,ne⟩ := bd.2.2
  exact ne ((ab.2.1.1 j (hj.trans_eq eq.symm)).trans (ad.2.1.1 j (hj.trans_eq eq.symm)).symm)

theorem fresh {X Y : Type} (e : X ↪ Y) (f : X → Set Y) : ∃ d, ∀ x, f x ≠ d := by
  by_contra! hs
  let a := (Embedding.ofSurjective f hs).trans e
  exact cantor_injective a a.injective

section Flags
variable (K I : Type) [LinearOrder I] [WellFoundedLT I]
/-- Slot bounds. A common powerset alphabet beyond their disjoint union suffices. -/
def Slots : I → Type := wellFounded_lt.fix (C := fun _ : I => Type)
  (fun i rec => (Σ j : Iio i, rec j.1 j.2) → K)
theorem slots_eq (i : I) : Slots K I i = ((Σ j : Iio i, Slots K I j.1) → K) :=
  WellFounded.fix_eq ..
abbrev Total := Σ i : I, Slots K I i
abbrev Alph := Set (Total K I)
local notation "D" => Alph K I
local notation "R" => Row I D
local notation "T" => Token I D
structure Stage (i : I) where
  next : D
  lib : Set R
  enc : lib ↪ Slots K I i
variable {K I}
private def stemAt (i : I) (p : (j : I) → j < i → Stage K I j) (j : I) : Alph K I :=
  if h : j < i then (p j h).next else ∅
private def Pool (i : I) (p : (j : I) → j < i → Stage K I j) : Set (Row I (Alph K I)) :=
  {z | (∀ j (hj : j < i), z.path j = (p j hj).next) ∧
       ∀ j (hj : j < i) l, l ∈ (p j hj).lib → l.tag ≠ z.tag}
private def Good (f : R → R → T → K) (i : I) (p : (j : I) → j < i → Stage K I j)
    (v : Stage K I i) := v.lib ⊆ Pool i p ∧ (∀ l ∈ v.lib, l.path i ≠ v.next) ∧
    ∀ z ∈ Pool i p, z.path i = v.next → (∀ l ∈ v.lib, l.tag ≠ z.tag) →
      ∃ l ∈ v.lib, ∃ q : D → D, q (l.path i) = l.tag ∧ q (z.path i) = z.tag ∧
        ∀ j (hj : j < i) u, u ∈ (p j hj).lib →
          f u l ⟨i,stemAt i p,q⟩ = f u z ⟨i,stemAt i p,q⟩
private theorem step_exists [Inhabited K] (f : R → R → T → K) (i : I)
    (p : (j : I) → j < i → Stage K I j) : ∃ v, Good f i p v := by
  classical
  let X := Σ j : Iio i, (p j j.2).lib
  let h (l : R) (q : D → D) (x : X) := f x.2.val l ⟨i,stemAt i p,q⟩
  obtain ⟨L,hs,⟨enc⟩,reflect⟩ := library (Pool i p) (fun l => l.path i) Row.tag h
  let eX : X ↪ Σ j : Iio i, Slots K I j.1 :=
    (Embedding.refl _).sigmaMap (fun j => (p j j.2).enc)
  let e : L ↪ Slots K I i := (enc.trans eX.arrowCongrLeft).trans (Equiv.cast (slots_eq K I i).symm).toEmbedding
  let e' : L ↪ Total K I := e.trans ⟨fun k => ⟨i,k⟩,fun _ _ eq => by simpa using eq⟩
  obtain ⟨m,hm⟩ := fresh e' (fun l => l.val.path i)
  refine ⟨⟨m,L,e⟩,hs,fun l hl => hm ⟨l,hl⟩,?_⟩
  intro z hz zm tg
  obtain ⟨l,hl,q,ql,qz,hh⟩ := reflect z hz (fun l hl => zm.symm ▸ hm ⟨l,hl⟩) tg
  exact ⟨l,hl,q,ql,qz,fun j hj u hu => congrFun hh (⟨⟨j,hj⟩,⟨u,hu⟩⟩ : X)⟩

private def run [Inhabited K] (f : R → R → T → K) : (i : I) → Stage K I i :=
  wellFounded_lt.fix (fun i p => (step_exists f i p).choose)
private theorem run_good [Inhabited K] (f : R → R → T → K) (i : I) :
    Good f i (fun j _ => run f j) (run f i) := by
  conv in run f i => rw [run,WellFounded.fix_eq]
  exact (step_exists f i _).choose_spec

/-- An auxiliary color on ordered pairs always has equal consecutive colors on a large order. -/
theorem shift_pair {K I : Type} [LinearOrder I] (small : ∀ f : I → Set K, ¬Injective f)
    (n : I → I → K) : ∃ p a b, p < a ∧ a < b ∧ n p a = n a b := by
  let s (i : I) : Set K := {m | ∃ j, i < j ∧ n i j = m}
  obtain ⟨p,a,eq,ne⟩ : ∃ p a, s p = s a ∧ p ≠ a := by simpa [Injective] using small s
  have go {p a} (pa : p < a) (eq : s p = s a) : ∃ x y z, x < y ∧ y < z ∧ n x y = n y z := by
    have mem : n p a ∈ s p := ⟨a,pa,rfl⟩
    rw [eq] at mem
    obtain ⟨b,ab,nn⟩ := mem
    exact ⟨p,a,b,pa,ab,nn.symm⟩
  exact (lt_or_gt_of_ne ne).elim (fun h => go h eq) (fun h => go h eq.symm)

theorem flag_arrow [Inhabited K] (small : ∀ g : I → Set K, ¬Injective g) (f : R → R → T → K) :
    ∃ a b z t v, F a b t ∧ F a z t ∧ F b z v ∧ f a b t = f a z t ∧ f a z t = f b z v := by
  classical
  let st := run f
  let em : (Σ i : I, (st i).lib) ↪ Total K I := (Embedding.refl I).sigmaMap (fun i => (st i).enc)
  obtain ⟨tag,hg⟩ := fresh em (fun x => x.2.val.tag)
  let Z : R := ⟨fun i => (st i).next, tag⟩
  have outside (i) (l : R) (hl : l ∈ (st i).lib) : l.tag ≠ Z.tag := hg ⟨i,⟨l,hl⟩⟩
  have hh (i) := (run_good f i).2.2 Z ⟨fun _ _ => rfl, fun j _ => outside j⟩ rfl (outside i)
  choose B hb Q bQ zQ agree using hh
  let t (i) : T := ⟨i,stemAt i (fun j _ => st j),Q i⟩
  have mempool (i) : B i ∈ Pool i (fun j _ => st j) := (run_good f i).1 (hb i)
  have dev (i) : (B i).path i ≠ Z.path i := (run_good f i).2.1 _ (hb i)
  have hbHit (i) : Hit (B i) (t i) := ⟨fun j hj => by simpa [t,stemAt,hj] using (mempool i).1 j hj,bQ i⟩
  have hzHit (i) : Hit Z (t i) := ⟨fun j hj => by simp [t,stemAt,Z,show j < i from hj],zQ i⟩
  have legal {p a} (pa : p < a) : F (B p) Z (t a) := ⟨outside p _ (hb p), hzHit a, p,pa,dev p⟩
  obtain ⟨p,a,b,pa,ab,eq⟩ := shift_pair small (fun p a => f (B p) Z (t a))
  refine ⟨B p,B a,Z,t a,t b,⟨(mempool a).2 p pa _ (hb p),hbHit a,p,pa,?_⟩,legal pa,legal ab,agree a p pa _ (hb p),eq⟩
  exact fun hh => dev p (hh.trans ((mempool a).1 p pa))
end Flags
end
end Programmable595
