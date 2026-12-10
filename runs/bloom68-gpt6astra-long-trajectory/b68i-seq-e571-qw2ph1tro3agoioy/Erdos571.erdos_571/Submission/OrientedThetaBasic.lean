import Submission.SpiderUpperPathModel
import Submission.Regularization

/-!
# Literal paths and prescribed theta placement

All paths are injective graph homomorphisms from the full ordinary path.
`Contains G side c ℓ t` fixes the FIRST branch vertex in the original host
colour `c`; in a properly coloured host the second branch colour is forced
by `ℓ`.  No relabelling of the host bipartition is implicit.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

namespace Erdos571.OrientedTheta
open SimpleGraph Finset RootedGraph RootedPacking StationaryTree TreeCut
open SpiderUpper

variable {V W : Type*}

abbrev Path (G : SimpleGraph V) (n : ℕ) := Copy (pathGraph (n+1)) G

/-- Literal contiguous inclusion; both endpoints and all interior roles remain. -/
def segment (k n r : ℕ) (h : r+k ≤ n) : Copy (pathGraph (k+1)) (pathGraph (n+1)) where
  toHom := {
    toFun := fun j => ⟨r+j.val, by have := j.isLt; omega⟩
    map_rel' := by
      intro i j hij
      rw [pathGraph_adj] at hij ⊢
      dsimp only
      omega }
  injective' := by
    intro i j hij
    have hh := congrArg Fin.val hij
    apply Fin.ext
    change r+i.val = r+j.val at hh
    omega

@[simp] theorem segment_apply (k n r : ℕ) (h : r+k ≤ n) (j : Fin (k+1)) :
    segment k n r h j = ⟨r+j.val, by have := j.isLt; omega⟩ := rfl

/-- Reversal of the actual whole path, not a change of host colour. -/
def reverseIso (n : ℕ) : pathGraph (n+1) ≃g pathGraph (n+1) where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro i j
    simp only [Fin.revPerm_apply, pathGraph_adj, Fin.val_rev]
    have := i.isLt
    have := j.isLt
    omega

namespace Path
variable {G : SimpleGraph V} {n : ℕ}

abbrev first (p : Path G n) : V := p 0
abbrev last (p : Path G n) : V := p (Fin.last n)

def support (p : Path G n) : Finset V := univ.image p

def interior (p : Path G n) : Finset V := p.support \ {p.first,p.last}

@[simp] theorem mem_support (p : Path G n) (v : V) : v ∈ p.support ↔ ∃ i, p i = v := by
  simp [support]

@[simp] theorem mem_interior (p : Path G n) (v : V) :
    v ∈ p.interior ↔ (∃ i, p i = v) ∧ v ≠ p.first ∧ v ≠ p.last := by
  simp only [interior,mem_sdiff,mem_support,mem_insert,mem_singleton,not_or]

theorem apply_mem_support (p : Path G n) (i : Fin (n+1)) : p i ∈ p.support :=
  (mem_support p _).mpr ⟨i,rfl⟩

theorem card_support (p : Path G n) : p.support.card = n+1 := by
  unfold support
  rw [card_image_of_injective _ (show Function.Injective (fun i => p i) from p.injective),
    card_univ, Fintype.card_fin]

theorem first_ne_last (p : Path G n) (hn : 0 < n) : p.first ≠ p.last := by
  intro h
  have := congrArg Fin.val (p.injective h)
  simp only [Fin.val_zero,Fin.val_last] at this
  omega

theorem card_interior (p : Path G n) (hn : 0 < n) : p.interior.card = n-1 := by
  have hs : ({p.first,p.last} : Finset V) ⊆ p.support := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact p.apply_mem_support _
  have hc : ({p.first,p.last} : Finset V).card = 2 := by
    simp [p.first_ne_last hn]
  rw [interior,card_sdiff_of_subset hs,p.card_support,hc]
  omega

/-- The physical internal roles for a path of positive length. -/
def inner (a : ℕ) (i : Fin a) : Fin (a+2) := ⟨i.val+1,by have := i.isLt; omega⟩

theorem interior_eq_image {a : ℕ} (p : Path G (a+1)) :
    p.interior = univ.image (fun i : Fin a => p (inner a i)) := by
  ext v
  simp only [mem_interior,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,rfl⟩,h0,h1⟩
    have hi0 : i.val ≠ 0 := fun h => h0 (congrArg p (Fin.ext h))
    have hi1 : i.val ≠ a+1 := fun h => h1 (congrArg p (Fin.ext h))
    have hil : i.val-1 < a := by have := i.isLt; omega
    refine ⟨⟨i.val-1,hil⟩,congrArg p (Fin.ext ?_)⟩
    change i.val-1+1 = i.val
    omega
  · rintro ⟨i,rfl⟩
    refine ⟨⟨inner a i,rfl⟩,?_,?_⟩
    · intro h
      have := congrArg Fin.val (p.injective h)
      change i.val+1 = 0 at this
      omega
    · intro h
      have := congrArg Fin.val (p.injective h)
      change i.val+1 = a+1 at this
      have := i.isLt
      omega

def subpath (p : Path G n) (k r : ℕ) (h : r+k ≤ n) : Path G k :=
  p.comp (segment k n r h)

@[simp] theorem subpath_apply (p : Path G n) (k r : ℕ) (h : r+k ≤ n) (i : Fin (k+1)) :
    p.subpath k r h i = p ⟨r+i.val,by have := i.isLt; omega⟩ := rfl

@[simp] theorem subpath_self (p : Path G n) : p.subpath n 0 (by omega) = p := by
  ext i
  apply congrArg p
  apply Fin.ext
  simp

def reverse (p : Path G n) : Path G n := p.comp (reverseIso n).toCopy

@[simp] theorem reverse_apply (p : Path G n) (i : Fin (n+1)) :
    p.reverse i = p i.rev := rfl

@[simp] theorem reverse_first (p : Path G n) : p.reverse.first = p.last := by
  change p (Fin.rev 0) = p (Fin.last n)
  apply congrArg p
  apply Fin.ext
  simp

@[simp] theorem reverse_last (p : Path G n) : p.reverse.last = p.first := by
  change p (Fin.rev (Fin.last n)) = p 0
  apply congrArg p
  apply Fin.ext
  simp

@[simp] theorem reverse_reverse (p : Path G n) : p.reverse.reverse = p := by
  ext i
  simp

@[simp] theorem support_reverse (p : Path G n) : p.reverse.support = p.support := by
  ext v
  simp only [mem_support,reverse_apply]
  constructor <;> rintro ⟨i,hi⟩
  · exact ⟨i.rev,hi⟩
  · exact ⟨i.rev,by simpa using hi⟩

/-- Add a genuinely fresh first vertex. -/
def cons (p : Path G n) (x : V) (h : G.Adj x p.first) (hx : x ∉ p.support) :
    Path G (n+1) where
  toHom := {
    toFun := Fin.cases x p
    map_rel' := by
      intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact (hij.ne rfl).elim
        | succ j =>
          have hj : j = 0 := by
            apply Fin.ext
            change _ = 0
            rw [pathGraph_adj] at hij
            simp only [Fin.val_zero,Fin.val_succ] at hij
            omega
          subst j
          exact h
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          have hi : i = 0 := by
            apply Fin.ext
            change _ = 0
            rw [pathGraph_adj] at hij
            simp only [Fin.val_zero,Fin.val_succ] at hij
            omega
          subst i
          exact h.symm
        | succ j =>
          exact p.toHom.map_rel (show (pathGraph (n+1)).Adj i j from by
            rw [pathGraph_adj] at hij ⊢
            simp only [Fin.val_succ] at hij
            omega) }
  injective' := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact (hx ((mem_support p x).mpr ⟨j,hij.symm⟩)).elim
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (hx ((mem_support p x).mpr ⟨i,hij⟩)).elim
      | succ j => exact congrArg Fin.succ (p.injective hij)

@[simp] theorem cons_first (p : Path G n) (x : V) (h : G.Adj x p.first)
    (hx : x ∉ p.support) : (p.cons x h hx).first = x := rfl

@[simp] theorem cons_succ (p : Path G n) (x : V) (h : G.Adj x p.first)
    (hx : x ∉ p.support) (i : Fin (n+1)) : p.cons x h hx i.succ = p i := rfl

@[simp] theorem cons_last (p : Path G n) (x : V) (h : G.Adj x p.first)
    (hx : x ∉ p.support) : (p.cons x h hx).last = p.last := rfl

@[simp] theorem support_cons (p : Path G n) (x : V) (h : G.Adj x p.first)
    (hx : x ∉ p.support) : (p.cons x h hx).support = insert x p.support := by
  ext v
  simp only [mem_support,mem_insert]
  constructor
  · rintro ⟨i,hi⟩
    induction i using Fin.cases with
    | zero => exact Or.inl hi.symm
    | succ i => exact Or.inr ⟨i,hi⟩
  · rintro (rfl | ⟨i,hi⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨i.succ,hi⟩

/-- Adding the final vertex is literal reversal, fresh prepend, reversal. -/
def snoc (p : Path G n) (x : V) (h : G.Adj p.last x) (hx : x ∉ p.support) :
    Path G (n+1) :=
  (p.reverse.cons x (by simpa using h.symm) (by simpa using hx)).reverse

@[simp] theorem snoc_first (p : Path G n) (x : V) (h : G.Adj p.last x)
    (hx : x ∉ p.support) : (p.snoc x h hx).first = p.first := by simp [snoc]

@[simp] theorem snoc_last (p : Path G n) (x : V) (h : G.Adj p.last x)
    (hx : x ∉ p.support) : (p.snoc x h hx).last = x := by simp [snoc]

@[simp] theorem support_snoc (p : Path G n) (x : V) (h : G.Adj p.last x)
    (hx : x ∉ p.support) : (p.snoc x h hx).support = insert x p.support := by simp [snoc]

end Path

/-- Prescribed labelled paths, with all unequal-role physical collisions excluded. -/
def HasPaths (G : SimpleGraph V) (n t : ℕ) (x y : V) : Prop :=
  ∃ p : Fin t → Path G n,
    (∀ i, (p i).first = x ∧ (p i).last = y) ∧
    Pairwise (fun i j => Disjoint (p i).interior (p j).interior)

/-- Arbitrary hosts retain their ORIGINAL Boolean labels. The endpoint parity
is a theorem, not a freedom to exchange the prescribed host parts. -/
def Contains (G : SimpleGraph V) (side : V → Bool) (c : Bool) (n t : ℕ) : Prop :=
  ∃ x y, side x = c ∧ HasPaths G n t x y

def Free (G : SimpleGraph V) (side : V → Bool) (c : Bool) (n t : ℕ) : Prop :=
  ¬ Contains G side c n t

theorem hasPaths_iff_rich [Fintype V] (G : SimpleGraph V) (a t : ℕ) (x y : V) :
    HasPaths G (a+1) t x y ↔ EndpointPath.Rich G a t x y := by
  constructor
  · rintro ⟨p,hp,hd⟩
    refine ⟨fun i => (p i).comp (EndpointPath.iso a).toCopy,?_,?_⟩
    · intro i r
      cases r with
      | none => exact (hp i).1
      | some r => exact (hp i).2
    · apply (internallyDisjoint_iff _).mpr
      intro i j hij u v he
      apply Finset.disjoint_left.mp (hd hij)
        (show p i (Path.inner a u) ∈ (p i).interior from by
          rw [Path.interior_eq_image]
          exact mem_image.mpr ⟨u,mem_univ _,rfl⟩)
      rw [Path.interior_eq_image]
      exact mem_image.mpr ⟨v,mem_univ _,he.symm⟩
  · rintro ⟨p,hp,hd⟩
    refine ⟨fun i => EndpointPath.copyEquiv G a (p i),?_,?_⟩
    · intro i
      exact ⟨(EndpointPath.copyEquiv_first G a _).trans (hp i none),
        (EndpointPath.copyEquiv_last G a _).trans (hp i (some ()))⟩
    · intro i j hij
      rw [Path.interior_eq_image,Path.interior_eq_image]
      apply Finset.disjoint_left.mpr
      intro v hi hj
      obtain ⟨u,_,hu⟩ := mem_image.mp hi
      obtain ⟨w,_,hw⟩ := mem_image.mp hj
      apply (internallyDisjoint_iff p).mp hd i j hij u w
      have he (k : Fin t) (z : Fin a) :
          EndpointPath.copyEquiv G a (p k) (Path.inner a z) = p k (.inr z) := by
        change p k ((EndpointPath.index a).symm (EndpointPath.index a (.inr z))) = _
        rw [Equiv.symm_apply_apply]
      simpa only [he] using hu.trans hw.symm

theorem contains_iff_rootedPower [Fintype V] (G : SimpleGraph V) (side : V → Bool) (c : Bool)
    (a t : ℕ) (ha : 1 ≤ a) (ht : 0 < t) :
    Contains G side c (a+1) t ↔
      ∃ f : Copy (power (EndpointPath.graph a) (Fin t)) G,
        side (f (.inl none)) = c := by
  constructor
  · rintro ⟨x,y,hx,hp⟩
    have h := (hasPaths_iff_rich G a t x y).mp hp
    obtain ⟨f,hf⟩ := h.hasRootedPower (h.root_injective ht)
    exact ⟨f,by rwa [hf none]⟩
  · rintro ⟨f,hf⟩
    refine ⟨f (.inl none),f (.inl (some ())),hf,?_⟩
    apply (hasPaths_iff_rich G a t _ _).mpr
    apply HasRootedPower.ample (hF := EndpointPath.rootsIndependent a ha)
    refine ⟨f,?_⟩
    intro r
    cases r <;> rfl

/-- Actual host copies transport paths without changing any host labels. -/
theorem HasPaths.map {H : SimpleGraph W} {G : SimpleGraph V} {n t : ℕ} {x y : W}
    (h : HasPaths H n t x y) (e : Copy H G) : HasPaths G n t (e x) (e y) := by
  obtain ⟨p,hp,hd⟩ := h
  refine ⟨fun i => e.comp (p i),?_,?_⟩
  · intro i
    exact ⟨congrArg e (hp i).1,congrArg e (hp i).2⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨⟨u,hu⟩,hu0,hu1⟩ := (Path.mem_interior _ _).mp hi
    obtain ⟨⟨w,hw⟩,hw0,hw1⟩ := (Path.mem_interior _ _).mp hj
    have he : p i u = p j w := e.injective (hu.trans hw.symm)
    have hiu : p i u ∈ (p i).interior := (Path.mem_interior _ _).mpr
      ⟨⟨u,rfl⟩,fun h => hu0 (hu.symm.trans (congrArg e h)),
        fun h => hu1 (hu.symm.trans (congrArg e h))⟩
    apply Finset.disjoint_left.mp (hd hij) hiu
    apply (Path.mem_interior _ _).mpr
    refine ⟨⟨w,he.symm⟩,?_,?_⟩
    · intro h
      apply hw0
      exact hw.symm.trans (congrArg e (he.symm.trans h))
    · intro h
      apply hw1
      exact hw.symm.trans (congrArg e (he.symm.trans h))

theorem Contains.map {H : SimpleGraph W} {G : SimpleGraph V} {side : V → Bool}
    {c : Bool} {n t : ℕ} (e : Copy H G)
    (h : Contains H (side ∘ e) c n t) : Contains G side c n t := by
  obtain ⟨x,y,hx,hp⟩ := h
  exact ⟨e x,e y,hx,hp.map e⟩

theorem Free.induce {G : SimpleGraph V} {side : V → Bool} {c : Bool} {n t : ℕ}
    (h : Free G side c n t) (s : Set V) :
    Free (G.induce s) (side ∘ Subtype.val) c n t :=
  fun hc => h (hc.map (Copy.induce G s))

end Erdos571.OrientedTheta
