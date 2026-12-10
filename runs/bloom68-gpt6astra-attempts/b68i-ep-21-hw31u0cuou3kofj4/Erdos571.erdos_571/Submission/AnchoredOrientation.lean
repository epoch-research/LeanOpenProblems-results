import Submission.AnchoredUpperTools

/-! Ordinary copies of a connected bipartite relation preserve its two classes
globally, or swap them globally. The latter case reverses all paths and swaps
both anchors. -/
open SimpleGraph AnchoredGraph

namespace AnchoredUpper

variable {U W X Y : Type*}

def base (B : U → W → Prop) : SimpleGraph (U ⊕ W) where
  Adj x y := match x, y with
    | .inl u, .inr w => B u w
    | .inr w, .inl u => B u w
    | _, _ => False
  symm := ⟨by rintro (u|w) (v|z) <;> simp_all⟩
  loopless := ⟨by rintro (u|w) <;> simp⟩

def side : U ⊕ W → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem side_ne {B : U → W → Prop} {x y : U ⊕ W} (h : (base B).Adj x y) :
    side x ≠ side y := by cases x <;> cases y <;> simp_all [base,side]

/-- A relation presentation carries its displayed bipartition. -/
theorem base_isBipartite (B : U → W → Prop) : (base B).IsBipartite := by
  refine ⟨{ toFun := Sum.elim (fun _ => 0) (fun _ => 1), map_rel' := ?_ }⟩
  rintro (u|w) (v|z) h <;> simp_all [base]

def baseSwap (B : U → W → Prop) : base B ≃g base (fun w u => B u w) where
  toEquiv := Equiv.sumComm U W
  map_rel_iff' := by rintro (u|w) (v|z) <;> rfl

/-- Two proper two-colorings of a connected graph agree everywhere or differ
everywhere. No orientation of individual edges is chosen. -/
theorem coloring_dichotomy {V : Type*} (H : SimpleGraph V) (hH : H.Connected)
    (c d : V → Bool) (hc : ∀ {x y}, H.Adj x y → c x ≠ c y)
    (hd : ∀ {x y}, H.Adj x y → d x ≠ d y) :
    (∀ x, c x = d x) ∨ (∀ x, c x ≠ d x) := by
  have hedge {x y} (h : H.Adj x y) : (c x = d x) ↔ (c y = d y) := by
    have h1 := hc h; have h2 := hd h
    cases hcx : c x <;> cases hcy : c y <;> cases hdx : d x <;> cases hdy : d y <;> simp_all
  have hr {x y} (h : H.Reachable x y) : (c x = d x) ↔ (c y = d y) := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons h p ih => exact (hedge h).trans ih
  by_cases he : ∃ x, c x = d x
  · obtain ⟨x,hx⟩ := he
    exact Or.inl (fun y => (hr (hH x y)).mp hx)
  · exact Or.inr (by simpa using he)

theorem class_maps {B : U → W → Prop} {R : X → Y → Prop}
    (c : (base B).Copy (base R)) (hc : ∀ z, side (c.toHom z) = side z) :
    ∃ f : U ↪ X, ∃ g : W ↪ Y, ∀ u w, B u w → R (f u) (g w) := by
  have hl : ∀ u, ∃ x, c.toHom (.inl u) = .inl x := by
    intro u
    have h := hc (.inl u)
    cases he : c.toHom (.inl u) with
    | inl x => exact ⟨x,rfl⟩
    | inr y => simp [he,side] at h
  have hr : ∀ w, ∃ y, c.toHom (.inr w) = .inr y := by
    intro w
    have h := hc (.inr w)
    cases he : c.toHom (.inr w) with
    | inr y => exact ⟨y,rfl⟩
    | inl x => simp [he,side] at h
  choose f hf using hl
  choose g hg using hr
  refine ⟨⟨f, ?_⟩,⟨g, ?_⟩,?_⟩
  · intro u v h
    exact Sum.inl.inj (c.injective ((hf u).trans ((congrArg Sum.inl h).trans (hf v).symm)))
  · intro w z h
    exact Sum.inr.inj (c.injective ((hg w).trans ((congrArg Sum.inr h).trans (hg z).symm)))
  · intro u w h
    have hh := c.toHom.map_adj (show (base B).Adj (.inl u) (.inr w) from h)
    change (base R).Adj (c.toHom (.inl u)) (c.toHom (.inr w)) at hh
    rw [hf u, hg w] at hh
    exact hh

def swapEdge (B : U → W → Prop) (e : Edge B) : Edge (fun w u => B u w) :=
  ⟨(e.val.2,e.val.1),e.property⟩

theorem swapEdge_injective (B : U → W → Prop) : Function.Injective (swapEdge B) := by
  intro e f h
  apply Subtype.ext
  have hh := congrArg Subtype.val h
  exact Prod.ext (congrArg Prod.snd hh) (congrArg Prod.fst hh)

/-- Swapping the two old classes reverses every replacement path and exchanges
the distinct anchors. -/
def swapTkCopy (B : U → W → Prop) {k : ℕ} (hk : 0 < k) :
    (Tk B k).Copy (Tk (fun w u => B u w) k) := by
  let R := fun w u => B u w
  let branch : ((U ⊕ W) ⊕ Fin 2) → Vertex R k :=
    Sum.elim (fun z => .inl z.swap) (fun a => .inr (.inr a.rev))
  let path (e : Edge B) (t : Fin (k+1)) := pathVertex R k (swapEdge B e) t.rev
  have hint (e : Edge B) (t : Fin (k-1)) :
      path e (interiorIndex t) = inside R k (swapEdge B e) t.rev := by
    dsimp [path, pathVertex, interiorIndex, inside]
    have ht := t.isLt
    simp only [Fin.rev, Fin.val_mk]
    split_ifs <;> try omega
    congr 2
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp
      omega
  let c : PathCertificate B k (Tk R k) := {
    branch := branch
    branch_injective := by
      rintro (z|a) (z'|a') h
      · exact congrArg Sum.inl ((Equiv.sumComm U W).injective (Sum.inl.inj h))
      · cases h
      · cases h
      · exact congrArg Sum.inr (Fin.rev_injective (Sum.inr.inj (Sum.inr.inj h)))
    path := path
    path_start := by intro e; simp [path, branch, Fin.rev_zero, pathVertex_last R hk, swapEdge, right]
    path_end := by intro e; simp [path, branch, Fin.rev_last, swapEdge, left]
    path_adj := by
      intro e i
      simpa [path, Fin.rev_castSucc, Fin.rev_succ] using (path_adj R k (swapEdge B e) i.rev).symm
    interiors_injective := by
      rintro ⟨e,t⟩ ⟨f,s⟩ h
      change path e (interiorIndex t) = path f (interiorIndex s) at h
      rw [hint, hint] at h
      have hh := Sum.inl.inj (Sum.inr.inj h)
      exact Prod.ext (swapEdge_injective B (congrArg Prod.fst hh)) (Fin.rev_injective (congrArg Prod.snd hh))
    interiors_avoid := by
      intro e t z
      rw [hint]
      cases z <;> simp [inside, branch]
    anchor_left := by
      intro u
      simpa [branch, anchor, right] using anchor_right_adj R k u
    anchor_right := by
      intro w
      simpa [branch, anchor, left] using anchor_left_adj R k w
  }
  exact c.toCopy

/-- The ordinary, uncolored notion of a base copy suffices for the anchored
operation, provided the base is connected. -/
theorem lift_base_copy {B : U → W → Prop} {R : X → Y → Prop}
    (hB : (base B).Connected) {k : ℕ} (hk : 0 < k)
    (c : (base B).Copy (base R)) : Nonempty ((Tk B k).Copy (Tk R k)) := by
  obtain hc | hc := coloring_dichotomy (base B) hB (fun z => side (c.toHom z)) side
    (fun h => side_ne (c.toHom.map_adj h)) (fun h => side_ne h)
  · obtain ⟨f,g,h⟩ := class_maps c hc
    exact ⟨mapCopy f g h k⟩
  · let c' := (baseSwap R).toCopy.comp c
    have hc' : ∀ z, side (c'.toHom z) = side z := by
      intro z
      have hh := hc z
      change side (c.toHom z).swap = side z
      cases z with
      | inl u => cases he : c.toHom (.inl u) <;> simp_all [side]
      | inr w => cases he : c.toHom (.inr w) <;> simp_all [side]
    obtain ⟨f,g,h⟩ := class_maps c' hc'
    exact ⟨(swapTkCopy (fun y x => R x y) hk).comp (mapCopy f g h k)⟩

end AnchoredUpper
