import Mathlib

/-! The status branch graph converting monochromatic cones into forced monochromatic triangles. -/

namespace E595Status

variable {V : Type*}

/-- A set carrying no triangle of `B`. -/
def IsTF (B : SimpleGraph V) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, B.Adj a b → B.Adj a c → ¬B.Adj b c

theorem isTF_of_cliqueFreeOn (B : SimpleGraph V) (S : Set V) (h : B.CliqueFreeOn S 3) :
    IsTF B S := by
  classical
  intro x hx y hy z hz hxy hxz hyz
  apply h (t := {x,y,z}) _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩)
  intro k hk
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl|rfl|rfl <;> assumption

abbrev Center (B : SimpleGraph V) := {S : Set V // IsTF B S}
abbrev Letter (B : SimpleGraph V) := V ⊕ Center B

/-- Compatibility at an earlier position (same status). -/
def prior (B : SimpleGraph V) : Letter B → Letter B → Prop
  | .inl p, .inl q => B.Adj p q
  | .inr F, .inr H => Disjoint F.1 H.1
  | _, _ => False

/-- Incidence at the decisive position (opposite status). -/
def mix (B : SimpleGraph V) : Letter B → Letter B → Prop
  | .inl p, .inr F => p ∈ F.1
  | .inr F, .inl p => p ∈ F.1
  | _, _ => False

variable {B : SimpleGraph V}

theorem prior_symm {x y : Letter B} (h : prior B x y) : prior B y x := by
  rcases x with p|F <;> rcases y with q|G <;> first | exact B.symm.symm _ _ h | exact Disjoint.symm h | contradiction

theorem mix_symm {x y : Letter B} (h : mix B x y) : mix B y x := by
  rcases x with p|F <;> rcases y with q|G <;> exact h

/-- An edge is certified by the first stage with opposite statuses. -/
def graph (I : Type*) [LT I] (B : SimpleGraph V) : SimpleGraph (I → Letter B) where
  Adj x y := ∃ i, mix B (x i) (y i) ∧ ∀ j < i, prior B (x j) (y j)
  symm := ⟨by rintro x y ⟨i,hm,hp⟩; exact ⟨i, mix_symm hm, fun j hj => prior_symm (hp _ hj)⟩⟩
  loopless := ⟨by rintro x ⟨i,hm,-⟩; cases hv:x i <;> simp [hv, mix] at hm⟩

private def Local (x y : Letter B) : Prop := prior B x y ∨ mix B x y

private theorem contradiction_center {X : Type*} (s : Finset X) (f : X → Letter B)
    (hcard : s.card = 4)
    (hlocal : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Local (f x) (f y))
    {a b : X} (ha : a∈s) (hb : b∈s)
    {F : Center B} {p : V} (hfa : f a = .inr F) (hfb : f b = .inl p) (hmem : p∈F.1) : False := by
  classical
  have prep {x : X} (hx : x∈s.erase a) : ∃ q∈F.1, f x = .inl q := by
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hx
    have hf := hlocal a ha x hs hne.symm
    cases hh : f x with
    | inl q => exact ⟨q, by simpa [Local, prior, mix, hfa, hh] using hf, rfl⟩
    | inr G =>
      have hdis : Disjoint F.1 G.1 := by simpa [Local, prior, mix, hfa, hh] using hf
      have hxb : x ≠ b := by rintro rfl; simp [hfb] at hh
      have hx := hlocal x hs b hb hxb
      have hp : p ∈ G.1 := by simpa [Local, prior, mix, hh, hfb] using hx
      exact False.elim ((Set.disjoint_left.mp hdis hmem) hp)
  have hadj {x y} (hx : x∈s.erase a) (hy : y∈s.erase a) (hxy : x≠y)
      {q r : V} (hq : f x = .inl q) (hr : f y = .inl r) : B.Adj q r := by
    simpa [Local, prior, mix, hq, hr] using
      (hlocal x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
  have h3 : (s.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨u,v,w,huv,huw,hvw,heq⟩ := Finset.card_eq_three.mp h3
  have hu : u∈s.erase a := by simp [heq]
  have hv : v∈s.erase a := by simp [heq]
  have hw : w∈s.erase a := by simp [heq]
  obtain ⟨p, hp, heu⟩ := prep hu
  obtain ⟨q, hq, hev⟩ := prep hv
  obtain ⟨r, hr, hew⟩ := prep hw
  exact F.2 p hp q hq r hr (hadj hu hv huv heu hev) (hadj hu hw huw heu hew)
    (hadj hv hw hvw hev hew)

theorem graph_free (I : Type*) [LinearOrder I] [WellFoundedLT I] (B : SimpleGraph V) :
    (graph I B).CliqueFree 4 := by
  classical
  rintro s hs
  let Diff : Set I := {i | ∃ x∈s, ∃ y∈s, mix B (x i) (y i)}
  have hdiff : Diff.Nonempty := by
    obtain ⟨x,y,z,w,hxy,-,-,-,-,-,heq⟩ := Finset.card_eq_four.mp hs.card_eq
    have hx : x∈s := by simp [heq]
    have hy : y∈s := by simp [heq]
    obtain ⟨i,hi,-⟩ := hs.isClique hx hy hxy
    exact ⟨i,x,hx,y,hy,hi⟩
  obtain ⟨i,hi,hmin⟩ := wellFounded_lt.has_min Diff hdiff
  obtain ⟨x,hx,y,hy,hm⟩ := hi
  have hl (a) (ha:a∈s) (b) (hb:b∈s) (hne:a≠b) : Local (a i) (b i) := by
    obtain ⟨j,hj,hp⟩ := hs.isClique ha hb hne
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact Or.inl (hp i hij)
    · exact Or.inr hj
    · exact False.elim ((hmin j ⟨a,ha,b,hb,hj⟩) hji)
  cases h1 : x i <;> cases h2 : y i <;> simp [mix,h1,h2] at hm
  case inl.inr p F => exact contradiction_center s (fun a => a i) hs.card_eq hl hy hx h2 h1 hm
  case inr.inl F p => exact contradiction_center s (fun a => a i) hs.card_eq hl hx hy h1 h2 hm

/-- Slot of a simultaneous bundle. In one slot each adjacent pair of labels must
be compatible. The slots needed below are either all points or all centers. -/
abbrev Slot (B : SimpleGraph V) := {a : V → Letter B // ∀ ⦃d l⦄, B.Adj d l → prior B (a d) (a l)}

def pointSlot (B : SimpleGraph V) : Slot B := ⟨Sum.inl, fun {_ _} h => h⟩

def emptyCenter (B : SimpleGraph V) : Center B := ⟨∅, by intro a ha; exact False.elim ha⟩

open Classical in
noncomputable def centerSlot (d : V) (F : Center B) : Slot B :=
  ⟨fun l => .inr (if d = l then F else emptyCenter B), by
    intro a b hab
    change Disjoint (if d = a then F else emptyCenter B).1 (if d = b then F else emptyCenter B).1
    by_cases h : d = a
    · have h' : d ≠ b := h ▸ hab.ne
      rw [if_pos h, if_neg h']; simp [emptyCenter]
    · simp [h, emptyCenter]⟩

def row {I : Type*} (b : I → Slot B) (d : V) : I → Letter B := fun i => (b i).1 d

theorem row_adj {I : Type*} [LT I] {x y : I → Slot B} (i : I)
    {d l : V} (F : Center B) (hx : x i = centerSlot d F) (hy : y i = pointSlot B)
    (hprefix : ∀ j < i, x j = y j) (hadj : B.Adj d l) (hmem : l∈F.1) :
    (graph I B).Adj (row x d) (row y l) := by
  refine ⟨i, ?_⟩
  refine ⟨?_, fun j hj => ?_⟩
  · simpa [row,hx,hy,pointSlot,centerSlot,mix] using hmem
  · simp only [row,hprefix j hj]
    exact (y j).property hadj

end E595Status
