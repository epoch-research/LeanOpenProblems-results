import Submission.Light.PLPositions
import Submission.Light.PLHost
import Submission.Light.PLGlue

/-! # Canonical finite labelled full pages, and their witness restrictions -/
namespace PP.PL
open Finset
noncomputable section
open Classical

variable {T : Page} {V : Type} {K : ℕ}

lemma memroots_root {x : Pos} (h : x∈T.roots) : x.Root := by
  cases x <;> simp_all [Page.roots]
lemma root_memroots {x : Pos} (hv : x∈T.vertices) (hr : x.Root) : x∈T.roots := by
  cases x <;> simp_all [Page.vertices,Page.roots,Page.interiors]

/-- Number of *ordered* root coordinates counted in the global exponent. -/
theorem card_roots (T : Page) (h : T.lo<T.hi) : T.roots.card=T.p+1 := by
  let A := T.hubs.image Pos.direct
  let B i := (range (T.m i)).image (Pos.tip i)
  have he : Disjoint A (T.hubs.biUnion B) := disjoint_left.mpr (by
    intro x hx hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; obtain ⟨j,_,⟨s,_,he⟩⟩ := (by simpa only [mem_biUnion,mem_image,B] using hy : ∃ j∈T.hubs, ∃ s∈range (T.m j),Pos.tip j s=Pos.direct i); cases he)
  have hd : (T.hubs:Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hj; apply disjoint_left.mpr; intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx; obtain ⟨b,_,he⟩ := mem_image.mp hy
    exact hj (Pos.tip.inj he).1.symm
  have ha : A.card=T.hi-T.lo := by dsimp [A]; rw [card_image_of_injective _ (fun _ _ h => Pos.direct.inj h),Page.hubs,Nat.card_Ico]
  have hb i : (B i).card=T.m i := by dsimp [B]; rw [card_image_of_injective _ (fun _ _ e => (Pos.tip.inj e).2),card_range]
  change (A∪T.hubs.biUnion B).card = _
  rw [card_union_of_disjoint he,card_biUnion hd,ha,Page.p]; simp_rw [hb]; omega

abbrev Row (T : Page) (V : Type) := T.vertices → V

/-- The value away from finite support is deterministic; only the finite
functions `Row` are counted. -/
def read (h : T.lo<T.hi) (f : Row T V) (x : Pos) :=
  if hx : x∈T.vertices then f ⟨x,hx⟩ else f ⟨.hub T.lo,(has_hub ..).mpr (mem_Ico.mpr ⟨le_rfl,h⟩)⟩
@[simp] lemma read_on (h : T.lo<T.hi) (f : Row T V) (x : T.vertices) : read h f x = f x := by simp [read,x.prop]

def pages (T : Page) (h : T.lo<T.hi) (w : Host K) : Finset (Row T (Fin w.n)) :=
  univ.filter (fun f => Set.InjOn (read h f) T.vertices ∧ (∀ e∈T.edges, w.G.Adj (read h f e.1) (read h f e.2)) ∧ w.col (read h f (.hub T.lo))=w.b)

@[simp] theorem mem_pages {h : T.lo<T.hi} {w : Host K} {f} : f∈pages T h w ↔
    Set.InjOn (read h f) T.vertices ∧ (∀ e∈T.edges, w.G.Adj (read h f e.1) (read h f e.2)) ∧ w.col (read h f (.hub T.lo))=w.b := by simp [pages]

abbrev Pin (T : Page) := ↥(T.vertices.powerset.filter (fun P => T.roots ⊂ P ∧ P ⊂ T.vertices))

/-- Positions for a witness selected for this pin set. `interior` may contain
only free positions. `leaves` contains every non-free position used by it. -/
structure Foot (T : Page) (P : Pin T) where
  dom : Finset Pos
  leaves : Finset Pos
  sub : dom⊆T.vertices
  lsub : leaves⊆dom
  pinned : leaves⊆P.val
  free : dom\leaves⊆T.vertices\P.val
  nonempty : (dom\leaves).Nonempty
  f : ℕ
  edges_le : f≤T.e

variable {P : Pin T} (W : Foot T P)

def Foot.proj (row : Row T V) (x : W.dom) := row ⟨x.val,W.sub x.prop⟩

def Foot.Agree (p q : W.dom→V) := ∀ x : W.dom, x.val∈W.leaves → p x=q x

def Foot.Hits (F : Finset (W.dom→V)) (m : ℕ) := ∀ p∈F, ∃ H : Finset V, H.card ≤ m ∧
    ∀ q∈F, W.Agree q p → ∃ x : W.dom, x.val∉W.leaves ∧ q x∈H

theorem Foot.Hits.anti {W : Foot T P} {A B : Finset (W.dom→V)} {m : ℕ} (h : W.Hits B m) (hs : A⊆B) : W.Hits A m := by
  intro p hp; obtain ⟨H,hH,hf⟩ := h p (hs hp); exact ⟨H,hH,fun q hq => hf q (hs hq)⟩

/-- Whole-page test at the empty extra pin set. Contraposition of greedy
restoration turns exclusion into a bounded transversal, at *every* fixed root
vector, including a vector itself obtained by restricting to survivors. -/
theorem root_hit {h : T.lo<T.hi} {w : Host K} {t : ℕ} (no : ¬Oriented T t w.G w.col w.b)
    (S : Finset (Row T (Fin w.n))) (hS : S⊆pages T h w) (s : Row T (Fin w.n)) (hs : s∈S)
    (same : ∀ f∈S, ∀ x∈T.roots, read h f x=read h s x) :
    ∃ F : Finset (Fin w.n), F.card ≤ t*(T.roots.card+T.vertices.card) ∧
      ∀ f∈S, ∃ x∈T.vertices\T.roots, read h f x∈F := by
  by_contra! H
  apply no; apply assemble T.roots (fun _ => read h s) (fun _ => root_memroots)
  · intro i j x hx y hy
    exact ⟨fun e => ⟨(mem_pages.mp (hS hs)).1 (mem_union_left _ hx) (mem_union_left _ hy) e,Or.inr (memroots_root hx)⟩,
      fun e => congrArg _ e.1⟩
  · intro _ F hF; obtain ⟨p,hp,avoid⟩ := H F hF; have h₁ := mem_pages.mp (hS hp)
    exact ⟨read h p,h₁.2.1,h₁.2.2,h₁.1,same p hp,fun x hx hnr => avoid x (mem_sdiff.mpr ⟨hx,hnr⟩)⟩

end
end PP.PL
