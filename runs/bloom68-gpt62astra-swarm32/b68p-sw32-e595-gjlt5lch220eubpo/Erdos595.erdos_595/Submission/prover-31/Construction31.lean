import Submission.Geometry31
import Submission.Sorts31
/-! # Two cascaded branching spaces providing a graph Ramsey for a triangle -/
namespace Erdos595.Branching
open Set Function SimpleGraph

structure Word (L K : Type) where
  letters : L → K

/-- The tag of the first coordinate of disagreement of two secondary words. -/
private def Tagged {L K I : Type} [LT L] (src : L → I) (x y : Word L K) (i : I) : Prop :=
  ∃ t : L, src t = i ∧ x.letters t ≠ y.letters t ∧ ∀ j < t, x.letters j = y.letters j

private lemma tagged_det {L K I : Type} [LinearOrder L] {src : L → I} {x y : Word L K} {i j : I}
    (h : Tagged src x y i) (h' : Tagged src x y j) : i=j := by
  rcases h with ⟨t, rfl, hd, he⟩
  rcases h' with ⟨u, rfl, hd', he'⟩
  rcases lt_trichotomy t u with z|rfl|z
  · exact (hd (he' t z)).elim
  · rfl
  · exact (hd' (he u z)).elim

structure Payload (F : Type) where
  single : F
  rightSet : Set F

def Arrow {V : Type*} (G : SimpleGraph V) :=
  ∀ c : V → V → ℕ, ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ c x y = c x z ∧ c x y = c y z

set_option maxHeartbeats 2000000 in
theorem constructSmall : ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧ Arrow G := by
  classical
  obtain ⟨I,A,ordA,wfA,src,dst,hdiff,hshift⟩ := Sorts31.indices
  letI := ordA
  letI := wfA
  obtain ⟨ordCl,wfCl⟩ := exists_wellFoundedLT Sorts31.Clone
  letI := ordCl
  letI := wfCl
  let L := A ×ₗ Sorts31.Clone
  let ix (a : A) (k : Sorts31.Clone) : L := toLex (a,k)
  have ixb {a b : A} (h : a < b) (k l : Sorts31.Clone) : ix a k < ix b l :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  have ixs (b : A) {k l : Sorts31.Clone} (h : k < l) : ix b k < ix b l :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,h⟩)
  let tagSrc (l : L) := src (ofLex l).1
  obtain ⟨K,ordK,inhK,hSec⟩ := comb L (A → Set ℕ)
  letI := ordK
  letI := inhK
  let F := Word L K
  let tag : F → F → I → Prop := Tagged tagSrc
  let nice (a : A) (T : Set F) := ∀ f ∈ T, ∀ g ∈ T, f ≠ g → tag f g (dst a)
  let Q := A ×ₗ Payload F
  obtain ⟨ordP,wfP⟩ := exists_wellFoundedLT (Payload F)
  letI := ordP
  letI := wfP
  let mk (a : A) (f : F) (T : Set F) : Q := toLex (a,⟨f,T⟩)
  let D : Diagram Q I F := {
    tag := tag
    irr := fun f i ⟨_, _, h, _⟩ ↦ h rfl
    det := fun _ _ _ _ ↦ tagged_det
    src := fun q ↦ src (ofLex q).1
    dst := fun q ↦ dst (ofLex q).1
    diff := fun q ↦ hdiff _
    s := fun q ↦ (ofLex q).2.single
    tails := fun q ↦ if nice (ofLex q).1 (ofLex q).2.rightSet then (ofLex q).2.rightSet else ∅
    valid := by intro q; split <;> simp_all [nice] }
  have tails {a : A} {f : F} {T : Set F} (hT : nice a T) : D.tails (mk a f T) = T := if_pos hT
  obtain ⟨W,ordW,inhW,hPrim⟩ := comb Q (F → F → ℕ)
  letI := ordW
  letI := inhW
  obtain ⟨ordF,_⟩ := exists_wellFoundedLT F
  letI := ordF
  exact ⟨Vertex Q W F, drawing D, cliqueFree D, by
    intro c
    let mat (x y : Q → W) (f g : F) := c (point x f) (point y g)
    obtain ⟨z,x,hx,he⟩ := hPrim mat
    let cs (q : Q) (f g : F) := mat (x q) z f g
    let pals (f g : F) (a : A) : Set ℕ := {n | ∃ T : Set F, nice a T ∧ g ∈ T ∧ cs (mk a f T) f g = n}
    let palc (v w : L → K) := pals ⟨v⟩ ⟨w⟩
    obtain ⟨z',x',hx',he'⟩ := hSec palc
    let leaf (t : L) : F := ⟨x' t⟩
    let d (t : L) := palc (x' t) z'
    have ptag {t u : L} (h : t < u) : tag (leaf t) (leaf u) (tagSrc t) := by
      have hs := (hx' t).tooth (hx' u) h
      exact ⟨t,rfl,hs.lt.ne,hs.prior⟩
    have ptag' {t u : L} (h : t < u) : tag (leaf u) (leaf t) (tagSrc t) := by
      rcases ptag h with ⟨s, hs, hn, hh⟩
      exact ⟨s, hs, hn.symm, fun v hv ↦ (hh v hv).symm⟩
    have spec {t u : L} (h : t < u) (a : A) : pals (leaf t) (leaf u) a = d t a := congrFun (he' t u h) a
    choose S hS using (fun a : A ↦ Sorts31.manyClones (fun k ↦ d (ix a k) a))
    obtain ⟨a,b,hab,hab',hpal⟩ := hshift S
    obtain ⟨k0,_,_,hk0,_,_⟩ := hS a (fun _ ↦ 0)
    let t := ix a k0
    let f := leaf t
    let T : Set F := {g | ∃ k, d (ix b k) b = S b ∧ leaf (ix b k) = g}
    have niceT : nice a T := by
      rintro _ ⟨kv, _, rfl⟩ _ ⟨kw, _, rfl⟩ hne
      rw [hab']
      rcases lt_trichotomy kv kw with h|rfl|h
      · exact ptag (ixs b h)
      · exact (hne rfl).elim
      · exact ptag' (ixs b h)
    let q := mk a f T
    obtain ⟨ku,kv,huv,hku,hkv,hh⟩ := hS b (fun k ↦ cs q f (leaf (ix b k)))
    let u := ix b ku
    let v := ix b kv
    let g := leaf u
    let h := leaf v
    have htu : t < u := ixb hab _ _
    have htv : t < v := ixb hab _ _
    have huv' : u < v := ixs b huv
    have hgT : g ∈ T := ⟨ku, hku,rfl⟩
    have hhT : h ∈ T := ⟨kv, hkv,rfl⟩
    let m := cs q f g
    have hm : m ∈ pals f g a := ⟨T,niceT,hgT,rfl⟩
    rw [spec htu a, show d t a = S a from hk0, hpal, ← hku, ← spec huv' b] at hm
    obtain ⟨T', niceT', hhT', hc'⟩ := hm
    let r := mk b g T'
    have hqr : q < r := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hab)
    let y₀ : Vertex Q W F := point (x q) f
    let y₁ : Vertex Q W F := point (x r) g
    let y₂ : Vertex Q W F := point z h
    have hg₁ : (drawing D).Adj y₀ y₁ := Or.inl ⟨q, (hx q).tooth (hx r) hqr, rfl, tails niceT ▸ hgT, ptag htu⟩
    have hg₂ : (drawing D).Adj y₀ y₂ := Or.inl ⟨q,hx q, rfl, tails niceT ▸ hhT, ptag htv⟩
    have hg₃ : (drawing D).Adj y₁ y₂ := Or.inl ⟨r,hx r, rfl, tails niceT' ▸ hhT', ptag huv'⟩
    have cm : c y₀ y₁ = m := congrFun (congrFun (he q r hqr) f) g
    exact ⟨y₀,y₁,y₂,hg₁,hg₂,hg₃, cm.trans hh, cm.trans hc'.symm⟩⟩

end Erdos595.Branching
