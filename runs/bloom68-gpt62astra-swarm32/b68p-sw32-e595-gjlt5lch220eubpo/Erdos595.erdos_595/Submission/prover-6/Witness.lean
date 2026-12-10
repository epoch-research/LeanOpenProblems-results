import Submission.Geometry
import Submission.Indices

/-! Two combs extract a common available color. The first comb freezes a whole matrix on
each level, while the second needs only a matrix of *sets of attainable colors*.
-/
namespace Erdos595.Construction
open SimpleGraph Set Function Comb
universe u

abbrev Arrow {V : Type u} (G : SimpleGraph V) : Prop := ∀ c : V → V → ℕ, ∃ x y z,
    G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ c x y = c x z ∧ c x y = c y z

lemma inf_of_arrow {V : Type u} {G : SimpleGraph V} (h : Arrow G) : Infinite V := by
  classical
  apply not_finite_iff_infinite.mp
  intro hV
  letI := Fintype.ofFinite V
  let e := Fintype.equivFin V
  obtain ⟨x,y,z,-,-,hyz,he,-⟩ := h (fun _ a ↦ (e a).val)
  exact hyz.ne (e.injective (Fin.ext he))

private def Tag {L K I : Type u} [LinearOrder L] (src : L→I) (f g : L→K) (i : I) : Prop :=
  ∃ t, (∀ k<t, f k = g k) ∧ f t ≠ g t ∧ src t = i
private lemma tagIrr {L K I : Type u} [LinearOrder L] (src:L→I) (f : L→K) (i : I) : ¬Tag src f f i := by
  rintro ⟨t,-,h,-⟩; exact h rfl
private lemma tagUniq {L K I : Type u} [LinearOrder L] (src:L→I) (f g : L→K) (i j : I)
    (hi:Tag src f g i) (hj:Tag src f g j) : i=j := by
  rcases hi with ⟨k,h₁,h₂,rfl⟩; rcases hj with ⟨l,h₃,h₄,rfl⟩
  exact congrArg src (unique_diff h₁ h₂ h₃ h₄)
private lemma tagSymm {L K I : Type u} [LinearOrder L] {src:L→I} {f g : L→K} {i:I}
    (h:Tag src f g i) : Tag src g f i := by
  obtain ⟨k,h₁,h₂,e⟩ := h; exact ⟨k,fun j hj ↦ (h₁ j hj).symm,h₂.symm,e⟩

private structure Packet (F : Type u) where
  marker : F
  target : Set F

private theorem repeat_nat (f : ULift.{u} (Set ℕ) → ℕ) : ∃ i j, i ≠ j ∧ f i = f j := by
  have h : ¬ Injective f := fun hi ↦ cantor_injective (f ∘ ULift.up) (hi.comp ULift.up_injective)
  obtain ⟨x,y,he,hne⟩ := not_injective_iff.mp h
  exact ⟨x,y,hne,he⟩

theorem witness : ∃ (V : Type u) (G : SimpleGraph V), G.CliqueFree 4 ∧ Arrow G := by
  classical
  obtain ⟨A,I,Z,oA,wA,oZ,wZ,src,dst,ne,shift,clones⟩ := indices.{u}
  letI := oA; letI := wA; letI := oZ; letI := wZ
  let L := A ×ₗ Z
  let ar (t : L) : A := (ofLex t).1
  let uTag (t : L) := src (ar t)
  obtain ⟨K₀,l₀,secondary⟩ := alphabet L (A → Set ℕ)
  letI := l₀
  let F := Lex (L → K₀)
  let tag (f g : F) (i : I) := Tag uTag (ofLex f) (ofLex g) i
  let ok (a : A) (T : Set F) := ∀ f∈T, ∀ g∈T, f≠g → tag f g (dst a)
  let P := Packet F
  obtain ⟨lP,wP⟩ := exists_wellFoundedLT P
  letI := lP; letI := wP
  let Q := A ×ₗ P
  let mk (a:A) (f:F) (T:Set F) : Q := toLex (a, ⟨f,T⟩)
  let qa (q:Q) := (ofLex q).1
  let qs (q:Q) := (ofLex q).2.marker
  let qt (q:Q) := (ofLex q).2.target
  let sets (q:Q) : Set F := if ok (qa q) (qt q) then qt q else ∅
  have hok (q:Q) : ok (qa q) (sets q) := by
    dsimp only [sets]
    split_ifs with h
    · exact h
    · exact fun f hf ↦ False.elim hf
  have sets_mk (a:A) (f:F) (T:Set F) (h:ok a T) : sets (mk a f T)=T := if_pos h
  obtain ⟨K,lK,primary⟩ := alphabet Q (F → F → ℕ)
  letI := lK
  let V := Vertex Q K F
  let G : SimpleGraph V := branchGraph (src ∘ qa) tag qs sets
  refine ⟨V,G, branch_fourFree _ (dst ∘ qa) tag qs sets (fun f ↦ tagIrr uTag (ofLex f))
    (fun f g ↦ tagUniq uTag (ofLex f) (ofLex g)) hok (fun q ↦ ne (qa q)), ?_⟩
  intro c
  let vtx (x : Q → K) (f:F) : V := toLex (toLex x,f)
  let col (x y : Q → K) (f g:F) := c (vtx x f) (vtx y g)
  obtain ⟨z,x,hxz,hxx⟩ := primary col
  let D (q:Q) (f g:F) := col (x q) z f g
  have hD (q r:Q) (h:q<r) (f g:F) : col (x q) (x r) f g = D q f g :=
    congrFun (congrFun (hxx q r h) f) g
  let S (f g:F) (a:A) : Set ℕ := {m | ∃ T:Set F, ok a T ∧ g∈T ∧ D (mk a f T) f g = m}
  obtain ⟨z',x',split',eq'⟩ := secondary (fun f g ↦ S (toLex f) (toLex g))
  let tooth (t:L) : F := toLex (x' t)
  have htag {t u:L} (h:t<u) : tag (tooth t) (tooth u) (uTag t) :=
    let hs := (split' t).tooth (split' u) h
    ⟨t,hs.eq_prior,hs.arc.ne,rfl⟩
  let palette (t:L) := S (tooth t) (toLex z') (ar t)
  have hpal {t u:L} (h:t<u) : S (tooth t) (tooth u) (ar t) = palette t := congrFun (eq' t u h) (ar t)
  choose large e he using fun a:A ↦ clones (fun z₀:Z ↦ palette (toLex (a,z₀)))
  obtain ⟨a,b,hab,comp,same⟩ := shift large
  let t : L := toLex (a, e a ⟨∅⟩)
  let k (i : ULift.{u} (Set ℕ)) : L := toLex (b,e b i)
  let T : Set F := Set.range (fun i ↦ tooth (k i))
  have goodT : ok a T := by
    intro f hf g hg hne
    obtain ⟨i,rfl⟩ := hf; obtain ⟨j,rfl⟩ := hg
    rcases lt_trichotomy (k i) (k j) with hij|hij|hij
    · rw [comp]; exact htag hij
    · exact (hne (congrArg tooth hij)).elim
    · rw [comp]; exact tagSymm (htag hij)
  let q := mk a (tooth t) T
  have hqcol (i : ULift.{u} (Set ℕ)) : D q (tooth t) (tooth (k i)) ∈ large a := by
    have h := hpal (show t < k i from Prod.Lex.lt_iff.mpr (Or.inl hab))
    change S (tooth t) (tooth (k i)) a = palette t at h
    rw [←he a ⟨∅⟩, ←h]
    exact ⟨T,goodT,⟨i,rfl⟩,rfl⟩
  obtain ⟨i,j,hne,hij⟩ := repeat_nat fun i ↦ D q (tooth t) (tooth (k i))
  have kinj : Injective k := fun i j hk ↦ (e b).injective (congrArg Prod.snd hk)
  obtain ⟨u,v,hu,hv,huv,hcol⟩ : ∃ u v : L, (∃i,k i = u) ∧ (∃j,k j = v) ∧ u < v ∧
      D q (tooth t) (tooth u) = D q (tooth t) (tooth v) := by
    rcases lt_or_gt_of_ne (kinj.ne hne) with h|h
    · exact ⟨_,_,⟨i,rfl⟩,⟨j,rfl⟩,h,hij⟩
    · exact ⟨_,_,⟨j,rfl⟩,⟨i,rfl⟩,h,hij.symm⟩
  obtain ⟨i,rfl⟩ := hu; obtain ⟨j,rfl⟩ := hv
  have hs : S (tooth (k i)) (tooth (k j)) b = large a := (hpal huv).trans ((he b i).trans same.symm)
  have hm := hqcol i
  rw [← hs] at hm
  obtain ⟨U,hU,hmU,hval⟩ := hm
  let r := mk b (tooth (k i)) U
  have hqr : q < r := Prod.Lex.lt_iff.mpr (Or.inl hab)
  have htu (i:ULift.{u} (Set ℕ)) : t < k i := Prod.Lex.lt_iff.mpr (Or.inl hab)
  have memT (i:ULift.{u} (Set ℕ)) : tooth (k i) ∈ sets q := by rw [sets_mk _ _ _ goodT]; exact ⟨i,rfl⟩
  have memU : tooth (k j) ∈ sets r := by rw [sets_mk _ _ _ hU]; exact hmU
  refine ⟨vtx (x q) (tooth t),vtx (x r) (tooth (k i)),vtx z (tooth (k j)), ?_,?_,?_,?_,?_⟩
  · exact Or.inl ⟨q,(hxz q).tooth (hxz r) hqr,rfl,memT i,htag (htu _)⟩
  · exact Or.inl ⟨q,hxz q,rfl,memT j,htag (htu _)⟩
  · exact Or.inl ⟨r,hxz r,rfl,memU,htag huv⟩
  · exact (hD q r hqr _ _).trans hcol
  · exact (hD q r hqr _ _).trans hval.symm
end Erdos595.Construction
