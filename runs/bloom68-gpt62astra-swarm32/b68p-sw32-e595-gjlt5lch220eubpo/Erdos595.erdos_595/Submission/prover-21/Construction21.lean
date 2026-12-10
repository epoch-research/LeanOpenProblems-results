import Submission.Flag21
import Submission.ER

/-! # Two consecutive end-homogeneous combs, with palette-valued secondary colors -/
namespace Erdos595.Main21
open SimpleGraph Comb Flag Function Set

abbrev Triangle {V : Type*} (G : SimpleGraph V) (c : V → V → ℕ) :=
  ∃ x y z : V, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ c x y = c x z ∧ c x y = c y z

private lemma mono_two {X : Type} [LinearOrder X] {a b : X} (h : a < b) :
    StrictMono (![a,b] : Fin 2 → X) := by
  apply Fin.strictMono_iff_lt_succ.2
  intro i
  fin_cases i
  exact h

private theorem index_exists : ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I),
    ∀ d : I → I → Set ℕ, ∃ i j k, i < j ∧ j < k ∧ d i j = d j k := by
  obtain ⟨I,o,w,h⟩ := Partition.erdosRado (Fin 3) (Set ℕ) 2
  letI := o
  letI := w
  refine ⟨I,o,w,?_⟩
  intro d
  obtain ⟨g,b,hg⟩ := h (fun v ↦ d (v 0) (v 1))
  have h₁ := hg ![0,1] (mono_two (by decide))
  have h₂ := hg ![1,2] (mono_two (by decide))
  exact ⟨g 0, g 1, g 2, g.strictMono (by decide), g.strictMono (by decide), h₁.trans h₂.symm⟩

private structure Seed where
  val : Set ℕ

private theorem copies_exists (B : Type) [LinearOrder B] [WellFoundedLT B] :
    ∃ (R : Type) (_ : LinearOrder R) (_ : WellFoundedLT R),
    ∀ p : R → Set ℕ, ∃ (s : Set ℕ) (e : B ↪o R), ∀ v, p (e v)=s := by
  obtain ⟨R,o,w,h⟩ := Partition.erdosRado B (Set ℕ) 1
  letI := o
  letI := w
  refine ⟨R,o,w,?_⟩
  intro p
  obtain ⟨e,s,hs⟩ := h (fun u ↦ p (u 0))
  refine ⟨s,e,fun v ↦ hs (fun _ ↦ v) ?_⟩
  intro i j hij
  omega

private theorem seed_collision [LinearOrder Seed] (c : Seed → ℕ) :
    ∃ p q : Seed, p < q ∧ c p=c q := by
  have h : ¬Injective (c ∘ Seed.mk) := cantor_injective _
  obtain ⟨p,q,hpq,he⟩ := not_injective_iff.mp h
  have hn : (⟨p⟩ : Seed) ≠ ⟨q⟩ := fun h ↦ he (congrArg Seed.val h)
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · exact ⟨⟨p⟩,⟨q⟩,hlt,hpq⟩
  · exact ⟨⟨q⟩,⟨p⟩,hlt,hpq.symm⟩

private structure Detail (I F : Type) where
  dst : I
  root : F
  cap : Set F

/-- An unordered first-difference tag for slots. -/
private def tag {L K I : Type} [LinearOrder L] (src : L → I) (f g : L → K) (i : I) :=
  ∃ l, src l=i ∧ (∀ t<l, f t=g t) ∧ f l ≠ g l

private lemma tag_ne {L K I : Type} [LinearOrder L] {src : L → I} {f g : L → K} {i : I}
    (h : tag src f g i) : f ≠ g := by
  obtain ⟨l,hl,hp,he⟩ := h
  exact fun eq ↦ he (congrFun eq l)

private lemma tag_uniq {L K I : Type} [LinearOrder L] {src : L → I} {f g : L → K} {i j : I}
    (h : tag src f g i) (h' : tag src f g j) : i=j := by
  obtain ⟨l,rfl,hl,hf⟩ := h
  obtain ⟨r,rfl,hr,hg⟩ := h'
  rcases lt_trichotomy l r with h|h|h
  · exact (hf (hr _ h)).elim
  · exact congrArg _ h
  · exact (hg (hl _ h)).elim

private lemma tag_symm {L K I : Type} [LinearOrder L] {src : L → I} {f g : L → K} {i : I}
    (h : tag src f g i) : tag src g f i := by
  obtain ⟨l,hl,hp,he⟩ := h
  exact ⟨l,hl,fun t ht ↦ (hp t ht).symm,he.symm⟩

/-- A small-universe witness: every (even nonsymmetric) edge-labeling has a
monochromatic triangle, while four mutually adjacent vertices are impossible. -/
theorem example_exists : ∃ (V : Type) (G : SimpleGraph V),
    (∀ x y z w : V, G.Adj x y → G.Adj x z → G.Adj x w → G.Adj y z → G.Adj y w →
      G.Adj z w → False) ∧ ∀ c : V → V → ℕ, Triangle G c := by
  classical
  obtain ⟨I,oI,wI,hI⟩ := index_exists
  letI := oI
  letI := wI
  obtain ⟨oB,wB⟩ := exists_wellFoundedLT Seed
  letI := oB
  letI := wB
  obtain ⟨R,oR,wR,hR⟩ := copies_exists Seed
  letI := oR
  letI := wR
  let L := I ×ₗ (I ×ₗ R)
  let lev (i j : I) (r : R) : L := toLex (i,toLex (j,r))
  let src (l : L) : I := (ofLex l).1
  obtain ⟨K,oK,hK⟩ := Comb.alphabet L (I → I → Set ℕ)
  letI := oK
  let F := L → K
  let Valid (j : I) (T : Set F) := ∀ f ∈ T, ∀ g ∈ T, f ≠ g → tag src f g j
  obtain ⟨oA,wA⟩ := exists_wellFoundedLT (Detail I F)
  letI := oA
  letI := wA
  let Q := I ×ₗ Detail I F
  let level (i j : I) (f : F) (T : Set F) : Q := toLex (i, ⟨j,f,T⟩)
  let D : Labels Q I F := {
    src := fun q ↦ (ofLex q).1, dst := fun q ↦ (ofLex q).2.dst
    root := fun q ↦ (ofLex q).2.root, cap := fun q ↦ (ofLex q).2.cap
    tag := tag src, tag_unique := tag_uniq, tag_ne := tag_ne }
  obtain ⟨W,oW,hW⟩ := Comb.alphabet Q (F → F → ℕ)
  letI := oW
  refine ⟨Labels.V Q F W, D.graph, fun _ _ _ _ ↦ D.no_four, ?_⟩
  intro c
  -- First extraction: freeze the matrix of colors on every primary split.
  let C (x y : Q → W) (f g : F) : ℕ := c (x,f) (y,g)
  obtain ⟨z,x,hxz,hC⟩ := hW C
  let M (q : Q) := C (x q) z
  let S (f g : F) (i j : I) : Set ℕ := {m | ∃ T : Set F, Valid j T ∧ g∈T ∧ M (level i j f T) f g=m}
  -- Only the possible natural-number colors, not the sets which realize them,
  -- are sent back as the secondary profiles.
  obtain ⟨s,y,hys,hS⟩ := hK S
  let P (i j : I) (r : R) := S (y (lev i j r)) s i j
  choose A e he using fun i j ↦ hR (P i j)
  obtain ⟨i,j,k,hij,hjk,hA⟩ := hI A
  let t := lev i j (e i j ⟨∅⟩)
  let u (p : Seed) := lev j k (e j k p)
  have tu (p : Seed) : t < u p := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hij)
  have uu {p p' : Seed} (h : p < p') : u p < u p' := by
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,
      Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,(e j k).strictMono h⟩)⟩)
  have tagY {l l' : L} (h : l < l') : tag src (y l) (y l') (src l) := by
    have hh := (hys l).tooth (hys l') h
    exact ⟨l, rfl, hh.eq_prior, hh.arc.ne⟩
  let T := Set.range (fun p ↦ y (u p))
  have hT : Valid j T := by
    rintro _ ⟨p,rfl⟩ _ ⟨p',rfl⟩ hn
    rcases lt_trichotomy p p' with hl|heq|hl
    · exact tagY (uu hl)
    · exact (hn (heq ▸ rfl)).elim
    · exact tag_symm (tagY (uu hl))
  let q := level i j (y t) T
  let col (p : Seed) := M q (y t) (y (u p))
  obtain ⟨p,p',hpp,hm⟩ := seed_collision col
  have hpall : col p ∈ S (y t) (y (u p)) i j := ⟨T,hT,⟨p,rfl⟩,rfl⟩
  have h₁ := congrFun (congrFun (hS t (u p) (tu p)) i) j
  have h₂ := congrFun (congrFun (hS (u p) (u p') (uu hpp)) j) k
  have h₃ : S (y t) s i j = A i j := he i j ⟨∅⟩
  have h₄ : S (y (u p)) s j k = A j k := he j k p
  have hmem : col p ∈ S (y (u p)) (y (u p')) j k := by
    rw [h₂,h₄,←hA,←h₃,←h₁]
    exact hpall
  obtain ⟨T',hT',hp',hcol⟩ := hmem
  let q' := level j k (y (u p)) T'
  have hqq' : q < q' := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hij)
  let v : Labels.V Q F W := (x q, y t)
  let v' : Labels.V Q F W := (x q', y (u p))
  let v'' : Labels.V Q F W := (z, y (u p'))
  have hvv' : D.At v v' q := ⟨(hxz q).tooth (hxz q') hqq',hij,hT,rfl,⟨p,rfl⟩,tagY (tu p)⟩
  have hvv'' : D.At v v'' q := ⟨hxz q,hij,hT,rfl,⟨p',rfl⟩,tagY (tu p')⟩
  have hv'v'' : D.At v' v'' q' := ⟨hxz q',hjk,hT',rfl,hp',tagY (uu hpp)⟩
  have hm₁ : c v v' = col p := congrFun (congrFun (hC q q' hqq') (y t)) (y (u p))
  exact ⟨v,v',v'', Or.inl ⟨q,hvv'⟩, Or.inl ⟨q,hvv''⟩, Or.inl ⟨q',hv'v''⟩,
    hm₁.trans hm, hm₁.trans hcol.symm⟩

end Erdos595.Main21
