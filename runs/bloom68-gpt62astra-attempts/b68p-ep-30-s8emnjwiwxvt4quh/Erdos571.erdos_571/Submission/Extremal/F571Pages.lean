import Submission.Extremal.F571Basic
import Submission.Algebraic.BCRoots

/-! # The labelled rooted union family (arbitrary overlaps between different pages) -/
namespace Family571
open BC SimpleGraph Finset Fintype
noncomputable section
open Classical

/-- Distinct means distinct vertex maps, not pairwise disjoint vertex images.
The roots are a fixed *ordered* list. No constraints on extra host edges. -/
structure Pages {r a : ℕ} (T : SimpleGraph (Vertex r a)) (t : ℕ) {V : Type} (G : SimpleGraph V) where
  root : Fin r → V
  page : Fin t → T.Copy G
  inj : Function.Injective page
  agree : ∀ i k, page i (.inl k) = root k

variable {r a t : ℕ} {T : SimpleGraph (Vertex r a)} {V W : Type} {G : SimpleGraph V}

/-- There is no unused vertex and no extra edge (the reverse edge implication
is already built into `Copy`). This tests an exact union, not an induced copy in a host. -/
def Pages.Exact (P : Pages T t G) : Prop :=
  (∀ v, ∃ i x, P.page i x = v) ∧
  ∀ v w, G.Adj v w → ∃ i x y, T.Adj x y ∧ P.page i x = v ∧ P.page i y = w

lemma Pages.order_le [Fintype V] (P : Pages T t G) (hc : ∀ v, ∃ i x, P.page i x = v) :
    Fintype.card V ≤ r + t*a := by
  let f : Fin r ⊕ (Fin t × Fin a) → V := Sum.elim P.root fun p ↦ P.page p.1 (.inr p.2)
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨i,k|x,rfl⟩ := hc v
    · exact ⟨.inl k,(P.agree i k).symm⟩
    · exact ⟨.inr (i,x),rfl⟩
  simpa using Fintype.card_le_of_surjective f hs

/-- Compose *all* labelled pages with one injective graph homomorphism. -/
def Pages.post (P : Pages T t G) {K : SimpleGraph W} (f : Copy G K) : Pages T t K where
  root := f ∘ P.root
  page i := f.comp (P.page i)
  inj _ _ h := P.inj (Copy.ext fun x ↦ f.injective (DFunLike.congr_fun h x))
  agree i k := congrArg f (P.agree i k)

/-- A finite enumeration of all possible orders and all simple graphs of those orders. -/
def catalogue (s : ℕ) : Family := (range (s+1)).biUnion fun q ↦
  (univ : Finset (SimpleGraph (Fin q))).image (Sigma.mk q)

@[simp] lemma mem_catalogue {H : LGraph} {s : ℕ} : H ∈ catalogue s ↔ H.1 ≤ s := by
  rcases H with ⟨q,H⟩
  constructor
  · intro h
    obtain ⟨m,hm,hG⟩ := mem_biUnion.mp h
    obtain ⟨K,_,he⟩ := mem_image.mp hG
    have heq : m = q := congrArg Sigma.fst he
    simpa [heq, Nat.lt_succ_iff] using (mem_range.mp hm)
  · intro h
    exact mem_biUnion.mpr ⟨q,mem_range.mpr (Nat.lt_succ_of_le h),mem_image_of_mem _ (mem_univ H)⟩

/-- The Bukh–Conlon family of exact unions of `t` distinct labelled pages,
with *every* labelling on `Fin q` included. -/
def powerFamily (T : SimpleGraph (Vertex r a)) (t : ℕ) : Family :=
  (catalogue (r+t*a)).filter fun H ↦ ∃ P : Pages T t H.2, P.Exact

@[simp] lemma mem_powerFamily {H : LGraph} : H ∈ powerFamily T t ↔ ∃ P : Pages T t H.2, P.Exact := by
  constructor
  · exact fun h ↦ (mem_filter.mp h).2
  · rintro ⟨P,hP⟩
    exact mem_filter.mpr ⟨mem_catalogue.mpr (by simpa using P.order_le hP.1),P,hP⟩

/-- It even suffices to forbid only the bipartite members of the union family. -/
def bipFamily (T : SimpleGraph (Vertex r a)) (t : ℕ) := (powerFamily T t).filter fun H ↦ H.2.IsBipartite

@[simp] lemma mem_bipFamily {H : LGraph} : H ∈ bipFamily T t ↔ H ∈ powerFamily T t ∧ H.2.IsBipartite :=
  mem_filter

/-- The exact edge union of any indexed set of injective vertex placements. -/
def glue {U : Type} (T : SimpleGraph (Vertex r a)) (f : Fin t → Vertex r a ↪ U) : SimpleGraph U where
  Adj v w := ∃ i x y, T.Adj x y ∧ f i x = v ∧ f i y = w
  symm := ⟨fun _ _ ⟨i,x,y,h,hx,hy⟩ ↦ ⟨i,y,x,h.symm,hy,hx⟩⟩
  loopless := ⟨fun _ ⟨i,_,_,h,hx,hy⟩ ↦ h.ne ((f i).injective (hx.trans hy.symm))⟩

/-- Reify a set of pages in an arbitrary host: restrict to the used vertices,
keep only the used edges, and label by `Fin q`. The resulting member embeds
back into the host, not necessarily as an induced subgraph. -/
theorem Pages.realize (P : Pages T t G) (ht : 0 < t) :
    ∃ H ∈ powerFamily T t, H.2 ⊑ G := by
  let p (z : Fin t × Vertex r a) := P.page z.1 z.2
  let U := univ.image p
  let q := Fintype.card U
  let e : U ≃ Fin q := Fintype.equivFin U
  let g : Fin q ↪ V := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let y (i : Fin t) (x : Vertex r a) : ↥U := ⟨_,mem_image_of_mem p (mem_univ (i,x))⟩
  let f (i : Fin t) : Vertex r a ↪ Fin q := ⟨fun x ↦ e (y i x),fun _ _ he ↦
    (P.page i).injective (congrArg Subtype.val (e.injective he))⟩
  have gf (i : Fin t) (x : Vertex r a) : g (f i x) = P.page i x := by
    change (e.symm (e (y i x))).val = _
    rw [e.symm_apply_apply]
  let H := glue T f
  let j : Fin t := ⟨0,ht⟩
  let Q : Pages T t H := {
    root k := f j (.inl k)
    page i := ⟨⟨f i,fun {x y} h ↦ ⟨i,x,y,h,rfl,rfl⟩⟩,(f i).injective⟩
    inj := by
      intro i j he
      apply P.inj; ext x
      rw [← gf i, ← gf j]
      exact congrArg g (DFunLike.congr_fun he x)
    agree i k := g.injective ((gf i _).trans ((P.agree i k).trans ((P.agree j k).symm.trans (gf j _).symm))) }
  have hcov (v : Fin q) : ∃ i x, Q.page i x = v := by
    obtain ⟨⟨i,x⟩,_,he⟩ := mem_image.mp (e.symm v).prop
    exact ⟨i,x,g.injective ((gf i x).trans he)⟩
  refine ⟨⟨q,H⟩,mem_powerFamily.mpr ⟨Q,hcov,fun _ _ he ↦ he⟩,?_⟩
  refine ⟨⟨⟨g,?_⟩,g.injective⟩⟩
  rintro _ _ ⟨i,x,y,hxy,rfl,rfl⟩
  rw [gf,gf]; exact (P.page i).toHom.map_adj hxy

/-- No quantification over isomorphism classes or arbitrarily large vertex
types: the catalogue realizes exactly the anchored-copy obstruction. -/
theorem not_free_iff_pages (ht : 0 < t) : ¬ FamilyFree (powerFamily T t) G ↔ Nonempty (Pages T t G) := by
  constructor
  · intro h
    simp only [FamilyFree, not_forall, not_free] at h
    obtain ⟨H,hH,⟨f⟩⟩ := h
    obtain ⟨P,_⟩ := mem_powerFamily.mp hH
    exact ⟨P.post f⟩
  · rintro ⟨P⟩ h
    obtain ⟨H,hH,hc⟩ := P.realize ht
    exact h H hH hc

end
end Family571
