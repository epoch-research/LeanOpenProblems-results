import Submission.CubeTests

/-! Simultaneous ordinary frames and a common *real* plane on a positive proportion of
actual marks, starting with quadratic density and bounded bivariate equations in the
constant-midpoint branch of the iterated germ tower. The actual footprints of sites
and centers, and above all the movements between the retained frames, are preserved. -/

noncomputable section
namespace Erdos104.CubeTests
open TwoFrames Filter Germ Complex ComplexConjugate Finset QuarticCarrier MarkGeneric

variable {I H : Type*} (U : Ultrafilter I) (V : Ultrafilter H) {J : ℕ → Type*} [∀ n, Fintype (J n)]
variable {m : ℕ} {ν : ℕ→Type*} [∀ n, Finite (ν n)]

private theorem norm_unit {z : ℂ} (h : z*conj z=1) : ‖z‖=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  have e : ‖z‖^2=(1:ℝ) := by exact_mod_cast h
  nlinarith [norm_nonneg z]

/-- Ordinary realized rows. Every marked site and every center keeps its equality pattern
with every other entry at a frame. The designated squares move *between* frames. -/
structure Placements (M : ∀ n, Model U V (J n) m) (g : ∀ n, ν n→Vars (J n) m) where
  row : Bool → ∀ n, Values (J n) m ℂ
  fixed : ∀ n, (row false n).static = (row true n).static
  proper : ∀ t n, Admissible conj (row t n)
  sites : ∀ t n r s e f, (row t n).get (slot r e)=(row t n).get (slot s f) ↔
      ((M n).v U V).get (slot r e)=((M n).v U V).get (slot s f)
  moves : ∀ n i, (row false n).get (g n i)^2 ≠ (row true n).get (g n i)^2

variable {M : ∀ n, Model U V (J n) m} {g : ∀ n, ν n→Vars (J n) m}

theorem placements (hM : ∀ n, Admissible (bar U V) ((M n).v U V))
    (moving : ∀ n i (r : kC U), ((M n).v U V).get (g n i)^2 ≠ Germ.const r) :
    Nonempty (Placements U V M g) := by
  choose a b hf ha hb sig sep using fun n ↦ two_rows U V (g n) (M n) (hM n) (moving n)
  let F (t : Bool) (n : ℕ) := if t then b n else a n
  refine ⟨⟨F,hf,?_,?_,sep⟩⟩
  · intro t n; cases t <;> first | exact ha n | exact hb n
  · intro t n
    apply sig n; cases t <;> simp [F]

variable (L : Placements U V M g)

private def real (t : Bool) : RealFrame J m where
  z := fun i e ↦ (L.row t e.1).z i e.2
  center := fun e ↦ (L.row t e.1).center e.2
  unit := by
    intro e r
    rw [Complex.dist_eq]; apply norm_unit
    simpa only [map_sub] using (L.proper t e.1).unit e.2 r
  fourth := by
    intro e; apply norm_unit
    simpa only [map_sub,map_add] using (L.proper t e.1).fourth e.2
  distinct := fun e ↦ (L.proper t e.1).proper e.2
  coeffs := fun r a b n ↦ (L.row t n).d r a b
  nonzero := fun r n ↦ (L.proper t n).nonzero r
  zero := fun i e ↦ (L.proper t e.1).zero i e.2

/-- A code equality in each direction lets us relabel the *whole* set of slots uniformly
per row. No separate product-seed refinement of fiber or pair bounds is necessary. -/
private theorem label_factors {A K E : Type*} [Zero E] (f : A→K) (g : A→E)
    (he : ∀ a b, f a=f b → g a=g b) : ∃ T : K→E, ∀ a, T (f a)=g a := by
  classical
  let T (k : K) := if h : ∃ a, f a=k then g h.choose else 0
  refine ⟨T,fun a ↦ ?_⟩
  have h : ∃ u, f u=f a := ⟨a,rfl⟩
  dsimp only [T]; rw [dif_pos h]; exact he _ _ h.choose_spec

omit [∀ n, Fintype (J n)] [∀ n, Finite (ν n)] in
private theorem factors (t : Bool) (n : ℕ) : ∃ (T : LC U V→ℂ) (S : ℂ→LC U V),
    (∀ r e, T (((M n).v U V).get (slot r e))=(L.row t n).get (slot r e)) ∧
    (∀ r e, S ((L.row t n).get (slot r e))=((M n).v U V).get (slot r e)) := by
  let f (q : Fin 4 × J n) := ((M n).v U V).get (slot q.1 q.2)
  let h (q : Fin 4 × J n) := (L.row t n).get (slot q.1 q.2)
  obtain ⟨T,hT⟩ := label_factors f h (fun a b ↦ (L.sites t n _ _ a.2 b.2).mpr)
  obtain ⟨S,hS⟩ := label_factors h f (fun a b ↦ (L.sites t n _ _ a.2 b.2).mp)
  exact ⟨T,S,fun r e ↦ hT (r,e),fun r e ↦ hS (r,e)⟩

private theorem fiber_image {A B : Type*} [Field A] [Field B] {N : ℕ→ℕ} {fa : Sigma J→A} {fb : Sigma J→B}
    (T : ℕ→B→A) (fe : ∀ e, T e.1 (fb e)=fa e) (hf : LinearFibers N fa) : LinearFibers N fb := by
  classical
  obtain ⟨c,hc⟩ := hf
  exact ⟨c,fun n a ↦ (card_le_card (monotone_filter_right _ (fun j _ h ↦ (fe ⟨n,j⟩).symm.trans
    (congrArg (T n) h)))).trans (hc n (T n a))⟩

private def pair_image {A B : Type*} [Field A] [Field B] {N : ℕ→ℕ} {fa ga : Sigma J→A} {fb gb : Sigma J→B}
    (S : ℕ→A→B) (T : ℕ→B→A) (fs : ∀ e, S e.1 (fa e)=fb e) (gs : ∀ e, S e.1 (ga e)=gb e)
    (fe : ∀ e, T e.1 (fb e)=fa e) (ge : ∀ e, T e.1 (gb e)=ga e) (P : PairTags N fa ga) : PairTags N fb gb := by
  classical
  refine ⟨fun n ↦ (P.values n).image (S n),fun e ↦ mem_image.mpr ⟨_,P.memL e,fs e⟩,
    fun e ↦ mem_image.mpr ⟨_,P.memR e,gs e⟩,?_,?_⟩
  · obtain ⟨C,hC⟩ := P.linear; exact ⟨C,fun n ↦ card_image_le.trans (hC n)⟩
  · obtain ⟨c,hc⟩ := P.cap
    refine ⟨c,fun n a b ↦ (card_le_card (monotone_filter_right _ (fun j _ h ↦ ?_))).trans (hc n (T n a) (T n b))⟩
    exact ⟨(fe ⟨n,j⟩).symm.trans (congrArg (T n) h.1), (ge ⟨n,j⟩).symm.trans (congrArg (T n) h.2)⟩

/-- The original split abscissa label for a given role at the joint mark. -/
def source (M : ∀ n, Model U V (J n) m) (i : Fin 3) (e : Sigma J) := ((M e.1).v U V).z i e.2

/-- The common real plane for two proper joint realizations, with all density hypotheses
imposed on the **original field** labels. The same original mark set serves at both frames. -/
theorem germ_planes {N : ℕ→ℕ} {D : ℕ} (hN : Tendsto N atTop atTop)
    (hd : ∀ᶠ n in atTop, N n*N n ≤ D*Fintype.card (J n))
    (hM : ∀ n, Admissible (bar U V) ((M n).v U V))
    (moving : ∀ n i (r : kC U), ((M n).v U V).get (g n i)^2 ≠ Germ.const r)
    (Z : PairTags N (source U V M 1) (source U V M 2)) (za : LinearFibers N (source U V M 0)) :
    ∃ L : Placements U V M g, ∃ (r : ℕ→ℝ) (s : ℕ→ℂ) (d : ℕ→ℝ) (B : ℕ),
      (∀ n, r n ≠ 0 ∨ s n ≠ 0) ∧ ∃ᶠ n in atTop, Fintype.card (J n) < B*sectionCount J
        {e | ∀ t i, r e.1 * LiftedQuartic.height ((L.row t e.1).z i e.2) +
           2*(s e.1*((L.row t e.1).z i e.2)^2).re+d e.1=0} n := by
  classical
  obtain ⟨L⟩ := placements U V hM moving
  choose T S hT hS using factors U V L
  refine ⟨L,real_snapshot_planes (J:=J) false hN hd (real U V L) ?_ (fun t ↦ ?_) ?_⟩
  · intro t e; cases t
    · rfl
    · exact congrFun (L.fixed e.1).symm (.inl e.2)
  · exact pair_image (T t) (S t) (fun e ↦ hT t e.1 1 e.2) (fun e ↦ hT t e.1 2 e.2)
      (fun e ↦ hS t e.1 1 e.2) (fun e ↦ hS t e.1 2 e.2) Z
  · exact fiber_image (S false) (fun e ↦ hS false e.1 0 e.2) za

end Erdos104.CubeTests
