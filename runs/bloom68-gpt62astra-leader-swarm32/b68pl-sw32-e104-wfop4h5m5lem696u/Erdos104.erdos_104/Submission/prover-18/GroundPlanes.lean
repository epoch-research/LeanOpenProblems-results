import Submission.PlaneRow
import Submission.GroundCaps
import Submission.GroundModel

/-! A positive proportion of a genuine selected ground-midpoint row has planar two-frame
records. The old/new labels of either mutable site number at most the original row width;
each specified pair of squared old tags retains at most eight actual marks. -/
noncomputable section
namespace Erdos104.StaticFront
open Filter Finset SplitGerms CubeTests QuarticCarrier ComplexConjugate

theorem siteR_eq_old (A : Row) (r : Fin 3) (e : A.E) : A.siteR r e=old A r e := by fin_cases r <;> rfl

variable {m : ℕ} {R : ℕ → Row} {W : ∀ n, Finset (R n).E} (G : ∀ n, GroundModel (R n) (W n) m)

private abbrev tag {A : Type*} (e : A) : Vars A m := site 1 e

private abbrev Frame := Placements H H (fun n ↦ (G n).model) (fun _ e ↦ tag (m:=m) e)

/-- Extract the true old labels for comparing ordinals at both snapshots of a selected row. -/
private theorem old_sites (L : Frame G) (t) (n) (r s) (e f : W n) :
    (L.row t n).z r e = (L.row t n).z s f ↔ old (R n) r e.val = old (R n) s f.val := by
  have hh := L.sites t n r.castSucc s.castSucc e f
  change (L.row t n).z r e = (L.row t n).z s f ↔ ((G n).model.v H H).z r e = ((G n).model.v H H).z s f at hh
  simpa only [(G n).model_sites,siteR_eq_old,sub_left_inj] using hh

/-- A relabeling from an image that preserves equality cannot enlarge its cardinal. -/
private theorem paired_size {I A B : Type*} [Inhabited B] [Fintype I] [DecidableEq A] [DecidableEq B]
    (f : I→A) (g : I→B) (T : Finset A) (has : ∀ e, f e∈T)
    (he : ∀e e', f e=f e' → g e=g e') : (univ.image g).card≤T.card := by
  classical
  let lift (x : A) := if h : ∃e, f e=x then g h.choose else default
  have good (e : I) : lift (f e)=g e := by
    have h : ∃j, f j=f e := ⟨e,rfl⟩
    dsimp only [lift]; rw [dif_pos h]; exact he _ _ h.choose_spec
  exact (card_le_card (image_subset_iff.mpr fun e _ ↦ mem_image.mpr ⟨f e,has e,good e⟩)).trans
    (card_image_le (s:=T) (f:=lift))

private theorem small_square_pair {I : Type*} [Fintype I] (f g : I→ℂ)
    (h : ∀x y, (univ.filter (fun e ↦ f e=x ∧ g e=y)).card ≤ 2) (x y : ℂ) :
    (univ.filter (fun e ↦ f e^2=x ∧ g e^2=y)).card ≤ 8 := by
  classical
  let S := univ.filter (fun e ↦ f e^2=x ∧ g e^2=y)
  change S.card ≤ 8
  rcases S.eq_empty_or_nonempty with hs|⟨j,hj⟩
  · simp [hs]
  let F (a:ℂ) : Finset ℂ := {a,-a}
  have bf (a : ℂ) : (F a).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have mem' (a b : ℂ) (h : a^2=b^2) : a ∈ F b := by simpa [F] using sq_eq_sq_iff_eq_or_eq_neg.mp h
  let T := (F (f j)) ×ˢ (F (g j))
  let pair (i : I) := (f i,g i)
  have bound : T.card ≤ 4 := (card_product ..).le.trans (Nat.mul_le_mul (bf _) (bf _))
  obtain ⟨hx,hy⟩ := (mem_filter.mp hj).2
  refine (card_le_mul_card_image_of_maps_to (f:=pair) (t:=T) (fun e he ↦ ?_) 2 (fun b _ ↦ ?_)).trans
    (Nat.mul_le_mul_left 2 bound)
  · obtain ⟨hx',hy'⟩ := (mem_filter.mp he).2
    exact mem_product.mpr ⟨mem' _ _ (hx'.trans hx.symm),mem' _ _ (hy'.trans hy.symm)⟩
  · obtain ⟨x',y'⟩ := b
    apply le_trans _ (h x' y'); apply card_le_card; intro i hi
    obtain ⟨_,hh⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst hh,congrArg Prod.snd hh⟩

private theorem norm_sub_one {z c : ℂ} (h : (z-c)*(conj z-conj c)=1) : ‖z-c‖=1 := by
  rw [← map_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  have hh : ‖z-c‖^2=(1:ℝ) := by exact_mod_cast h
  nlinarith [norm_nonneg (z-c)]

private def to_row (L : Frame G) (n) (S : Finset ↥(W n)) (r : ℝ) (s : ℂ) (d : ℝ)
    (hn : r≠0 ∨ s≠0) (on : ∀e∈S, ∀ t i, r*LiftedQuartic.height ((L.row t n).z i e)+2*(s*((L.row t n).z i e)^2).re+d=0) :
    PlaneRows.Row S (R n).width := by
  classical
  let z (t i) (e : S) := (L.row t n).z i e.val
  let q (t) (e : S) := (L.row t n).center e.val
  have site_eq (t r s) (e f : S) : z t r e = z t s f ↔ old (R n) r e.val.val = old (R n) s f.val.val :=
    old_sites G L t n r s e.val f.val
  refine ⟨z,q,?_,?_,?_,fun t e ↦ (L.proper t n).proper e.val,
    fun e ↦ congrFun (L.fixed n) (.inl e.val),fun e ↦ L.moves n e.val,?_,?_,r,s,d,hn,fun t i e ↦ on e.val e.2 t i⟩
  · intro x y he
    apply Subtype.ext; apply Subtype.ext; apply (R n).split.inj_Z
    have ho := (L.sites false n 3 3 x.val y.val).mp he
    change ((G n).model.v H H).center x.val = ((G n).model.v H H).center y.val at ho
    simpa only [(G n).model_center,sub_left_inj] using ho
  · intro t e i; rw [Complex.dist_eq]; exact norm_sub_one ((L.proper t n).unit e.val i)
  · intro t e
    apply norm_sub_one
    simpa only [map_add] using (L.proper t n).fourth e.val
  · intro i
    apply le_trans _ (old_range_le (W n) i)
    exact paired_size (fun e : S ↦ old (R n) i e.val.val) _ _ (fun e ↦ mem_image_of_mem _ e.val.property)
      (fun e f h ↦ Prod.ext ((site_eq false i i e f).mpr h) ((site_eq true i i e f).mpr h))
  · apply small_square_pair
    intro x y
    let E := univ.filter (fun e : S ↦ z false 1 e=x ∧ z false 2 e=y)
    change E.card ≤ 2
    rcases E.eq_empty_or_nonempty with he|⟨v,hv⟩
    · simp [he]
    apply le_trans _ (old_pair_le (W n) 1 2 (by decide) (old (R n) 1 v.val.val) (old (R n) 2 v.val.val))
    apply card_le_card_of_injOn (fun e : S ↦ e.val.val) _ (Subtype.val_injective.comp Subtype.val_injective).injOn
    intro e he
    obtain ⟨ex,ey⟩ := (mem_filter.mp he).2; obtain ⟨vx,vy⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨e.val.property,(site_eq false 1 1 e v).mp (ex.trans vx.symm), (site_eq false 2 2 e v).mp (ey.trans vy.symm)⟩

include G in
/-- Reindexed selected rows suffice. All source data but density and diverging width have
already been included in the actual `GroundModel`, not imposed at its ordinary frames. -/
theorem frequent_planes {D : ℕ} (hw : Tendsto (fun n ↦ (R n).width) atTop atTop)
    (hd : ∀ n, (R n).width^2 ≤ D*(W n).card) : ∃ C, ∃ᶠ n in atTop,
      ∃ S : Finset ↥(W n), (R n).width^2 ≤ C*S.card ∧ Nonempty (PlaneRows.Row S (R n).width) := by
  classical
  let shift (n : ℕ) := SplitGerms.diag H (G n).h
  let M (n) := (G n).model
  have src (r : Fin 3) : source H H M r = centered R W shift r := by
    funext e; change ((G e.1).model.v H H).z r e.2 = _; rw [(G e.1).model_sites,siteR_eq_old]; rfl
  have hden : ∀ᶠ n in atTop, (R n).width*(R n).width ≤ D*Fintype.card ↥(W n) :=
    .of_forall (fun n ↦ by simpa only [Fintype.card_coe,pow_two] using hd n)
  obtain ⟨L,r,s,d,B,hn,large⟩ := germ_planes H H (M:=M) (g:=fun _ e ↦ tag e) hw hden (fun n ↦ (G n).admissible)
    (fun n e ↦ (G n).moves e) (by rw [src,src]; exact centered_pairTags R W shift)
    (by rw [src]; exact centered_linearFibers R W shift)
  refine ⟨D*B,large.mono (fun n h ↦ ?_)⟩
  let P (e : ↥(W n)) := ∀ t i, r n * LiftedQuartic.height ((L.row t n).z i e)+2*(s n*((L.row t n).z i e)^2).re+d n=0
  let S := univ.filter P
  have hcard : (W n).card ≤ B*S.card := by simpa [MarkGeneric.sectionCount,P,S] using h.le
  refine ⟨S,(hd n).trans ?_, ⟨to_row G L n S (r n) (s n) (d n) (hn n) (fun _ h ↦ (mem_filter.mp h).2)⟩⟩
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hcard

end Erdos104.StaticFront
