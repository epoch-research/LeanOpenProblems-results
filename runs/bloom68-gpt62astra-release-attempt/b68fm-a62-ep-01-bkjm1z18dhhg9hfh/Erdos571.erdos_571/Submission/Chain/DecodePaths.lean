import Submission.Chain.DecodeBase

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Path menus in a clean family of whole rows. All subpaths are *positioned*;
in particular their orientation is read from their first vertex in the whole tree. -/
namespace SC.Decode
open Finset TreeCount
open scoped Classical
noncomputable section

/-- The tests on a whole labelled row. For a path we allow arbitrary changes to
its position map outside `0,…,j`; only the participating roles matter. -/
structure CleanRow (k : ℕ) (m : ℕ → ℕ) (a b : ℕ) (H : Host) (o : Bool) (M : ℕ) (f : Lab) : Prop where
  row : f ∈ rows (chain k m a b) H o
  path : ∀ j, 2≤j → j≤k → ∀ v, PathPlacement (chain k m a b) j v →
    ¬ Ample (pathForm j) H (xor ((chain k m a b).side (v 0)) o) M (f ∘ v)
  guard : ∀ l h, Within a b l h → ¬ Ample (intGuard k m a b l h) H o M f

abbrev PathCap (k M A : ℕ) : Prop := ∀ H : Host, ∀ d, d≤k → ∀ t z,
  (Long.fiber (Long.lit H t (fun _ _ ↦ M) d) (Long.ends d) z).card ≤ A

variable {k a b : ℕ} {m : ℕ → ℕ} {H : Host} {o : Bool} {M A : ℕ}
local notation "T" => chain k m a b

/-- Every window of a clean positioned path is a tested position of the ambient tree. -/
lemma clean_window {f : Lab} (clean : CleanRow k m a b H o M f) (val : (T).Valid)
    {d v} (p : PathPlacement T d v) (hd : d≤k) :
    Long.window 0 d (f ∘ v) ∈ Long.lit H (xor ((T).side (v 0)) o) (fun _ _ ↦ M) d := by
  let t := xor ((T).side (v 0)) o
  have r : Long.window 0 d (f ∘ v) ∈ Long.paths H d t := by
    simpa only [Long.phase_zero] using Long.window_row (p.fits val (row_fits clean.row)) (a:=0) (t:=d) (by omega)
  apply mem_filter.mpr ⟨r,?_⟩
  intro s j hj _ hs
  let w (i : ℕ) := v (s+i)
  have small := clean.path j hj (by omega) w (p.segment hs)
  have color : xor ((T).side (w 0)) o = Long.phase s t := by
    simp only [w, Nat.add_zero, p.side val (by omega : s≤d),path_side,Long.phase,Long.bit,t,Bool.xor_assoc]
  rw [color] at small
  intro ha; apply small
  apply (ample_congr (f:=Long.window s j (Long.window 0 d (f ∘ v))) ?_).mp ha
  intro x hx; have hx' := mem_path_verts.mp ((path_valid j).1 hx)
  simp only [Long.window_at _ hx',Long.window_at _ (by omega : s+x≤d),Nat.zero_add,Function.comp_apply,w]

/-- If both ends are fixed, every slot has at most `A` possible labels. -/
theorem path_labels {F : Finset Lab} (clean : ∀ f∈F, CleanRow k m a b H o M f) (val : (T).Valid)
    (cap : PathCap k M A) {d v} (p : PathPlacement T d v) (hd : d≤k)
    (first : Fixed F (v 0)) (last : Fixed F (v d)) {j} (hj : j≤d) : (labels F (v j)).card ≤ A := by
  by_cases ne : F.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne,labels]
  obtain ⟨g,hg⟩ := ne
  let t := xor ((T).side (v 0)) o
  let S := Long.fiber (Long.lit H t (fun _ _ ↦ M) d) (Long.ends d) (g (v 0),g (v d))
  apply (card_le_card (t:=labels S j) ?_).trans (card_image_le.trans (cap H d hd t _))
  intro y hy; obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
  let u := Long.window 0 d (f ∘ v)
  have h (x : ℕ) (hx : x≤d) : u x=f (v x) := by simp [u,hx]
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨clean_window (clean f hf) val p hd, Prod.ext
    ((h 0 (by omega)).trans (first f hf g hg)) ((h d le_rfl).trans (last f hf g hg))⟩,h j hj⟩

/-- A restriction of the whole fit does not change the global role or side labels. -/
lemma guard_fit_chain {l h f} (w : Within a b l h) (fit : (T).Fits H o f) :
    (intGuard k m a b l h).Fits H o f := by
  have wb : Within a b a b := ⟨le_rfl,by have := w.1; have := w.2; omega,le_rfl⟩
  exact intGuard_fits wb w (by simpa only [intGuard_full] using fit)

/-- Promote a positioned path of a subinterval to a positioned path of the original chain. -/
lemma path_to_chain {l h d v} (w : Within a b l h) (p : PathPlacement (intGuard k m a b l h) d v) :
    PathPlacement T d v :=
  let sub := intGuard_sub_chain (k:=k) (m:=m) w
  ⟨p.injOn,fun j hj ↦ sub.1 (p.mem j hj),fun j hj ↦ (p.join j hj).imp (@sub.2 _) (@sub.2 _)⟩

end
end SC.Decode
