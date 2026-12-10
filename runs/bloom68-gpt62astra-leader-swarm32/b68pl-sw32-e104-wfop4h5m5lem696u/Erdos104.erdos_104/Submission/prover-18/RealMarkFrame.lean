import Submission.MarkedTiles

/-! # Genuine ordinary frames on original mark and site labels

A complex snapshot supplies the real points, not the valuation residue or a
specialization of its labels. Restricting to a submask needs no hypothesis on
inactive sites and keeps every selected mark with its original three flags.
-/
noncomputable section
open Finset
namespace Erdos104.RealMark
open MarkedTiles StaticGerms

/-- Actual Cartesian coordinates in the ordinary real plane. -/
abbrev pt (z : ℂ) : Pt ℝ := (z.re,z.im)

lemma pt_inj : Function.Injective pt := by
  intro x y h; exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma unitPair_of_dist (p q : ℂ) (h : dist p q=1) : UnitPair (pt q) (pt p) := by
  have hd : ‖p-q‖=1 := by simpa only [Complex.dist_eq] using h
  have hs := Complex.normSq_eq_norm_sq (p-q)
  rw [hd,one_pow,Complex.normSq_apply] at hs
  simp only [Complex.sub_re,Complex.sub_im] at hs; unfold UnitPair pt; dsimp; nlinarith [hs]

variable {E : Type*} {I : Fin 3 → Type*}

/-- No valuation data is used. For a diagram with one site roster the label map
may be `fun e r => D.site e (σ r)` for any fixed slot permutation. -/
def frame (p : (r:Fin 3)→I r→ℂ) (q:E→ℂ) (hp : ∀r,Function.Injective (p r))
    (hq : Function.Injective q) (a : E→(r:Fin 3)→I r) : Frame ℝ E I where
  center := ⟨fun e => pt (q e),pt_inj.comp hq⟩
  site r := ⟨fun i => pt (p r i),pt_inj.comp (hp r)⟩
  mark := a

open scoped Classical in
def active (M:Finset E) (a:E→(r:Fin 3)→I r) (r:Fin 3) := M.image (fun e => a e r)

lemma active_mem {M:Finset E} (a:E→(r:Fin 3)→I r) {e:E} (he:e∈M) (r:Fin 3) : a e r∈active M a r :=
  by classical exact mem_image_of_mem _ he

/-- Proper realization of the *selected* mask of original marks. Injection and
separation are required only on its participating label sets. -/
structure Proper (M:Finset E) (a:E→(r:Fin 3)→I r) (p:(r:Fin 3)→I r→ℂ) (q:E→ℂ) : Prop where
  center : Set.InjOn q (M : Set E)
  site : ∀r,Set.InjOn (p r) (active M a r)
  sep : ∀r s, ∀i∈active M a r, ∀j∈active M a s, p r i = p s j → r=s
  dist : ∀e∈M, ∀r, dist (p r (a e r)) (q e) = 1

variable {M:Finset E} {a:E→(r:Fin 3)→I r} {p:(r:Fin 3)→I r→ℂ} {q:E→ℂ} (P:Proper M a p q)

/-- Frame whose types are exactly the active mark and site labels; never
requires a `Fintype` or global injectivity on the original ambient types. -/
def Proper.frame : Frame ℝ M (fun r => ↥(active M a r)) :=
  RealMark.frame (fun r (x:active M a r) => p r x.val) (fun e:M => q e.val)
    (fun r _ _ h => Subtype.ext (P.site r (by exact Subtype.prop _) (by exact Subtype.prop _) h))
    (fun _ _ h => Subtype.ext (P.center (by exact Subtype.prop _) (by exact Subtype.prop _) h))
    (fun e r => ⟨a e r,active_mem a e.prop r⟩)

/-- Full width `n` may be larger than every active roster. -/
def Proper.block (n:ℕ) (hn:∀r,(active M a r).card≤n) : P.frame.Block n M.card where
  X := univ
  G _ := univ
  width r := by simpa using hn r
  height := by simp
  covers _ _ _ := mem_univ _
  units e _ r := unitPair_of_dist _ _ (P.dist e e.prop r)
  roles r s i _ j _ hij := P.sep r s i i.prop j j.prop (pt_inj hij)

@[simp] lemma Proper.mass (n:ℕ) (hn:∀r,(active M a r).card≤n) :
    (P.block n hn).tile.centers.card = M.card := by simp [Proper.block]

include P in
open scoped Classical in
/-- A submask keeps its literal physical realization. -/
lemma Proper.restrict {S:Finset E} (hs:S⊆M) : Proper S a p q where
  center := P.center.mono hs
  site r := (P.site r).mono (image_subset_image hs)
  sep r s i hi j hj := P.sep r s i (image_subset_image hs hi) j (image_subset_image hs hj)
  dist e he := P.dist e (hs he)

end Erdos104.RealMark
