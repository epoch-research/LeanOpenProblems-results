import Submission.ShearQuota

/-! Spatial properness fed into the valued proof is only ordinary finite
properness of the *same* labels and marks, unrelated to the chosen valuation.
This converts one true complex placement with a slot coloring to that input.
-/
open Finset
open scoped Classical
noncomputable section
namespace Erdos104.NativePrefix

def CartesianHit {R:Type*} [Ring R] (p q:R×R) : Prop := (p.1-q.1)^2+(p.2-q.2)^2=1

def coords (p:ℂ) : ℝ×ℝ := (p.re,p.im)
lemma coords_injective : Function.Injective coords :=
  fun _ _ eq => Complex.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq)

lemma coords_hit {p q:ℂ} (h:dist p q=1) : CartesianHit (coords q) (coords p) := by
  have t := Complex.normSq_eq_norm_sq (p-q)
  rw [← Complex.dist_eq,h,one_pow,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at t
  unfold CartesianHit coords
  dsimp only; nlinarith only [t]

variable {E S : Type*} {M : Finset E} {a b c:E→S}
/-- `χ` is fixed before root thinnings, so global cross-role separation on
ALL participating labels holds even when the selected marks are arbitrary. -/
def Actual.of_complex (q : E→ℂ) (p : S→ℂ) (χ : S→ Fin 3) (hq:Set.InjOn q (M:Set E)) (hp:Function.Injective p)
    (colors:∀e∈M,χ (a e)=0 ∧ χ (b e)=1 ∧ χ (c e)=2)
    (hit:∀e∈M,dist (p (a e)) (q e)=1 ∧ dist (p (b e)) (q e)=1 ∧ dist (p (c e)) (q e)=1) :
    Actual (ℝ×ℝ) CartesianHit M a b c := by
  let h : E→ℝ×ℝ := coords∘q; let z : S→ℝ×ℝ := coords∘p
  have hq' : Set.InjOn h (M:Set E) := fun i hi j hj eq=>hq hi hj (coords_injective eq)
  have hp' : Function.Injective z := coords_injective.comp hp
  have fix (a:E→S) (r:Fin 3) (ha: ∀e∈M,χ (a e)=r) i (hi:i∈ M.image a) : χ i = r := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi; exact ha _ he
  have ca := fix a 0 (fun e he=>(colors e he).1)
  have cb := fix b 1 (fun e he=>(colors e he).2.1)
  have cc := fix c 2 (fun e he=>(colors e he).2.2)
  refine ⟨h,z,z,z,hq',hp'.injOn,hp'.injOn,hp'.injOn,?_,?_,?_,?_⟩
  · intro i hi j hj e; have t := congrArg χ (hp' e); rw [ca _ hi,cb _ hj] at t; exact Fin.zero_ne_one t
  · intro i hi j hj e; have t := congrArg χ (hp' e); rw [ca _ hi,cc _ hj] at t; exact (by decide : (0:Fin 3) ≠ 2) t
  · intro i hi j hj e; have t := congrArg χ (hp' e); rw [cb _ hi,cc _ hj] at t; exact (by decide : (1:Fin 3) ≠ 2) t
  · intro e he; exact ⟨coords_hit (hit _ he).1,coords_hit (hit _ he).2.1,coords_hit (hit _ he).2.2⟩

variable {I J K P:Type*} {Hit:P→P→Prop} {fa:E→I} {fb:E→J} {fc:E→K}
/-- Restrict ordinary positions attached to the original rosters to any retained mark subfamily. -/
def Actual.restrict (Y: Actual P Hit M fa fb fc) (U:Finset E) (h:U⊆M) : Actual P Hit U fa fb fc :=
  ⟨Y.Q,Y.L,Y.H,Y.V,Y.injQ.mono h,Y.injL.mono (image_subset_image h),Y.injH.mono (image_subset_image h),
    Y.injV.mono (image_subset_image h),fun i hi j hj=>Y.sepLH i (image_subset_image h hi) j (image_subset_image h hj),
    fun i hi j hj=>Y.sepLV i (image_subset_image h hi) j (image_subset_image h hj),
    fun i hi j hj=>Y.sepHV i (image_subset_image h hi) j (image_subset_image h hj),fun e he=>Y.on e (h he)⟩
end Erdos104.NativePrefix
