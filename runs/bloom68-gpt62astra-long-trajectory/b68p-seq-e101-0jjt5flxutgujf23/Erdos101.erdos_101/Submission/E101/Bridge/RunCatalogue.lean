import Submission.E101.Bridge.RunProjection
import Submission.E101.Bridge.RunSecond

/-! # The actual rationalized second catalogue

Index by an ambient template and a subset of its **slot indices**. Keep
just subsets admitting a K-realization after an ambient change of basis;
choose one realization per key before the crop. Realizations of the same
key compare in `GL_m(K)` by `descend_rays`, even on a single ray, a proper
span or an empty sublist. No global K-form of the second scenery is used. -/
namespace E101.Bridge.Run
open Weld Weld.Local Weld.Arithmetic Matrix Finset
open scoped Classical
noncomputable section
variable {K L τ I : Type*} [Field K] [Field L] {m : ℕ}

structure Native (φ : K →+* L) (x : I → Vec m L) (U : Finset I) where
  q : I → Vec m K
  mat : (Mat m L)ˣ
  aligned : ∀ j ∈ U, ∃ c : Lˣ, φ ∘ q j = (c:L) • (mat:Mat m L).mulVec (x j)

variable (φ : K →+* L) (C : Catalogue τ I L m)

private def subs := C.menu.biUnion fun t => ((C.slots t).powerset.image (Prod.mk t)).filter
  (fun u => Nonempty (Native φ (C.col u.1) u.2))

private theorem mem_subs {t : τ} {U : Finset I} : (t,U) ∈ subs φ C ↔
    t ∈ C.menu ∧ U ⊆ C.slots t ∧ Nonempty (Native φ (C.col t) U) := by
  simp [subs,and_assoc]

private def nativeCols (u : τ × Finset I) : I → Vec m K :=
  if h : Nonempty (Native φ (C.col u.1) u.2) then h.some.q else 0

def rationalCatalogue : Catalogue (τ × Finset I) I K m := ⟨subs φ C,Prod.snd,nativeCols φ C⟩

/-- The original full-list absolute slice bound remains valid; restricting
to native slots does not introduce an additional error or place factor. -/
theorem rational_broad {b : ℕ} (h : C.Broad b) : (rationalCatalogue φ C).Broad b := by
  rintro ⟨t,U⟩ ht; obtain ⟨member,sub,ex⟩ := (mem_subs φ C).mp ht
  let P := ex.some; change Residue.HyperplaneCap K U (nativeCols φ C (t,U)) b
  rw [nativeCols,dif_pos ex]; apply cap_down φ U (X := fun i => φ ∘ P.q i) (fun _ _ => rfl)
  intro f hf; let g := f.comp (P.mat:Mat m L).mulVecLin
  have ng : g ≠ 0 := by
    intro eqn; apply hf; apply LinearMap.ext; intro v
    obtain ⟨w,rfl⟩ := mulVec_surjective_iff_isUnit.mpr P.mat.isUnit v
    exact LinearMap.congr_fun eqn w
  apply le_trans _ (h t member g ng); apply card_le_card
  intro i hi; obtain ⟨hi,hz⟩ := mem_filter.mp hi
  obtain ⟨c,e⟩ := P.aligned i hi
  change f (φ ∘ P.q i) = 0 at hz; rw [e,map_smul,smul_eq_mul] at hz
  exact mem_filter.mpr ⟨sub hi,(mul_eq_zero.mp hz).resolve_left c.ne_zero⟩

/-- Every second block needed in a first-pass reference table exists over
K in this single preselected catalogue. Only the common ambient placement
of the specified rational rays is used. -/
theorem rational_resolves [Infinite K] : Resolves φ C (rationalCatalogue φ C) := by
  let _ : Algebra K L := φ.toAlgebra
  intro t ht W num q nz maps inj M placed
  let U := W.image num
  let pick (i : I) := if h : ∃ w ∈ W, num w = i then h.choose else default
  have chosen (w) (hw : w ∈ W) : pick (num w) = w := by
    have e : ∃ v ∈ W, num v = num w := ⟨w,hw,rfl⟩
    simp only [pick,dif_pos e]; exact inj e.choose_spec.1 hw e.choose_spec.2
  have ex : Nonempty (Native φ (C.col t) U) := by
    refine ⟨⟨q ∘ pick,M,?_⟩⟩; intro i hi; obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    simpa only [Function.comp_apply,chosen w hw] using placed w hw
  have key : (t,U) ∈ (rationalCatalogue φ C).menu := (mem_subs φ C).mpr ⟨ht,image_subset_iff.mpr (fun _ hw => maps hw),ex⟩
  let P := ex.some
  let H := M*P.mat⁻¹
  have cancel : (H:Mat m L)*(P.mat:Mat m L) = (M:Mat m L) := by simp [H,Matrix.mul_assoc]
  have rel (w) (hw : w ∈ W) : ∃ c : Lˣ, (H:Mat m L).mulVec (φ ∘ P.q (num w)) = (c:L) • (φ ∘ q w) := by
    obtain ⟨c,ec⟩ := P.aligned (num w) (mem_image_of_mem _ hw)
    obtain ⟨e,he⟩ := placed w hw
    refine ⟨c/e,?_⟩; rw [ec,mulVec_smul,mulVec_mulVec,cancel,he,smul_smul,Units.val_div_eq_div_val,div_mul_cancel₀ _ e.ne_zero]
  obtain ⟨D,move⟩ := descend_rays W (P.q ∘ num) q (fun i _ => nz i) H rel
  let scale w := if h : w ∈ W then (move w h).choose else 1
  refine ⟨⟨⟨(t,U),key⟩,W,num,fun w hw => mem_image_of_mem _ hw,inj,D,scale,?_⟩,rfl⟩
  intro w hw; change q w = (scale w : K) • (D:Mat m K).mulVec (nativeCols φ C (t,U) (num w))
  rw [nativeCols,dif_pos ex]; simpa only [scale,dif_pos hw,Function.comp_apply] using (move w hw).choose_spec

end
end E101.Bridge.Run
