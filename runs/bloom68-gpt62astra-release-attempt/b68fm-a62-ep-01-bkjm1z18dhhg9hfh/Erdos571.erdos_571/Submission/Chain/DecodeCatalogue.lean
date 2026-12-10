import Submission.Chain.DecodeDelete
import Submission.Chain.DecodePaths

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The finite catalogue of actual tests: canonical position maps for short paths,
and nonempty intervals in the original ambient interval for guards. -/
namespace SC.Decode
open Finset Filter TreeCount
open scoped Classical
noncomputable section

abbrev PathIndex (T : Form) (k : ℕ) := Σ d : Fin (k+1),
  {v : maps (pathForm d.val).verts T.verts // 2≤d.val ∧ PathPlacement T d.val v.val}

abbrev GuardIndex (a b : ℕ) := {u : Fin (a+b+1) × Fin (b+1) // Within a b u.1.val u.2.val}

variable {k a b : ℕ} {m : ℕ → ℕ}
local notation "T" => chain k m a b
abbrev Index (k : ℕ) (m : ℕ → ℕ) (a b : ℕ) := PathIndex (chain k m a b) k ⊕ GuardIndex a b

def catalogue (hk : 2≤k) (hb : 0<b) (o : Bool) : Index k m a b → Piece T o
  | .inl ⟨d,v⟩ => ⟨pathForm d.val,xor ((T).side (v.val.val 0)) o,v.val.val,path_tree _,
      v.property.2.injOn,fun _ hx ↦ v.property.2.mem _ (mem_path_verts.mp hx),
      v.property.2.fits (chain_tree hk hb).1⟩
  | .inr ⟨⟨l,h⟩,w⟩ => ⟨intGuard k m a b l.val h.val,o,id,intGuard_tree hk w,
      Function.injective_id.injOn,fun _ hx ↦ (intGuard_sub_chain w).1 hx,guard_fit_chain w⟩

theorem catalogue_negl {W : World} {G : Seq} {o : Bool} (hk : 2≤k) (hb : 0<b)
    (paths : AllSmall W G k) (guards : ∀ l h, Within a b l h → W.Negl G (intGuard k m a b l h) o) :
    ∀ s, W.Negl G (catalogue hk hb o s).Q (catalogue (m:=m) (a:=a) (b:=b) hk hb o s).typ := by
  rintro (⟨d,v⟩|⟨⟨l,h⟩,w⟩)
  · exact paths _ v.property.1 (Nat.le_of_lt_succ d.isLt) _
  · exact guards _ _ w

/-- Testing only the finite representatives tests every positioned path and guard. -/
theorem survivors_clean {H : Host} {o M f} (hk : 2≤k) (hb : 0<b)
    (hf : f∈survivors (catalogue (m:=m) (a:=a) hk hb o) H M) : CleanRow k m a b H o M f := by
  obtain ⟨row,tests⟩ := mem_filter.mp hf
  refine ⟨row,?_,?_⟩
  · intro j lo hi v p ha
    let u := restrict (pathForm j).verts v
    have atPos (x) (hx : x≤j) : u x=v x := restrict_at (mem_path_verts.mpr hx) _
    have mem : u∈maps (pathForm j).verts (T).verts := restrict_mem_maps fun x hx ↦ p.mem x (mem_path_verts.mp hx)
    have place : PathPlacement T j u := ⟨fun x hx y hy e ↦ p.injOn hx hy
      (by simpa only [atPos _ (mem_path_verts.mp hx),atPos _ (mem_path_verts.mp hy)] using e),
      fun x hx ↦ atPos x hx ▸ p.mem x hx, fun x hx ↦ by
        simpa only [atPos _ hx.le,atPos _ hx] using p.join x hx⟩
    let s : PathIndex T k := ⟨⟨j,by omega⟩,⟨⟨u,mem⟩,lo,place⟩⟩
    have test := tests (.inl s)
    change ¬ Ample (pathForm j) H (xor ((T).side (u 0)) o) M (f ∘ u) at test
    rw [atPos 0 (Nat.zero_le _)] at test
    exact test ((ample_congr (fun x hx ↦ congrArg f (atPos x (mem_path_verts.mp ((path_valid j).1 hx))).symm)).mp ha)
  · intro l h w; obtain ⟨wa,wh,wb⟩ := w
    let s : GuardIndex a b := ⟨(⟨l,by omega⟩,⟨h,by omega⟩),wa,wh,wb⟩
    exact tests (.inr s)

end
end SC.Decode
