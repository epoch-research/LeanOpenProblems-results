import Submission.SmallChart13
import Submission.Arrows9



namespace Erdos101.FourLift.Web.Core
open Finset Arrows9
open scoped Classical
variable {F κ ρ V : Type*} [Field F] [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]
  [AddCommGroup V] [Module F V] {W : Web F κ ρ} {t : ℕ} (C : W.Core t)


noncomputable def quads {p : κ → V} (geom : Actual (W:=W) p) :
    Quads F C.V C.E C.H.Space where
  q := C.H.site
  ne_zero x := by
    obtain ⟨f,hf⟩ := C.admits_projection p geom.models
    exact fun hz => geom.nonzero x (by rw [←hf x,hz,map_zero])
  sep x y hxy a heq := by
    obtain ⟨f,hf⟩ := C.admits_projection p geom.models
    exact geom.apart x y (fun h => hxy (Subtype.ext h)) a (by rw [←hf x,heq,map_smul,hf])
  x := C.point
  inj j := fun _ _ h => W.distinct j (congrArg Subtype.val h)
  linear := by
    rintro e f i j hij ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
    apply Subtype.ext
    apply W.linear (fun h => hij (Subtype.ext h))
    exacts [⟨a,congrArg Subtype.val ha⟩, ⟨b,congrArg Subtype.val hb⟩,
      ⟨c,congrArg Subtype.val hc⟩, ⟨d,congrArg Subtype.val hd⟩]
  a j σ := W.a j σ
  b j σ := W.b j σ
  rule j σ := C.H.site_models (j,σ)


theorem quads_reuse {p : κ → V} (geom : Actual (W:=W) p) {d : ℕ}
    (U : C.H.Space ≃ₗ[F] (Fin d → F)) :
    let Q := C.quads geom
    (∀ i j : C.V, (univ.filter fun e => Q.tag e = i ∧ Q.src e = j).card ≤ 48) ∧
      ∀ i j : C.V, (univ.filter fun e => Q.tag e = i ∧ Q.tgt e = j).card ≤ 48 := by
  dsimp only
  have h := (C.quads geom).loads U
  constructor <;> intro i j
  · simpa only [Quads.arrows,Prod.mk.injEq,and_comm] using h.first (j,i)
  · simpa only [Quads.arrows,Prod.mk.injEq,and_comm] using h.second (j,i)


theorem gains_of_quads {k : Type*} [Field k] [Algebra k F] (hF : TauCeti.IsFunctionField k F)
    {p : κ → V} (geom : Actual (W:=W) p) (u : C.V → Fˣ) (s : ℕ) (P : Finset C.E)
    (good : (C.quads geom).Good hF u s P) :
    C.Gains (P.map ⟨Subtype.val,Subtype.val_injective⟩) u (RRBlocks16.height hF) s := by
  intro r hr
  have hj : r.1 ∉ P := fun hh => hr (mem_map.mpr ⟨_,hh,rfl⟩)
  simpa only [Quads.Good,quads,RobustCatalog.Ternary.twist,div_eq_mul_inv,Units.val_inv_eq_inv_val,
    H,slot,point] using good r.1 hj r.2

end Erdos101.FourLift.Web.Core
