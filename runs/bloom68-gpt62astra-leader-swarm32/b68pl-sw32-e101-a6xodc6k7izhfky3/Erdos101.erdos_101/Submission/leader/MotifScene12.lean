import Submission.WordData13
import Submission.Plot12
import Submission.SceneData12

/-! A closed word in the actual affine lattice array becomes a closed
system of original finite slots, with exactly the same holonomy under the
faithful field inclusion. This happens BEFORE rank or height processing. -/
namespace Erdos101.WindowScene12
open Exhaust12 AffineSource12 PrimaryGeo12 GainWords13 Plot12
open scoped Classical
variable {E L Γ I B F:Type*} [AddCommGroup Γ] [Fintype I] [Field F] [CharZero F]

/-- At a fixed root, both cyclic closure and nonalgebraicity are tested
using the given raw affine field values. `host` of `word` is its offset. -/
def trueCycle (word:Word I Γ) (next:Equiv.Perm I) (xy:Γ→Fin 4→F×F) (z:Γ) : Prop :=
  (∀i,xy (z+word.host i) (word.dst i) = xy (z+word.host (next i)) (word.src (next i))) ∧
  Transcendental ℚ (∏i,((xy (z+word.host i) (word.src i)).1 - (xy (z+word.host i) (word.tag i)).1) /
    ((xy (z+word.host i) (word.dst i)).1 - (xy (z+word.host i) (word.tag i)).1))

variable [Field B] [CharZero B] [DecidableEq L] {A:E→Finset L} {W:DenseWindows A} {S:Sample W}

/-- `raw` attaches every finite role, not merely the unordered quadruple,
to its physical position. The raw field may be larger than the field of
definition of the finite scene. -/
noncomputable def actualMotifs (scene:Scene S B) (word:Word I Γ) (next:Equiv.Perm I) (loc:E→Γ)
    (xy:Γ→Fin 4→F×F) (f:B→ₐ[ℚ]F) (T:Supported loc word.host S (trueCycle word next xy))
    (raw:∀n (e:Scene.H S n) i,map2 f.toRingHom (scene.xy (scene.tag n e i))=xy (loc e.val) i)
    (sep:∀e:E,∀i j:Fin 4,i≠j → (xy (loc e) i).1 ≠ (xy (loc e) j).1) :
    Motifs scene.liftData I (fun n=>↥(T.B n)) := by
  let path (n) (z:T.B n) : Word I (Scene.H S n) :=
    ⟨T.use n z,word.src,word.dst,word.tag,word.sd,word.st,word.dt⟩
  let u n (z:T.B n) i j := scene.x n (T.use n z i) j
  let x (n) (v:Scene.V S n) := (scene.xy v.val).1
  have eq (n) (z:T.B n) i j : map2 f.toRingHom (scene.xy (u n z i j).val)=xy (z.val+word.host i) j :=
    (raw n (T.use n z i) j).trans (congrArg (fun t=>xy t j) (T.position n z i))
  have hx (n) (z:T.B n) i j : f (x n (u n z i j)) = (xy (z.val+word.host i) j).1 := congrArg Prod.fst (eq n z i j)
  have inj : Function.Injective (map2 f.toRingHom) := fun _ _ h=>Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
  refine { next:=next,m:=Fintype.card I,c:=T.beta,positive:=T.pos,path:=path,density:=?_,congestion:=?_,closed:=?_,sep:=?_,trans:=?_ }
  · intro n; simpa only [Fintype.card_coe] using T.count n
  · intro n e; convert! T.bounded n e using 1
    apply congrArg Finset.card; ext z; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; rfl
  · intro n z i; apply Subtype.ext; apply (scene.source n).injective; apply inj
    exact (eq n z i (word.dst i)).trans (((T.trueAt n z).1 i).trans (eq n z (next i) (word.src (next i))).symm)
  · intro n z i; dsimp only; intro h
    have h' := congrArg f (show x n (u n z i (word.dst i))=x n (u n z i (word.tag i)) from h)
    rw [hx,hx,←T.position n z i] at h'
    exact sep _ _ _ (word.dt i) h'
  · intro n z h; apply (T.trueAt n z).2
    have r (i:I) : f ((path n z).ratio (scene.liftData.slot n) (fun v=>hom (scene.xy (scene.liftData.name n v)) 0) i)=
        ((xy (z.val+word.host i) (word.src i)).1-(xy (z.val+word.host i) (word.tag i)).1)/
        ((xy (z.val+word.host i) (word.dst i)).1-(xy (z.val+word.host i) (word.tag i)).1) := by
      change f ((x n (u n z i (word.src i))-x n (u n z i (word.tag i))) /
        (x n (u n z i (word.dst i))-x n (u n z i (word.tag i)))) = _
      rw [map_div₀,map_sub,map_sub,hx,hx,hx]
    have h' := IsAlgebraic.algHom f h
    rw [map_prod] at h'; simpa only [r] using h'

end Erdos101.WindowScene12
