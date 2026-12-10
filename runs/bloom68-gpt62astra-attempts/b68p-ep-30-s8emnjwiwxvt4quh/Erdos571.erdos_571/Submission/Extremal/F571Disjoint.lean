import Submission.Extremal.F571Pages
import Submission.Algebraic.BCFold

/-! # The disjoint rooted power is one particular labelled member -/
namespace Family571
open BC SimpleGraph Fintype
noncomputable section
open Classical

variable {r a t : ℕ} {T : SimpleGraph (Vertex r a)}

lemma Pages.Exact.relabel {V W : Type} {G : SimpleGraph V} {K : SimpleGraph W}
    {P : Pages T t G} (hP : P.Exact) (e : G ≃g K) : (P.post e.toCopy).Exact := by
  constructor
  · intro w
    obtain ⟨i,x,hx⟩ := hP.1 (e.symm w)
    exact ⟨i,x,(congrArg e hx).trans (e.apply_symm_apply w)⟩
  · intro v w hvw
    obtain ⟨i,x,y,hxy,hx,hy⟩ := hP.2 _ _ (e.symm.toHom.map_adj hvw)
    exact ⟨i,x,y,hxy,(congrArg e hx).trans (e.apply_symm_apply _),(congrArg e hy).trans (e.apply_symm_apply _)⟩

/-- `BC.power` with the ordered sum vertex type relabelled onto `Fin`. -/
def powerLabel (T : SimpleGraph (Vertex r a)) (t : ℕ) : LGraph :=
  ⟨r+t*a,(power T t).map (finSumFinEquiv : Vertex r (t*a) ≃ Fin (r+t*a))⟩

def powerLabelIso (T : SimpleGraph (Vertex r a)) (t : ℕ) : power T t ≃g (powerLabel T t).2 :=
  Iso.map finSumFinEquiv _

theorem powerLabel_mem (ha : 0 < a) (ht : 0 < t) : powerLabel T t ∈ powerFamily T t := by
  let P : Pages T t (power T t) := {
    root := Sum.inl
    page i := ⟨⟨slot i,fun {x y} h ↦ ⟨i,x,y,h,rfl,rfl⟩⟩,(slot i).injective⟩
    agree := fun _ _ ↦ rfl
    inj := by
      intro i j he
      let x : Fin a := ⟨0,ha⟩
      have h := DFunLike.congr_fun he (.inr x)
      change Sum.inr (α := Fin r) (finProdFinEquiv (i,x)) = .inr (finProdFinEquiv (j,x)) at h
      exact congrArg Prod.fst (finProdFinEquiv.injective (Sum.inr.inj h)) }
  have hex : P.Exact := by
    refine ⟨?_,fun _ _ he ↦ he⟩
    rintro (k|n)
    · exact ⟨⟨0,ht⟩,.inl k,rfl⟩
    · obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective n
      exact ⟨i,.inr k,rfl⟩
  exact mem_powerFamily.mpr ⟨_,hex.relabel (powerLabelIso T t)⟩

theorem powerLabel_mem_bip (ha : 0 < a) (ht : 0 < t) (hb : T.IsBipartite) :
    powerLabel T t ∈ bipFamily T t :=
  mem_bipFamily.mpr ⟨powerLabel_mem ha ht, Colorable.of_hom (powerLabelIso T t).symm.toHom (power_bipartite hb t)⟩

end
end Family571
