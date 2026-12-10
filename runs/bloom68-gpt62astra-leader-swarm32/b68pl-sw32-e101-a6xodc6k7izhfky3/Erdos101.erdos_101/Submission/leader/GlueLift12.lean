import Submission.LiftData12
import Submission.RatioGlue12


namespace Erdos101.LiftData12
open Filter RatioGlue12
variable {L F k : Type*} [Field F] [Field k] [Algebra k F] {κ ρ:ℕ→Type*} [∀n,Fintype (κ n)] [∀n,Fintype (ρ n)]
  {p:L→Fin 3→F} (D:LiftData12 p κ ρ)

theorem glue {I:Type*} {f:Filter I} [f.NeBot] (u:I→ℕ) (hu:Tendsto u f atTop) {d:ℕ}
    (out : ∀ᶠ j in f, ∃ U:Submodule k F, ∃ _ : FiniteDimensional k U, Module.finrank k U≤d ∧
      ∀ x:κ (u j), ∀a b:Fin 3, p (D.name _ x) b≠0 → ∃ t∈U,t≠0 ∧ (p (D.name _ x) a/p (D.name _ x) b)*t∈U) :
    ∃ U:Submodule k F, ∃ _:FiniteDimensional k U, ∀l (i:Fin 2),∃a b:U,(b:F)≠0 ∧ p l i.castSucc = (a:F)/b := by
  let A : Set F := Set.range (fun v:L×Fin 2=>p v.1 v.2.castSucc)
  let P (j:I) : Set F := {z | ∃ x:κ (u j),∃ i:Fin 2,p (D.name _ x) i.castSucc=z}
  have h : Local k d A := by
    apply local_of_windows (f:=f) P
    · rintro _ ⟨⟨l,i⟩,rfl⟩
      filter_upwards [hu.eventually (D.occurs l)] with j hj
      obtain ⟨x,hx⟩ := hj; exact ⟨x,i,by simp only [hx]⟩
    · filter_upwards [out] with j hj
      obtain ⟨U,hf,hd,hh⟩ := hj
      refine ⟨U,hf,hd,?_⟩
      rintro _ ⟨x,i,rfl⟩
      have eq := D.affine (D.name _ x)
      simpa only [Ratio,eq,div_one] using hh x i.castSucc 2 (eq.trans_ne one_ne_zero)
  obtain ⟨_,hs⟩ := uniform (k:=k) (F:=F) d
  obtain ⟨v,_,_,hh⟩ := hs _ h
  refine ⟨_,windowFinite v,?_⟩; intro l i
  obtain ⟨a,ha,b,hb,hne,eq⟩ := hh _ ⟨(l,i),rfl⟩
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,hne,eq⟩

end Erdos101.LiftData12
