import Submission.RetainedPlot14
import Submission.PatchMixed1

namespace Erdos101.Retained14.Plot
open Function Submodule MixedScene1 Filter
open scoped Classical
noncomputable section
variable {P L E K V : Type*} {hot : Grid → Prop} {pt : Slot hot → P}
  [Field K] [AddCommGroup V] [Module K V] (Z : Plot hot pt L E)

abbrev Drawn (q : Slot hot→V) : Prop := ∃ Q : Z.Label ↪ V,
  (∀ u,Q (Z.id u) = q u) ∧ (∀ a,Q a≠0) ∧
  (∀ a b (s:K),Q a = s • Q b → a=b) ∧
  (∀ z,Injective (fun i => Z.id (z,i))) ∧
  (∀ i j:Fin 4,i≠j → Injective fun z => (Z.id (z,i),Z.id (z,j))) ∧
  (∀ z i j,i≠j → ∀ k,Q (Z.id (z,k)) ∈ span K {Q (Z.id (z,i)),Q (Z.id (z,j))}) ∧
  ∀ T:Finset Z.Label,∀ a∈T,∀ b∈T,(T.filter fun l => Q l ∈ span K {Q a,Q b}).card ≤ 4

theorem plot_catalogue {q : Slot hot → V} (H : Z.Drawn (K:=K) q) :
    ∃ (Q : Z.Label ↪ V) (B : MixedScene1.Web K V Z.Label (Subtype hot)),
      (∀ u,Q (Z.id u)=q u) ∧ (∀ z i,B.q (B.row i z)=q (z,i)) ∧
      ∀ k : ℕ, 0 < k → ∃ c : ℕ, ∀ᶠ r in atTop, ∃ C : Finset Z.Label,
        B.CapOn C ∧ C.card ≤ c*r ∧ k*((PatchMixed1.patch hot r).filter (fun e => ¬ B.Hit C e)).card ≤ r^2 := by
  obtain ⟨Q,rd,nz,apart,sep,codeg,line,cap⟩ := H
  let B : MixedScene1.Web K V Z.Label (Subtype hot) :=
    ⟨Q,nz,apart,fun i z => Z.id (z,i),sep,codeg,line⟩
  refine ⟨Q,B,rd,(fun z i => rd (z,i)),?_⟩
  exact PatchMixed1.square_catalogue Z.W Z.param Z.tails Z.size B Z.ev
    (fun z => congrArg Complex.re (Z.loc z)) (fun z => congrArg Complex.im (Z.loc z))
    Z.adopt (fun i z => Z.listed z i) (.of_forall fun _ a ha b hb _ => cap _ a ha b hb)
end
end Erdos101.Retained14.Plot
