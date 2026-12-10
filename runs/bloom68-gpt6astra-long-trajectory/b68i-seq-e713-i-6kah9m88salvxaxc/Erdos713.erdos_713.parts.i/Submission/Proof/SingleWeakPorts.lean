import Submission.Proof.SingleWeakSource
import Submission.Proof.SingleWeakSplitting

/-! The marked 48/71 scaffold uses sixteen DISTINCT source slot pairs,
including the harmless extra db incidence for de:C. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector WeakSector.SourcePlan
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] graphDecidable
namespace MarkedPorts
variable {V : Type*} [Fintype V]

def seedValue (p : Fin 8 → V) (B : V → V) (A b : Fin 16 → V) : SeedTag → V
  | .inl (.inl i) => p i
  | .inl (.inr i) => A i
  | .inr (.inl i) => B (p (anchorBlock i))
  | .inr (.inr i) => b i

/-- Assemble the literal seed from actual Gamma ports and actual private
centers. Injectivity is global across all four physical role sets. -/
theorem seedCopy_of_marked_ports (G K : SimpleGraph V) (C H : ℕ) (χ : V → Bool) (role : V → Fin 4) (halign : Aligned χ role)
    (p : Fin 8 → V) (B : V → V) (A b : Fin 16 → V)
    (hp : Function.Injective p) (hB : Function.Injective (fun i => B (p i)))
    (hA : Function.Injective A) (hb : Function.Injective b)
    (hc : ∀ i, b i ∈ centers G K C H role B (p (anchorSlot i)) (A i))
    (hq : ∀ i, (gamma G K C H role B).Adj (p (otherSlot i)) (A i)) :
    Nonempty (OrientedSeed K {v | χ v = false}) := by
  have hi (i : Fin 16) := (mem_centers G K C H role B _ _ _).1 (hc i)
  have hProle (j : Fin 8) : role (p j) = 0 := by
    obtain ⟨i,rfl⟩ := anchorSlot_surjective j
    exact (hi i).2.1
  have hMrole (j : Fin 8) : role (B (p j)) = 3 := by
    obtain ⟨i,rfl⟩ := anchorSlot_surjective j
    exact (hi i).2.2.2.2
  have hArole (i : Fin 16) : role (A i) = 2 := (hi i).2.2.2.1
  have hbrole (i : Fin 16) : role (b i) = 1 := (hi i).2.2.1
  have hpm (j : Fin 8) : K.Adj (p j) (B (p j)) := by
    obtain ⟨i,rfl⟩ := anchorSlot_surjective j
    exact (hi i).1.2.2.2.1
  have hpa (i : Fin 16) : K.Adj (p (anchorSlot i)) (A i) := (hi i).1.2.2.1
  have hqa (i : Fin 16) : K.Adj (p (otherSlot i)) (A i) := gamma_le G K C H role B (hq i)
  have hab (i : Fin 16) : K.Adj (A i) (b i) := (hi i).1.2.2.2.2.1.symm
  have hbm (i : Fin 16) : K.Adj (b i) (B (p (anchorSlot i))) := (hi i).1.2.2.2.2.2.1
  have hMi : Function.Injective (fun i : Fin 8 => B (p (anchorBlock i))) := hB.comp anchorBlock_injective
  have hinj : Function.Injective (seedValue p B A b) := by
    intro x y he
    rcases x with (x|x)|(x|x) <;> rcases y with (y|y)|(y|y) <;>
      simp only [seedValue] at he
    all_goals first
      | exact congrArg (fun i => Sum.inl (Sum.inl i)) (hp he)
      | exact congrArg (fun i => Sum.inl (Sum.inr i)) (hA he)
      | exact congrArg (fun i => Sum.inr (Sum.inl i)) (hMi he)
      | exact congrArg (fun i => Sum.inr (Sum.inr i)) (hb he)
      | have hr := congrArg role he
        simp only [hProle,hMrole,hArole,hbrole] at hr
        have hv := congrArg Fin.val hr
        norm_num at hv
  have he : ∀ x y, SeedRequired x y →
      K.Adj (seedValue p B A b x) (seedValue p B A b y) := by
    intro x y h
    rcases x with (x|x)|(x|x) <;> rcases y with (y|y)|(y|y) <;>
      simp only [SeedRequired] at h <;> simp only [seedValue] <;> try contradiction
    · rcases h with rfl | rfl
      · exact hpa y
      · exact hqa y
    · subst x; exact hpm _
    · rcases h with rfl | rfl
      · exact (hpa x).symm
      · exact (hqa x).symm
    · subst y; exact hab x
    · subst y; exact (hpm _).symm
    · subst x; exact (hbm y).symm
    · subst y; exact (hab x).symm
    · subst y; exact hbm x
  let cp : seedGraph.Copy K := {
    toHom := {
      toFun := fun i => seedValue p B A b (seedTag i)
      map_rel' := Finite713.edgeGraph_hom
        (f := fun i => seedValue p B A b (seedTag i)) (es := seedEdges)
        (fun e he' => he _ _ (seed_edges_checked e he')) }
    injective' := hinj.comp seedTag_injective }
  refine ⟨⟨cp,?_⟩⟩
  intro i
  change seedValue p B A b (seedTag (centerIndex i)) ∈ {v | χ v = false}
  rw [seedTag_center]
  exact halign.1 _ (Or.inr (hbrole i))

end MarkedPorts
end SingleWeak
