import Submission.E101.Bridge.LocalGeometry
import Submission.E101.Bridge.LocalPorts
import Submission.E101.Weld.TileMoment

/-! # Measurable, untruncated, uncolored physical crossing costs

We use a literal sum over the two role-representative banks, not an a.e.
version of a conditional moment, nor the square of the strip count. -/
namespace E101.Bridge.Local
open Process Weld MeasureTheory Stationary Filter Finset
open scoped Classical ENNReal Topology
noncomputable section

def pairPoint (x : Code) (pq : Cell × Cell) := crossPoint (x.vel (pq.1,0)) (x.vel (pq.2,1)) (x.off (pq.1,0)) (x.off (pq.2,1))

def pairSet (s : ℕ) (u : Weld.Tile) (x : Code) : Set (Cell × Cell) :=
  {pq | isRep x (pq.1,0) ∧ isRep x (pq.2,1) ∧ addr s (pairPoint x pq) = u}

def pairMass (s : ℕ) (u : Weld.Tile) (x : Code) : ℝ≥0∞ := ∑' pq, if pq ∈ pairSet s u x then 1 else 0

theorem measurable_pairMass (s : ℕ) (u : Weld.Tile) : Measurable (pairMass s u) := by
  apply Measurable.tsum; intro pq; apply Measurable.ite _ measurable_const measurable_const
  apply Measurable.setOf; apply (measurable_isRep _).and; apply (measurable_isRep _).and
  exact ((measurable_addr _).comp (show Measurable (fun x => pairPoint x pq) by unfold pairPoint crossPoint; fun_prop)).eq_const u

/-- The audited cost per bad tile, including a unit for just being bad. -/
def bill (s : ℕ) (u : Weld.Tile) (x : Code) : ℝ := 1 + (pairMass s u x).toReal / (s:ℝ)^2

theorem measurable_bill (s : ℕ) (u : Weld.Tile) : Measurable (bill s u) :=
  measurable_const.add ((measurable_pairMass _ _).ennreal_toReal.div_const _)

theorem one_le_bill (s : ℕ) (u : Weld.Tile) (x : Code) : 1 ≤ bill s u x := by unfold bill; exact le_add_of_nonneg_right (by positivity)

/-- Every complete or incomplete physical subbank pays no more than the
full pair process. Only bona fide names of the indicated roles are used. -/
theorem contacts_le_pairMass {x : Code} (P : Patch Flag Cell) (role : P.role = Prod.snd) (off : P.off = x.off)
    (vel : P.vel = x.vel) (rep : ∀ i ∈ P.bank, isRep x i) (s : ℕ) (u : Weld.Tile) :
    ((P.contacts s u).card:ℝ≥0∞) ≤ pairMass s u x := by
  let F := P.contacts s u
  let ij (t : F) : Cell × Cell := (t.val.1.1,t.val.2.1)
  have info (t : F) : t.val.1 = ((ij t).1,0) ∧ t.val.2 = ((ij t).2,1) ∧ ij t ∈ pairSet s u x := by
    obtain ⟨hp,addr⟩ := mem_filter.mp t.property
    obtain ⟨h₀,h₁⟩ := mem_product.mp hp
    obtain ⟨b₀,r₀⟩ := mem_filter.mp h₀; obtain ⟨b₁,r₁⟩ := mem_filter.mp h₁
    rw [role] at r₀ r₁
    have e₀ : t.val.1 = ((ij t).1,0) := Prod.ext rfl r₀; have e₁ : t.val.2 = ((ij t).2,1) := Prod.ext rfl r₁
    refine ⟨e₀,e₁,e₀ ▸ rep _ b₀,e₁ ▸ rep _ b₁,?_⟩
    simpa only [Patch.cross,off,vel,e₀,e₁,pairPoint] using addr
  have inj : Function.Injective ij := by
    intro t t' e; apply Subtype.ext; apply Prod.ext
    · exact (info t).1.trans ((congrArg (fun p : Cell × Cell => (p.1,(0:Role))) e).trans (info t').1.symm)
    · exact (info t).2.1.trans ((congrArg (fun p : Cell × Cell => (p.2,(1:Role))) e).trans (info t').2.1.symm)
  simpa only [ite_true,(info _).2.2,tsum_fintype,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,F,pairMass] using
    ENNReal.tsum_comp_le_tsum_of_injective inj (fun pq => if pq ∈ pairSet s u x then (1:ℝ≥0∞) else 0)

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
  (D : IsDrawing μ gap X) {Z : Role → Type} [∀ j, MeasurableSpace (Z j)] (M : StaticMarks μ X Z)

/-- Atom-for-atom identification, before taking `toReal`. -/
theorem pairMass_eq : ∀ᵐ z ∂μ, ∀ s u, pairMass s u (X z) =
    crossing (M.speed 0) (M.speed 1) (M.kernel D 0 z) (M.kernel D 1 z) (physicalTile s u ×ˢ Set.univ) := by
  filter_upwards [M.speed_eq] with z hs s u
  let T (j : Role) := {p : Cell | isRep (X z) (p,j)}
  let hit (p : Cell × Cell) : ℝ≥0∞ := if addr s (pairPoint (X z) p) = u then 1 else 0
  let e := Equiv.Set.prod (T 0) (T 1)
  have hm : MeasurableSet (physicalTile s u ×ˢ (Set.univ : Set (Z 0 × Z 1))) := (measurableSet_physicalTile s u).prod (MeasurableSet.univ (α := Z 0 × Z 1))
  rw [M.kernel_apply,M.kernel_apply,crossing_sum_dirac (M.measurable_speed _) (M.measurable_speed _),Measure.sum_apply _ hm]
  calc _ = ∑' p, ((T 0) ×ˢ (T 1)).indicator hit p := by
          apply tsum_congr; intro p; by_cases h : p ∈ (T 0) ×ˢ (T 1)
          · have h₀ : isRep (X z) (p.1,0) := h.1; have h₁ : isRep (X z) (p.2,1) := h.2
            rw [Set.indicator_of_mem h]; simp only [pairSet,Set.mem_ofPred_eq,h₀,h₁,true_and,hit]
          · rw [Set.indicator_of_notMem h]; exact if_neg fun hp => h ⟨hp.1,hp.2.1⟩
       _ = ∑' p : ↥((T 0) ×ˢ (T 1)), hit p := (_root_.tsum_subtype _ hit).symm
       _ = ∑' p : RoleRep (X z) 0 × RoleRep (X z) 1, hit (p.1,p.2) := e.tsum_eq (fun p => hit (p.1,p.2))
       _ = _ := by
         apply tsum_congr; intro p; rw [Measure.dirac_apply' _ hm]
         simp only [Set.indicator_apply,Set.mem_prod,Set.mem_univ,and_true,physicalTile,Set.mem_preimage,Set.mem_singleton_iff,
           crossMap,hs _ 0 p.1.property.1,hs _ 1 p.2.property.1,Pi.one_apply,hit,pairPoint]
         split
         · rename_i h; exact if_pos h
         · rename_i h; exact if_neg h

end
end E101.Bridge.Local
