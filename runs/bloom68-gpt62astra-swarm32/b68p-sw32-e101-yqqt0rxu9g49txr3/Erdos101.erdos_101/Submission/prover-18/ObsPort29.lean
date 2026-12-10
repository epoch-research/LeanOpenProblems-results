import Submission.IdOccurrences29

/-! A closed-cell ID state in the ordinary macro readout coordinates. Ties in tag or raw
marks never identify occurrence IDs. The observed state can have any measurable success gate. -/
namespace Erdos101.ObsPort29
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {Ω H X Y A B V C : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace V] [MeasurableSpace C]

abbrev Root29 (Ω H X V : Type*) := Ω × H × X × (ℕ → V)
abbrev Id := ℕ × ℕ
variable {E : Id → Set Ω} (hE : ∀ i, MeasurableSet (E i))
variable (a : Ω → ℕ → A) (b : Ω → ℕ → B) (ha : ∀ i, Measurable (a · i)) (hb : ∀ i, Measurable (b · i))

def α (z : Ω × Id) := (a z.1 z.2.1,b z.1 z.2.2)

include ha hb in
theorem measurable_α : Measurable (α a b) := measurable_from_prod_countable_left fun i =>
  (ha i.1).prodMk (hb i.2)

abbrev J : Kernel (Root29 Ω H X V) Id := (IdOccurrences29.idKernel hE).comap Prod.fst measurable_fst

def t (z : Root29 Ω H X V × Id) := α a b (z.1.1,z.2)
def raw (z : Root29 Ω H X V × Id) := (z.1.2.2.2 z.2.1,z.1.2.2.2 z.2.2)
def p (y : X → Y) (z : Root29 Ω H X V) := (z.2.1,y z.2.2.1)
def state (y : X → Y) (ξ : Root29 Ω H X V → C) (z : Root29 Ω H X V) := (p y z,ξ z)

include ha hb in
lemma measurable_t : Measurable (t (H:=H) (X:=X) (V:=V) a b) := (measurable_α a b ha hb).comp (measurable_fst.fst.prodMk measurable_snd)
@[fun_prop] lemma measurable_raw : Measurable (raw (Ω:=Ω) (H:=H) (X:=X) (V:=V)) :=
  measurable_from_prod_countable_left fun i => (((measurable_pi_apply i.1).comp measurable_snd.snd.snd).prodMk
    ((measurable_pi_apply i.2).comp measurable_snd.snd.snd))
@[fun_prop] lemma measurable_p {y : X → Y} (hy : Measurable y) : Measurable (p (Ω:=Ω) (H:=H) (V:=V) y) :=
  measurable_snd.fst.prodMk (hy.comp measurable_snd.snd.fst)
@[fun_prop] lemma measurable_state {y : X → Y} (hy : Measurable y) {ξ : Root29 Ω H X V → C} (hξ : Measurable ξ) :
    Measurable (state y ξ) := (measurable_p hy).prodMk hξ

variable (μ : Measure (Root29 Ω H X V)) [IsFiniteMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
variable (T : Set H) (hT : MeasurableSet T) {y : X → Y} (hy : Measurable y)

abbrev accepted (T : Set H) : Set (Root29 Ω H X V) := {z | z.2.1 ∈ T}
abbrev ν := μ.restrict (accepted T)
abbrev Λ := IdOccurrences29.intensity hE P (α a b)

include hT hy ha hb in
theorem hstate {ξ : Root29 Ω H X V → C} (hξ : Measurable ξ)
    (hj : μ.map (fun z => (z.1,state y ξ z)) = P.prod (μ.map (state y ξ))) :
    (ν μ T ⊗ₘ J hE).map (fun z => (t a b z, state y ξ z.1)) = (Λ hE a b P).prod ((ν μ T).map (state y ξ)) :=
  IdOccurrences29.hstate hE measurable_fst (measurable_state hy hξ) hj
    (measurable_fst.fst hT) (measurable_α a b ha hb)

/-- This is definitionally the selector sum used by `StablePair20.counted`. -/
abbrev actual := Measure.sum fun i : Id => ((ν μ T).restrict (Prod.fst ⁻¹' E i)).map
    (fun z => (z.2.1,y z.2.2.1,α a b (z.1,i),z.2.2.2 i.1,z.2.2.2 i.2))

include hy ha hb in
/-- `counted` from the conditional-kernel pipeline is one pushed composition-product.
Its reassociation, not a projection or a normalization, is the actual raw observable. -/
theorem counted_assoc :
    ((ν μ T ⊗ₘ J hE).map (fun z => (p y z.1,t a b z, raw z))).map MeasurableEquiv.prodAssoc = actual (E:=E) a b μ T (y:=y) := by
  have hobs : Measurable (fun z : Root29 Ω H X V × Id => (p y z.1,t a b z,raw z)) :=
    ((measurable_p hy).comp measurable_fst).prodMk ((measurable_t a b ha hb).prodMk measurable_raw)
  rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable hobs]
  exact IdOccurrences29.source_map hE measurable_fst _ (MeasurableEquiv.prodAssoc.measurable.comp hobs)

end
end Erdos101.ObsPort29
