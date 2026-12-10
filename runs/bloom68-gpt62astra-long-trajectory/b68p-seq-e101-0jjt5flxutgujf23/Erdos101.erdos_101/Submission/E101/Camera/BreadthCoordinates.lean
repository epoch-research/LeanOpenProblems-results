import Submission.E101.Camera.BreadthDescent

/-! # Put the minimized moving carrier into `k^r`

The embedding of its coordinates back into the *original* chart is explicit;
postcompose it with the original real camera. Transport is restriction and
conjugation on the entire carrier, not an identification inferred just from
some fixed list of rays. -/
namespace E101.Camera.Breadth
set_option maxHeartbeats 700000
open Process Stationary MeasureTheory Module Submodule Finset Function Filter
open scoped Classical ENNReal
noncomputable section
variable {k : Subfield ℝ} {m r : ℕ}

private def basisChart (E : Flat k m) (h : finrank k E = r) : V k r ≃ₗ[k] E :=
  LinearEquiv.ofFinrankEq _ _ ((finrank_fin_fun k).trans h.symm)

private def embed (r : ℕ) (E : Flat k m) : V k r →ₗ[k] V k m :=
  if h : finrank k E = r then E.subtype.comp (basisChart E h).toLinearMap else 0

private def coords (r : ℕ) (E : Flat k m) (x : V k m) : V k r :=
  if h : finrank k E = r ∧ x ∈ E then (basisChart E h.1).symm ⟨x,h.2⟩ else 0

private theorem faithful {E : Flat k m} (h : finrank k E = r) : Injective (embed r E) := by
  rw [embed,dif_pos h]; exact Subtype.val_injective.comp (basisChart E h).injective

private theorem image {E : Flat k m} (h : finrank k E = r) : LinearMap.range (embed r E) = E := by
  rw [embed,dif_pos h,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,E.range_subtype]

private theorem read_back {E : Flat k m} (h : finrank k E = r) {x : V k m} (hx : x ∈ E) : embed r E (coords r E x) = x := by
  simp [embed,coords,h,hx,LinearMap.comp_apply]

private def transition (r : ℕ) (E F : Flat k m) (T : V k m ≃ₗ[k] V k m) : V k r ≃ₗ[k] V k r :=
  if h : finrank k E = r ∧ finrank k F = r ∧ E.map T.toLinearMap = F then
    (basisChart E h.1).trans ((T.ofSubmodules E F h.2.2).trans (basisChart F h.2.1).symm) else .refl ..

private theorem transition_eq {E F : Flat k m} (T : V k m ≃ₗ[k] V k m) (h : finrank k E = r)
    (hF : E.map T.toLinearMap = F) (x : V k r) : embed r F (transition r E F T x) = T (embed r E x) := by
  have dim : finrank k F = r := hF ▸ (T.finrank_map_eq E).trans h
  simp [embed,h,dim,transition,hF,LinearMap.comp_apply]

/-- A countable linear map type *as a measurable source* for charts. -/
private theorem countable_equiv [Countable k] : Countable (V k m ≃ₗ[k] V k m) := by
  have : Countable (GLab k m) := countable_gl
  exact glEquiv.surjective.countable

/-- A rechart of a named model, preserving the parent camera by inclusion. -/
structure Coordinates {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
    (M : Model k m μ gap X) (N : Model k r μ gap X) where
  into : Ω → V k r →ₗ[k] V k m
  meas : @Measurable _ _ _ ⊤ into
  faithful : ∀ᵐ z ∂μ, Injective (into z) ∧ LinearMap.range (into z) = M.carrier z
  read : ∀ᵐ z ∂μ, ∀ i : Flag, (X z).live i.1 = true → into z (N.q z i) = M.q z i
  blank : ∀ᵐ z ∂μ, ∀ i : Flag, (X z).live i.1 = false → N.q z i = 0
  conjugate (g : Cell) : ∀ᵐ z ∂μ, ∀ u, into (g +ᵥ z) (N.move g z u) = M.move g z (into z u)

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable [Countable k] [MeasurableConstVAdd Cell Ω] (M : Model k m μ gap X)

omit [Countable k] in
private theorem ray_lmap {u v : V k r} (T : V k r →ₗ[k] V k m) (ht : Injective T) : RayEq (T u) (T v) ↔ RayEq u v :=
  ⟨fun ⟨c,h⟩ => ⟨c,ht (h.trans (T.map_smul _ _).symm)⟩,fun ⟨c,h⟩ => ⟨c,(congrArg T h).trans (T.map_smul _ _)⟩⟩

private theorem measurable_transition (r : ℕ) (g : Cell) :
    @Measurable _ _ _ ⊤ fun z => transition r (M.carrier z) (M.carrier (g +ᵥ z)) (M.move g z) := by
  let : MeasurableSpace (V k m ≃ₗ[k] V k m) := ⊤
  let : MeasurableSpace (V k r ≃ₗ[k] V k r) := ⊤
  have : DiscreteMeasurableSpace (V k m ≃ₗ[k] V k m) := ⟨fun _ => trivial⟩
  have : Countable (V k m ≃ₗ[k] V k m) := countable_equiv
  let args (z : Ω) : Flat k m × Flat k m × (V k m ≃ₗ[k] V k m) := (M.carrier z,M.carrier (g +ᵥ z),M.move g z)
  have ma : Measurable args := M.measurable_carrier.prodMk ((M.measurable_carrier.comp (measurable_const_vadd (α := Ω) g)).prodMk (M.measurable_move g))
  let F (x : Flat k m × Flat k m × (V k m ≃ₗ[k] V k m)) := transition r x.1 x.2.1 x.2.2
  have mF : Measurable F := measurable_of_countable F
  exact mF.comp ma

/-- Degenerate default charts are only used off the conull exact-rank
stratum. In particular, a poor choice on a null set is not transported
through arbitrary exceptional orbits. -/
theorem rechart (rank : ∀ᵐ z ∂μ, finrank k (M.carrier z) = r) :
    ∃ N : Model k r μ gap X, Nonempty (Coordinates M N) := by
  let := (pairInvariant_iff_z2 μ).mp M.drawing.erg.toPairInvariant
  let q z (i : Flag) := if (X z).live i.1 = true then coords r (M.carrier z) (M.q z i) else 0
  let tr g z := transition r (M.carrier z) (M.carrier (g +ᵥ z)) (M.move g z)
  let e z := embed r (M.carrier z)
  have mq (i : Flag) : Measurable fun z => q z i := by
    let f : Flat k m × V k m → V k r := fun x => coords r x.1 x.2
    have readC : Measurable (f ∘ fun z => (M.carrier z,M.q z i)) := (measurable_of_countable f).comp (M.measurable_carrier.prodMk (M.read i))
    exact Measurable.ite (measurableSet_liveEvent M.drawing.measurable i.1) readC measurable_const
  have mt := measurable_transition M r
  have read' : ∀ᵐ z ∂μ, ∀ i : Flag, (X z).live i.1 = true → e z (q z i) = M.q z i := by
    filter_upwards [rank] with z h i hi
    simpa only [q,if_pos hi] using read_back h (mem_rowSpan (q := M.q z) (b := (X z).live) (p := i.1) hi (mem_univ i.2))
  have move' (g : Cell) : ∀ᵐ z ∂μ, ∀ u, e (g +ᵥ z) (tr g z u) = M.move g z (e z u) := by
    filter_upwards [rank,M.carrier_move g] with z hz he u; exact transition_eq _ hz he.symm u
  have mapP : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → (pencil (q z) p).map (e z) = pencil (M.q z) p := by
    filter_upwards [read'] with z h p hl
    rw [pencil,Submodule.map_span,← Set.range_comp]; exact congrArg (span k) (congrArg Set.range (funext fun j => h (p,j) hl))
  let N : Model k r μ gap X := {
    drawing := M.drawing, q := q, read := mq, move := tr, measurable_move := mt
    transport := fun g => by
      let mp := (measurePreserving_vadd (α := Ω) g μ).quasiMeasurePreserving
      filter_upwards [M.drawing.equivariant g,M.transport g,read',mp.tendsto_ae read',mp.tendsto_ae rank,move' g] with z eqn h old new hr ht i
      by_cases hp : (X (g +ᵥ z)).live i.1 = true
      · have oldhp : (X z).live (Code.moveFlag g i).1 = true := by simpa only [eqn,Code.shift_live,Code.moveFlag] using hp
        apply (ray_lmap (e (g +ᵥ z)) (faithful hr)).mp; rw [new i hp,ht,old _ oldhp]; exact h i
      · have oldhp : ¬ (X z).live (Code.moveFlag g i).1 = true := by simpa only [eqn,Code.shift_live,Code.moveFlag] using hp
        simp only [q,if_neg hp,if_neg oldhp,map_zero]; exact ⟨1,by simp⟩
    names := by
      filter_upwards [rank,M.names,read'] with z h named read i j hi hj
      rw [← ray_lmap (u := q z i) (v := q z j) (e z) (faithful h),read i hi,read j hj]; exact named i j hi hj
    pairs := by
      filter_upwards [rank,M.pairs,read',mapP] with z h pair read map p hp a b hab
      obtain ⟨li,eqn⟩ := pair p hp a b hab
      have pairEq : (e z) ∘ ![q z (p,a),q z (p,b)] = ![M.q z (p,a),M.q z (p,b)] := by funext i; fin_cases i <;> apply read _ hp
      refine ⟨LinearIndependent.of_comp (e z) (pairEq.symm ▸ li),Submodule.map_injective_of_injective (faithful h) ?_⟩
      rw [map _ hp,Submodule.map_span,← Set.range_comp,pairEq]; exact eqn
    centers := by
      filter_upwards [M.centers,mapP] with z center map p t hp ht he
      apply center p t hp ht; rw [← map p hp,← map t ht,he] }
  refine ⟨N,⟨e,?_,rank.mono fun _ h => ⟨faithful h,image h⟩,read',.of_forall fun z i h => by change q z i = 0; simp [q,h],move'⟩⟩
  let : MeasurableSpace (V k r →ₗ[k] V k m) := ⊤
  exact (measurable_of_countable (embed r)).comp M.measurable_carrier

variable {M} {N : Model k r μ gap X} (C : Coordinates M N)
include C

omit [Countable k] [MeasurableConstVAdd Cell Ω] in
theorem Coordinates.full : ∀ᵐ z ∂μ, N.carrier z = ⊤ := by
  filter_upwards [C.faithful,C.read] with z ⟨faith,rangeEq⟩ read
  apply Submodule.map_injective_of_injective faith
  rw [Submodule.map_top,rangeEq,Model.carrier,rowSpan,Submodule.map_span,Model.carrier,rowSpan]
  apply congrArg (span k); ext v; constructor
  · rintro ⟨_,⟨p,hp,a,ha,rfl⟩,rfl⟩; exact ⟨p,hp,a,ha,read (p,a) hp |>.symm⟩
  · rintro ⟨p,hp,a,ha,rfl⟩; exact ⟨_,⟨p,hp,a,ha,rfl⟩,read (p,a) hp⟩

omit [Countable k] [MeasurableConstVAdd Cell Ω] in
theorem Coordinates.broad [IsFiniteMeasure μ] {d : ℕ} (hb : Broad M d) : Broad N d := by
  intro A ε η hA hε hη; filter_upwards [hb A ε η hA hε hη] with n hn
  apply lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hn
  filter_upwards [C.read] with z read H
  obtain ⟨⟨S,U⟩,⟨hS,hU⟩,hL⟩ := H
  refine ⟨(S.map (C.into z),U),⟨(Submodule.finrank_map_le _ _).trans hS,fun i hi => ?_⟩,hL⟩
  obtain ⟨hr,hW,hJ,hm⟩ := hU i hi
  exact ⟨hr,hW,hJ,_,hm,read i hr.1⟩

end
end E101.Camera.Breadth
