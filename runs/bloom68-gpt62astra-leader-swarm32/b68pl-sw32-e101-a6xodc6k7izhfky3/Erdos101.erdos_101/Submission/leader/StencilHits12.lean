import Submission.Stencil8
import Submission.SquareHits12
import Submission.MotifScene12

/-! Actual nonalgebraic word recurrence, in the same varying fields used
to test valid stencils. The projection to the affine geometry only asks
for coordinate agreement at truly marked sites. No field is identified
with its translate when selecting or replaying a witness. -/
namespace Erdos101.StencilHits12
open PrimaryType8 MeasureTheory Filter Plot12 AffineSource12 WindowScene12
open scoped Classical
variable {Ω κ:Type*} [MeasurableSpace Ω] [Countable κ] {A:FieldFamily Ω κ}

/-- The actual two tagged coordinates from the stationary diagram. -/
noncomputable def point (C:Stencil8.Coordinates A Rank) (w:Ω) (z:Rank) (i:Fin 4) :=
  ((A.D w).x (C.name z i 0),(A.D w).x (C.name z i 1))

/-- One word, chosen BEFORE the cofinal radii; `anchor` only certifies
that the fixed roles are pairwise different. -/
structure Witness (C:Stencil8.Coordinates A Rank) (w:Ω) where
  k : Stencil8.Word Rank
  anchor : Rank
  valid : C.trueWord k anchor w
  beta : ℝ
  pos : 0 < beta
  dense : ∃ᶠ n in atTop,beta*((square n).card:ℝ) < (Stencil8.hits (C.system.bad k) (square n) w).card

/-- A nonalgebraic positive event in a genuinely stationary field family
produces a single witness and permits any simultaneous a.e. requirement. -/
theorem extract (C:Stencil8.Coordinates A Rank) (μ:Measure Ω) [IsProbabilityMeasure μ]
    (τ:Rank→Ω→Ω) (ht:∀z,MeasurePreserving (τ z) μ μ) (e:Rank→κ≃κ)
    (he:∀z w,(A.D (τ z w)).Preserves (A.D w) (e z))
    (hn:∀z z' i c,e z (C.name z' i c)=C.name (z+z') i c)
    (hm:∀z z',C.marked (z+z')=τ z ⁻¹' C.marked z')
    (H:0<μ {w | ¬ C.system.alg w}) {G:Ω→Prop} (hg:∀ᵐ w ∂μ,G w) :
    ∃w,G w ∧ Nonempty (Witness C w) := by
  obtain ⟨k,w,b,hb,hw,freq,_⟩ := C.extract μ τ ht e he hn hm H square square_nonempty hg
  obtain ⟨n,h⟩ := freq.exists
  have hz : (Stencil8.hits (C.system.bad k) (square n) w).Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast ((mul_nonneg hb.le (Nat.cast_nonneg _)).trans_lt h)
  obtain ⟨z,hz⟩ := hz
  exact ⟨w,hw,⟨k,z,(Finset.mem_filter.mp hz).2.1,b,hb,freq⟩⟩

namespace Witness
variable {C:Stencil8.Coordinates A Rank} {w:Ω} (U:Witness C w)

abbrev Idx := Fin (U.k.1+1)

def word : GainWords13.Word U.Idx Rank where
  host i := (U.k.2 i).off
  src i := (U.k.2 i).src
  dst i := (U.k.2 i).dst
  tag i := (U.k.2 i).tag
  sd i := (U.valid i).2.1
  st i heq := (U.valid i).2.2.1 (congrArg (fun r=>(point C w (U.anchor+(U.k.2 i).off) r).1) heq)
  dt i heq := (U.valid i).2.2.2.1 (congrArg (fun r=>(point C w (U.anchor+(U.k.2 i).off) r).1) heq)

abbrev next : Equiv.Perm U.Idx := Equiv.addRight 1

private theorem physical {F:Type*} [Field F] [CharZero F] (φ:(A.D w).CoordField→ₐ[ℚ]F)
    (xy:Rank→Fin 4→F×F) (read:∀t,w∈C.marked t → ∀i,map2 φ.toRingHom (point C w t i)=xy t i)
    (z:Rank) (hv:C.trueWord U.k z w) (hn:Transcendental ℚ (C.holonomy U.k z w)) :
    trueCycle U.word U.next xy z := by
  have marked (i:U.Idx) : w∈C.marked (z+U.word.host i) := (hv i).1
  have hx (i:U.Idx) (r:Fin 4) : φ (point C w (z+U.word.host i) r).1 = (xy (z+U.word.host i) r).1 := congrArg Prod.fst (read _ (marked i) r)
  constructor
  · intro i
    rw [←read _ (marked i),←read _ (marked (U.next i))]
    exact congrArg (map2 φ.toRingHom) (Prod.ext ((hv i).2.2.2.2 0) ((hv i).2.2.2.2 1))
  · intro h; apply hn; apply (isAlgebraic_algHom_iff φ φ.injective).mp
    have eq : φ (C.holonomy U.k z w)=∏i:U.Idx,
        ((xy (z+U.word.host i) (U.word.src i)).1-(xy (z+U.word.host i) (U.word.tag i)).1) /
        ((xy (z+U.word.host i) (U.word.dst i)).1-(xy (z+U.word.host i) (U.word.tag i)).1) := by
      change φ (∏i:U.Idx,((point C w (z+U.word.host i) (U.word.src i)).1-(point C w (z+U.word.host i) (U.word.tag i)).1)/
        ((point C w (z+U.word.host i) (U.word.dst i)).1-(point C w (z+U.word.host i) (U.word.tag i)).1)) = _
      simp only [map_prod,map_div₀,map_sub,hx]
    rw [eq]; exact h

/-- The downstream field may be the full ordered primary plane while
word testing was done on its masked field. No off-component values are
compared. All four-point mark inclusions and cyclic raw field equations
are supplied at the same roots by the authentic f-358 `.trueWord`. -/
noncomputable def toRich {E F:Type*} [Field F] [CharZero F] (φ:(A.D w).CoordField→ₐ[ℚ]F)
    (xy:Rank→Fin 4→F×F) (read:∀t,w∈C.marked t → ∀i,map2 φ.toRingHom (point C w t i)=xy t i)
    (loc:E→Rank) (Q:Set E) (O:ℝ→Finset E) (site:∀t,w∈C.marked t→∃e∈Q,loc e=t)
    (rawDisk:∀e∈Q,∀R:ℝ,0≤R → ‖Plot12.pos (loc e)‖≤R → e∈O R) :
    Rich loc U.word.host O (trueCycle U.word U.next xy) := by
  let H n:=Stencil8.hits (C.system.bad U.k) (square n) w
  have test (n) (z) (hz:z∈H n) : C.trueWord U.k z w ∧ Transcendental ℚ (C.holonomy U.k z w) := (Finset.mem_filter.mp hz).2
  exact square_rich loc U.word.host O Q _ H U.beta U.pos U.dense (fun n=>Finset.filter_subset _ _)
    (fun n z hz=>U.physical φ xy read z (test n z hz).1 (test n z hz).2)
    (fun n z hz i=>site _ ((test n z hz).1 i).1) rawDisk

end Witness
end Erdos101.StencilHits12
