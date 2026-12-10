import Submission.SweepCountModel
import Submission.CoalescentCell

/-! Geometric necessary condition for violating the little-o assertion. Uses the neutral counting
definitions, definitionally identical to the ones in `Submission.Spec`. -/
namespace Erdos104.CircleSweep
open Erdos104.SweepCountModel
open Finset EuclideanGeometry Filter Asymptotics
open scoped EuclideanGeometry
noncomputable section

def coord (p : ℝ²) : Pt := (p 0,p 1)
lemma euc_coord (p : ℝ²) : Trimming.toEuclid (coord p)=p := by
  ext j; fin_cases j <;> simp [Trimming.toEuclid,coord]

def coordEmb : ℝ² ↪ Pt := ⟨coord, (show Function.LeftInverse Trimming.toEuclid coord from euc_coord).injective⟩

lemma hit_coord {s : Sphere ℝ²} {p : ℝ²} (hs : s.radius=1) : circum (coord p) (coord s.center) ↔ p∈s := by
  change Trimming.Hit (coord s.center) (coord p) ↔ _
  rw [Trimming.hit_iff_dist,euc_coord,euc_coord,mem_sphere',hs]

lemma coordinate_count (P : Finset ℝ²) (h0 : 0<unitCircleCount P) :
    ∃ S Q : Finset Pt, S.card=P.card ∧ Q.card=unitCircleCount P ∧ ∀ q∈Q, 3≤(points S q).card := by
  classical
  let U := {s : Sphere ℝ² | s.radius=1 ∧ 3 ≤ {p∈ (P:Set ℝ²) | p∈s}.ncard}
  have hf : U.Finite := Set.finite_of_ncard_ne_zero h0.ne'
  let T := hf.toFinset
  let S := P.map coordEmb
  let Q := T.image (fun s=>coord s.center)
  have hc (s : Sphere ℝ²) (hs:s∈T) : s.radius=1 ∧ 3 ≤ {p∈ (P:Set ℝ²) | p∈s}.ncard := hf.mem_toFinset.mp hs
  have hinj : Set.InjOn (fun s:Sphere ℝ²=>coord s.center) (T:Set (Sphere ℝ²)) := by
    intro a ha b hb he; exact Sphere.ext (coordEmb.injective he) ((hc a ha).1.trans (hc b hb).1.symm)
  refine ⟨S,Q,Finset.card_map _,(Finset.card_image_iff.mpr hinj).trans (Set.ncard_eq_toFinset_card U hf).symm,?_⟩
  intro q hq; obtain ⟨s,hs,rfl⟩:=mem_image.mp hq
  have hmatch : (P.filter fun p=>p∈s).map coordEmb = points S (coord s.center) := by
    ext v; constructor
    · intro hv; obtain ⟨p,hp,rfl⟩:=mem_map.mp hv
      obtain ⟨hp,hps⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_map.mpr ⟨p,hp,rfl⟩,(hit_coord (hc s hs).1).mpr hps⟩
    · intro hv; obtain ⟨hp,hps⟩:=mem_filter.mp hv; obtain ⟨p,hpP,rfl⟩:=mem_map.mp hp
      exact mem_map.mpr ⟨p,mem_filter.mpr ⟨hpP,(hit_coord (hc s hs).1).mp hps⟩,rfl⟩
  rw [←hmatch,card_map,←Set.ncard_coe_finset,Finset.coe_filter]
  exact (hc s hs).2

def Upper : Prop := (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ=> (n:ℝ)^2)

/-- Exact quadratic configurations witnessing failure occur at arbitrarily large sizes. -/
theorem quadratic_of_not_upper (hfail : ¬ Upper) : ∃ δ : ℝ, 0<δ ∧ Quadratic δ := by
  classical
  by_contra! hn
  apply hfail
  refine IsLittleO.of_bound (fun c hc=>?_)
  obtain ⟨k,hk⟩:=not_forall.mp (show ¬Quadratic c from hn c hc)
  apply eventually_atTop.mpr ⟨k,?_⟩
  intro n hnk
  simp only [norm_pow,Real.norm_natCast]
  by_cases hb : BddAbove (possibleUnitCircleCounts n)
  · obtain ⟨U,hU⟩ := Finset.exists_card_eq (α:=ℝ²) n
    have he := Nat.sSup_mem (show (possibleUnitCircleCounts n).Nonempty from ⟨unitCircleCount U,U,hU,rfl⟩) hb
    obtain ⟨P,hP,hct⟩ := he
    change unitCircleCount P=maxUnitCircleCount n at hct
    by_contra! hbad
    have hpos : 0 < unitCircleCount P := (Nat.cast_pos (α:=ℝ)).mp <| (mul_nonneg hc.le (sq_nonneg (n:ℝ))).trans_lt (hct.symm ▸ hbad)
    obtain ⟨S,T,hS,hT,hRich⟩ := coordinate_count P hpos
    apply hk ⟨S,T,?_,?_,hRich⟩
    · simpa [hS,hP] using hnk
    · simpa [hT,hS,hP,hct] using hbad.le
  · rw [maxUnitCircleCount,Nat.sSup_of_not_bddAbove hb,Nat.cast_zero]; positivity

/-- A counterexample sequence would give bounded finite-size coalescing configurations,
uniformly dense and arbitrarily close in space. -/
theorem bounded_cells_of_not_upper (hfail : ¬ Upper) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∃ K₀ : ℕ, ∀ K≥K₀, ∀ η : ℝ, 0<η →
      ∃ P Q : Finset Pt, (P.card:ℝ)≤a*K ∧ b*(K:ℝ)^2 ≤ Q.card ∧
        (∀ v∈Q,3≤(points P v).card) ∧ ∀ v∈Q,∀ w∈Q, |v.1-w.1|+|v.2-w.2| ≤ η := by
  obtain ⟨δ,hδ,h⟩:=quadratic_of_not_upper hfail
  exact bounded_cells_of_quadratic hδ h

end
end Erdos104.CircleSweep
#print axioms Erdos104.CircleSweep.bounded_cells_of_not_upper
