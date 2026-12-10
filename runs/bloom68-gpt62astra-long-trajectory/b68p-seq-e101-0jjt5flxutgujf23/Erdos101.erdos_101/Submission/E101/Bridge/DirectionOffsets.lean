import Submission.E101.Bridge.DirectionCount
import Submission.E101.Additive.IncidChart

/-! # Offset Ruzsa and the real finite projection estimate

On a single direction the common quotient values count *rows*, not just
occurrences with multiplicity. Project the two self-difference estimates
only after taking this quotient. The finite ordered incidence estimate
then applies to the full set of unscaled mixed differences.
-/
namespace E101.Bridge.Direction
open Finset Submodule Function
open scoped Classical Pointwise
noncomputable section
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- One nonzero representative per projective direction. The last field is
the extra distinct-supporting-line hypothesis, not pair uniqueness. -/
structure Bearings (P : Finset ι) (a b d : ι → V) : Prop where
  nz : ∀ p ∈ P, d p ≠ 0
  line : ∀ p ∈ P, span ℝ {b p-a p} = span ℝ {d p}
  distinct : ∀ p ∈ P, ∀ t ∈ P, d p ∈ span ℝ {d t} → d p = d t
  separate : ∀ p ∈ P, ∀ t ∈ P, d p = d t → a p-a t ∈ span ℝ {d t} → p = t

namespace Bearings
variable {P S : Finset ι} {a b d : ι → V} (H : Bearings P a b d)
include H

theorem mono (sub : S ⊆ P) : Bearings S a b d where
  nz _ h := H.nz _ (sub h)
  line _ h := H.line _ (sub h)
  distinct _ h _ h' := H.distinct _ (sub h) _ (sub h')
  separate _ h _ h' := H.separate _ (sub h) _ (sub h')

theorem along (p) (hp : p ∈ P) : b p-a p ∈ span ℝ {d p} := by rw [← H.line p hp]; exact mem_span_singleton_self _

theorem key_of_diff {p t} (hp : p ∈ P) (ht : t ∈ P) (eqn : b p-a p = b t-a t) : d p = d t := by
  apply H.distinct _ hp _ ht; rw [←H.line t ht,←eqn,H.line p hp]; exact mem_span_singleton_self _

theorem fiber_cap (u : V) : (P.filter fun p => d p = u).card ≤ (P.image a).card := by
  apply card_le_card_of_injOn a (fun _ h => mem_image_of_mem _ (mem_filter.mp h).1)
  intro p hp t ht e
  obtain ⟨hp,ep⟩ := mem_filter.mp hp; obtain ⟨ht,et⟩ := mem_filter.mp ht
  exact H.separate _ hp _ ht (ep.trans et.symm) (by rw [e,sub_self]; exact zero_mem _)

end Bearings

omit [Module ℝ V] in
private theorem map_diffs {W : Type*} [AddCommGroup W] (f : V →+ W) (B A : Finset V) :
    (B-A).image f = B.image f - A.image f := by
  ext z; constructor
  · rintro hz; obtain ⟨w,hw,rfl⟩ := mem_image.mp hz; obtain ⟨b,hb,a,ha,rfl⟩ := mem_sub.mp hw
    rw [map_sub]; exact sub_mem_sub (mem_image_of_mem _ hb) (mem_image_of_mem _ ha)
  · rintro hz; obtain ⟨b,hb,a,ha,rfl⟩ := mem_sub.mp hz
    obtain ⟨b,hB,rfl⟩ := mem_image.mp hb; obtain ⟨a,hA,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨b-a,sub_mem_sub hB hA,map_sub ..⟩

/-- Width in the quotient on a direction with many distinct supporting rows. -/
theorem quotient_width (P : Finset ι) (a b d : ι → V) (H : Bearings P a b d) (u : V) {K M n : ℕ}
    (hn : 0 < n) (rich : n ≤ K*(P.filter fun p => d p = u).card)
    (left : (P.image a - P.image a).card ≤ M*n) (right : (P.image b - P.image b).card ≤ M*n) :
    ((P.image b - P.image a).image (span ℝ {u}).mkQ).card ≤ (K*M^2)*n := by
  let π := (span ℝ {u}).mkQ.toAddMonoidHom
  let F := P.filter fun p => d p = u
  let A := P.image a; let B := P.image b
  let Z := F.image fun p => π (a p)
  have count : Z.card = F.card := card_image_of_injOn fun p hp q hq eqn => by
    obtain ⟨hp,hpu⟩ := mem_filter.mp hp; obtain ⟨hq,hqu⟩ := mem_filter.mp hq
    exact H.separate p hp q hq (hpu.trans hqu.symm) (hqu ▸ (Submodule.Quotient.eq _).mp eqn)
  have commonA : Z ⊆ A.image π := by
    intro w hw; obtain ⟨p,hp,rfl⟩ := mem_image.mp hw; exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mp hp).1)
  have commonB : Z ⊆ B.image π := by
    intro w hw; obtain ⟨p,hp,rfl⟩ := mem_image.mp hw; obtain ⟨hp,ep⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨b p,mem_image_of_mem _ hp,(Submodule.Quotient.eq _).mpr (ep ▸ H.along p hp)⟩
  have bound (L : Finset V) (h : Z ⊆ L.image π) (small : (L-L).card ≤ M*n) : (L.image π - Z).card ≤ M*n := by
    apply (card_le_card (sub_subset_sub (s₁ := L.image π) Subset.rfl h)).trans
    rw [←map_diffs]; exact card_image_le.trans small
  let X := B-A
  have tri : (X.image π).card*Z.card ≤ (M*n)*(M*n) := by
    rw [show X = B-A from rfl,map_diffs]
    exact (ruzsa_triangle_inequality_sub_sub_sub (B.image π) Z (A.image π)).trans
      (Nat.mul_le_mul (bound _ commonB right) (bound _ commonA left))
  change (X.image π).card ≤ _
  apply Nat.le_of_mul_le_mul_right (c := n) _ hn
  calc _ ≤ (X.image π).card*(K*Z.card) := Nat.mul_le_mul_left _ (count.symm ▸ rich)
       _ = K*((X.image π).card*Z.card) := by ring
       _ ≤ K*((M*n)*(M*n)) := Nat.mul_le_mul_left _ tri
       _ = _ := by ring

/-- The full mixed-difference constant after restricting the rows. -/
def projectionCost (M : ℕ) := let K := 2*M; let C := K*M^2; 72*C+288*K*C^2

/-- Linear size of **all** differences between the two banks, not just
those on the graph. The proof tests linearly many popular directions. -/
theorem full_differences (P : Finset ι) (a b d : ι → V) (H : Bearings P a b d) {M n : ℕ}
    (hM : 0 < M) (large : 4*M ≤ n) (mass : n*n ≤ M*P.card) (asz : (P.image a).card ≤ n) (dsz : (P.image d).card ≤ n)
    (left : (P.image a - P.image a).card ≤ M*n) (right : (P.image b - P.image b).card ≤ M*n) :
    (P.image b - P.image a).card ≤ projectionCost M*n := by
  let K := 2*M
  let E := P.filter fun p => n ≤ K*(P.filter fun t => d t = d p).card
  have sub : E ⊆ P := filter_subset ..
  have hn : 0 < n := by omega
  have pop : n*n ≤ K*E.card := by
    simpa only [Nat.mul_one] using popular_rows P d (J := 1) (by decide) (by simpa using dsz) mass
  have many := many_values E d hn pop (fun u _ => (card_le_card (filter_subset_filter _ sub)).trans ((H.fiber_cap u).trans asz))
  apply Incid.projection_bound_quotients (k := ℝ) _ (E.image d) (K := K) (C := K*M^2) _ _ (by dsimp [K]; positivity) (by dsimp [K]; omega) many
  · intro u hu; obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact quotient_width P a b d H (d p) hn (mem_filter.mp hp).2 left right
  · intro u hu; obtain ⟨p,hp,rfl⟩ := mem_image.mp hu; exact H.nz p (sub hp)
  · intro u hu v hv; obtain ⟨p,hp,rfl⟩ := mem_image.mp hu; obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact H.distinct _ (sub hp) _ (sub ht)

end
end E101.Bridge.Direction
