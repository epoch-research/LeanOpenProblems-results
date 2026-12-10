import Submission.StaticMarked
import Submission.EulerConstants

/-! # A static carrier from the two actual seed-site fields

In the unary field we adjoin the finite common seed roster, followed by both
site coordinates. In the marked field we adjoin the very same seeds and site
over the marked coefficient field. This removes the compositum-membership and
derivation inputs to both forms of the marked carrier theorem. -/

namespace Erdos104.SeedCarrier
noncomputable section
open Filter RaggedScalars StaticMarked IntermediateField Polynomial
open scoped Erdos104.RaggedScalars

variable {I E L ι : Type} [Field L] (V : Ultrafilter E) (p : E → I) (c : I → Subfield L)
local notation "U" => V.map p
local notation "O" => small (V.map p) c
local notation "S" => small V (c ∘ p)
local notation "M" => UField (V.map p) L
local notation "J" => UField V L
local notation "j" => lift V p

/-- Adjoin the two site coordinates after adjoining common seeds (no choices). -/
abbrev site {F T : Type*} [Field F] [Field T] [Algebra F T] {ι : Type*} (s : ι → T) (z w : T) :=
  adjoin (adjoin F (Set.range s)) ({z,w} : Set T)

private theorem fg {F T ι : Type*} [Field F] [Field T] [Algebra F T] [Finite ι]
    (s : ι → T) (z w : T) : ((site (F:=F) s z w).restrictScalars F).FG := by
  rw [site,adjoin_adjoin_left]
  exact fg_adjoin_of_finite ((Set.finite_range s).union (Set.toFinite _))

private theorem site_z {F T ι : Type*} [Field F] [Field T] [Algebra F T]
    (s : ι → T) (z w : T) : z ∈ site (F:=F) s z w := subset_adjoin _ _ (Set.mem_insert z {w})
private theorem site_w {F T ι : Type*} [Field F] [Field T] [Algebra F T]
    (s : ι → T) (z w : T) : w ∈ site (F:=F) s z w := subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)

private theorem scalar_mem {B : IntermediateField O M} (r : S) : r.1 ∈ compField V p c B :=
  Subfield.subset_closure (Or.inl ⟨r,rfl⟩)
private theorem moving_mem {B : IntermediateField O M} {x : M} (h : x ∈ B) : j x ∈ compField V p c B :=
  Subfield.subset_closure (Or.inr ⟨⟨_,h⟩,rfl⟩)

/-- In the joint seed-site field every element, not merely the observed
coordinates, belongs to the actual compositum in the marked array. -/
theorem joint_le (s : ι → M) (t : ι → J) (hst : ∀i,j (s i)=t i) (z w : M) :
    (site (F:=S) t (j z) (j w)).toSubfield ≤
      compField V p c ((site (F:=O) s z w).restrictScalars O) := by
  let B := (site (F:=O) s z w).restrictScalars O
  let T := compField V p c B
  have hs (i:ι) : s i ∈ B := (site (F:=O) s z w).algebraMap_mem
    ⟨s i,subset_adjoin _ _ (Set.mem_range_self i)⟩
  have ha : (adjoin S (Set.range t)).toSubfield ≤ T := by
    rw [adjoin_toSubfield,Subfield.closure_le]
    rintro _ (⟨r,rfl⟩|⟨i,rfl⟩)
    · exact scalar_mem V p c r
    · rw [←hst]
      exact moving_mem V p c (hs i)
  rw [site,adjoin_toSubfield,Subfield.closure_le]
  rintro _ (⟨r,rfl⟩|h)
  · exact ha r.property
  · rcases h with rfl|h
    · exact moving_mem V p c (show z∈B from site_z s z w)
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      exact moving_mem V p c (show w∈B from site_w s z w)

private theorem exactD [Finite ι] [CharZero L] [∀ i,IsAlgClosed (c i)] (s : ι→M) (z w:M) :
   let B := (site (F:=O) s z w).restrictScalars O
   ∃ D : Derivation O B B, EulerConstants.HasConstants D := by
  let _ : IsAlgClosed O := small_isAlgClosed U c
  let _ : CharZero M := ⟨fun m n h ↦ by
    have he : ∀ᶠ _ in ((V.map p) : Filter I), (m:L)=n := Germ.coe_eq.mp h
    obtain ⟨_,hh⟩ := he.exists
    exact_mod_cast hh⟩
  let _ : Algebra.EssFiniteType O ((site (F:=O) s z w).restrictScalars O) := essFiniteType_iff.mpr (fg s z w)
  exact EulerConstants.exists_deriv

section Main
variable [Finite ι] [CharZero L] [∀i,IsAlgClosed (c i)]

/-- Comparable fields. Either role can be the larger field. The output keeps
the original site (not a reflected coordinate), with ordinate degree ≤1. -/
theorem single (s : ι → M) (t : ι → J) (hst : ∀i,j (s i)=t i) (α β : ∀ e,c (p e))
    (z₀ : I → L) (w : M) (hm : ∀ᶠ i in (U:Filter I), z₀ i∉c i)
    (ha : ∀ f : I→L, ¬∀ᶠ e in (V:Filter E),(α e:L)=f (p e))
    (u : site (F:=S) t (j (row U z₀)) (j w))
    (hu : (u.1 : J)^2 = disc (row V (fun e↦(α e:L))) (row V (fun e↦(β e:L))) (j (row U z₀)) (j w)) :
    ∃ P : O[X][X], Irreducible P ∧ P.natDegree ≤ 1 ∧
      evalPair P (row V (fun e↦(α e:L))) (row V (fun e↦(β e:L))) = 0 ∧
      evalPair P (row U z₀) w = 0 := by
  let B := (site (F:=O) s (row U z₀) w).restrictScalars O
  obtain ⟨D,hD⟩ := exactD V p c s (row U z₀) w
  exact marked_carrier_single V p c B D hD α β z₀ ⟨_,site_z s (row U z₀) w⟩ ⟨_,site_w s (row U z₀) w⟩ rfl hm ha
    u.1 ((joint_le V p c s t hst (row U z₀) w) u.property) (by simpa only [pow_two] using hu.symm)

/-- Independent quadratics. The root lies in the common joint seed field;
the conjugate coordinates are given in the unary seed-site field. -/
theorem product (s : ι → M) (t : ι → J) (hst : ∀i,j (s i)=t i) (α β : ∀ e,c (p e))
    (z₀ : I → L) (w : M) (hm : ∀ᶠ i in (U:Filter I), z₀ i∉c i)
    (ha : ∀ f : I→L, ¬∀ᶠ e in (V:Filter E),(α e:L)=f (p e))
    (z' w' : site (F:=O) s (row U z₀) w) (hne : row U z₀ ≠ z'.1)
    (u : adjoin S (Set.range t))
    (hu : let a:=row V (fun e↦(α e:L)); let b:=row V (fun e↦(β e:L));
      (u.1 : J)^2 = disc a b (j (row U z₀)) (j w) * disc a b (j z'.1) (j w'.1)) :
    ∃ P : O[X][X], Irreducible P ∧ P.natDegree ≤ 3 ∧
      evalPair P (row V (fun e↦(α e:L))) (row V (fun e↦(β e:L))) = 0 ∧
      (evalPair P (row U z₀) w = 0 ∨ evalPair P (row U z₀) w'.1 = 0 ∨
       evalPair P (row U z₀) (w'.1+4/(row U z₀-z'.1)) = 0) := by
  let B := (site (F:=O) s (row U z₀) w).restrictScalars O
  obtain ⟨D,hD⟩ := exactD V p c s (row U z₀) w
  apply marked_carrier V p c B D hD α β z₀ ⟨_,site_z s (row U z₀) w⟩ ⟨_,site_w s (row U z₀) w⟩
    z' w' rfl hm ha u.1
  · exact joint_le V p c s t hst (row U z₀) w ((site (F:=S) t (j (row U z₀)) (j w)).algebraMap_mem u)
  · exact Or.inr ⟨fun h ↦ hne (congrArg Subtype.val h),by simpa only [pow_two] using hu.symm⟩

end Main
end
end Erdos104.SeedCarrier
