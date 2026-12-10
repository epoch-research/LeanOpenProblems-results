import Submission.E101.Additive.SamplerRank
import Submission.E101.Additive.SamplerBox

/-! # The transcendental exit, without a field-degree assumption

Use only side two but request *more powers than the lattice rank*. Each
power times the common nonzero collision vector lies in the original
integer lattice. Transcendence makes these integer-linearly independent.
-/
noncomputable section
open Finset Polynomial Submodule Module
open scoped Classical Pointwise
namespace E101.Terminal.Sampler

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem powers_independent {t : ℝ} (tr : Transcendental ℚ t) {g : V} (hg : g ≠ 0) (d : ℕ) :
    LinearIndependent ℤ (fun i : Fin d => (t^i.val) • g) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  have hs : (∑ j, (f j : ℝ)*t^j.val) • g = 0 := by
    simpa only [sum_smul,mul_smul,Int.cast_smul_eq_zsmul] using hf
  have zero := (smul_eq_zero.mp hs).resolve_right hg
  let P : ℚ[X] := ∑ j, monomial j.val (f j : ℚ)
  have hp : aeval t P = 0 := by simpa [P,aeval_monomial] using zero
  have ep : P = 0 := transcendental_iff_injective.mp tr (hp.trans (map_zero _).symm)
  have c := congrArg (fun p : ℚ[X] => p.coeff i.val) ep
  simpa [P,finsetSum_coeff,coeff_monomial,Fin.val_inj] using c

/-- No true-pencil or cap hypotheses are needed for this branch. The crop
threshold is uniform even in the transcendental scalar. -/
theorem transcendental_bound {t : ℝ} (tr : Transcendental ℚ t) {k n : ℕ} (hk : 0 < k)
    (T : Table V t k n) :
    let M := restrictionCost k
    n < cropSize k ((M^2)^3+1) 2 := by
  let M := restrictionCost k
  let K := M^2
  let d := K^3+1
  change n < cropSize k d 2
  by_contra! large
  have hn : 0 < n := (Nat.succ_pos _).trans_le large
  obtain ⟨U,X,c,e,uA,_,_,xs,ud,both,_⟩ := restrict_table T hk hn
  have bound : (U-U).card ≤ K*X.card := calc
    _ ≤ M*U.card := ud
    _ ≤ M*(M*X.card) := Nat.mul_le_mul_left _ (((card_le_card uA).trans T.sizeA).trans xs)
    _ = _ := by dsimp [K]; ring
  have diff : (X-X).card ≤ K*X.card := by
    apply le_trans (card_le_card (t := U-U) ?_) bound
    rintro z hz; obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    simpa using sub_mem_sub (both _ hb).1 (both _ ha).1
  have mixed : (X-t • X).card ≤ K*X.card := by
    refine le_trans (card_le_card_of_injOn (fun z => c-e-z) (t := U-U) ?_ sub_right_injective.injOn) bound
    intro z hz; obtain ⟨a,ha,_,hb,rfl⟩ := mem_sub.mp hz
    obtain ⟨b,hb',rfl⟩ := mem_smul_finset.mp hb
    change c-e-(a-t • b) ∈ U-U
    rw [show c-e-(a-t • b) = (c-a)-(e-t • b) by abel]
    exact sub_mem_sub (both _ ha).1 (both _ hb').2
  have many : colors K d 2 < X.card := by
    by_contra! h
    have := xs.trans (Nat.mul_le_mul_left M h)
    change M*colors K d 2+1 ≤ n at large; omega
  have hX := card_pos.mp (Nat.zero_le _ |>.trans_lt many)
  have ht : t ≠ 0 := by rintro rfl; exact tr isAlgebraic_zero
  obtain ⟨g,hg,all⟩ := scalar_collision ht hX diff mixed d 2 many
  let L := span ℤ (X : Set V)
  have inc (z) (hz : z ∈ X-X) : z ∈ L := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz; exact L.sub_mem (subset_span ha) (subset_span hb)
  have inside (i : Fin d) : (t^i.val) • g ∈ L := by
    have h : (t^i.val) • g ∈ (X-X)-(X-X) := by simpa using all i (1 : Fin 2)
    obtain ⟨a,ha,b,hb,e⟩ := mem_sub.mp h; exact e ▸ L.sub_mem (inc _ ha) (inc _ hb)
  let P (i : Fin d) : L := ⟨_,inside i⟩
  have li : LinearIndependent ℤ P := LinearIndependent.of_comp L.subtype (powers_independent tr hg d)
  let : Module.Finite ℤ L := Module.Finite.span_of_finite _ X.finite_toSet
  let : IsAddTorsionFree V := IsAddTorsionFree.of_isTorsionFree ℝ V
  have lo : d ≤ finrank ℤ L := by simpa only [Fintype.card_fin] using li.fintype_card_le_finrank
  exact (Nat.not_succ_le_self _) (lo.trans (lattice_rank_bound hX diff))

end E101.Terminal.Sampler
