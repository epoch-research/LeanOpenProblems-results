import Submission.Proof66.Research.RootFrame
import Submission.Proof66.Research.HashParams
/-! # Finite colors obtained from the lattice and numerical parameter choice -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66Hash
open Finset Erdos66.HashLattice Erdos66.Work Erdos66.Digits
noncomputable section
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K]

/-- In characteristic `P`, any independent integral radicands with physical roots and
nonzero auxiliary roots yield the frame color with a numerical (finite) palette. -/
theorem exists_root_color (J : Type*) [DecidableEq J] {P D s a g₀ Q : ℕ} [Fact P.Prime]
    (hDs : D ≤ s^2) (c : ι → ℕ)
    (hc : ∀ t : Finset ι, t.Nonempty → ¬IsSquare (∏ i ∈ t, (c i:ℚ)))
    (α : ι → ZMod P) (hα : ∀ i, α i^2 = c i) (two : (2:ZMod P)≠0)
    (q : HashSizes P (2^Fintype.card ι) D (∏ i, (1+c i)) a g₀ Q)
    [CharP K q.l] [NeZero (2:K)] (hK : Fintype.card K = q.l^2)
    (β : ι → K) (hβ : ∀ i, β i ≠ 0) :
    ∃ (N : ℕ) (H : ZMod P → Fin N), Real.log N ≤ (3/(D:ℝ))*Real.log P ∧
    ∀ (B : Finset J) (A : J → Matrix (Finset ι) (Finset ι) ℤ)
      (r : J → ZMod P) (r' : (ι → Bool) → J → K),
    (∀ j ∈ B, ∀ z, rootEval α ((A j).mulVec z) = r j * rootEval α z) →
    (∀ j ∈ B, ∀ i i', |A j i i'|≤(a:ℤ)) → (∀ j ∈ B, r j≠0) →
    (∀ b j, j ∈ B → ∀ z, signedEval β b ((A j).mulVec z) = r' b j * signedEval β b z) →
    (∀ b j, j ∈ B → r' b j≠0) → (∀ b, Set.InjOn (r' b) B) →
    ∀ μ V : ZMod P, V ≠ 0 → (B.filter fun j => H (μ + r j*V) = H (μ - r j*V)).card ≤ 2*s-1 := by
  classical
  let I := Finset ι
  have hI : Fintype.card (Finset ι) = 2^Fintype.card ι := Fintype.card_finset
  have hρ := rootEval_surj P α
  have hf := has_frames_root c hc α hα
  have Mpos : 0 < (q.M:ℤ) := by exact_mod_cast (show 0<q.M by have := q.M_large; omega)
  have Lpos : 0 < (q.L:ℤ) := by exact_mod_cast q.L_pos
  have auxM : (q.M:ℤ) < q.l := by exact_mod_cast (show q.M<q.l by have := q.aux_gt; omega)
  have auxL : (q.L:ℤ) < q.l := (by exact_mod_cast q.L_le_M : (q.L:ℤ) ≤ q.M).trans_lt auxM
  have cover : Fintype.card (ZMod P) < (q.u+1)^ Fintype.card (Finset ι) := by simpa only [ZMod.card,hI] using q.cover
  have gap : (2*(Fintype.card (Finset ι)*(∏ i, (1+c i))*q.U)+1)^ Fintype.card (Finset ι) < Fintype.card (ZMod P) := by
    simpa only [ZMod.card,hI] using q.gap
  have hs (x : ZMod P) (i : Finset ι) : 2*|lift hρ x i| < (q.M:ℤ)^D := by
    have hx := bounded_lift hf hρ cover x i
    have he : (2:ℤ)*((Fintype.card (Finset ι) * (Fintype.card (Finset ι)*(∏ j, (1+c j))*q.u):ℕ):ℤ) < (q.M:ℤ)^D := by
      rw [hI]; exact_mod_cast (by simpa only [mul_assoc] using q.digits)
    linarith only [hx,he]
  have hk (z : Finset ι → ℤ) (hz : rootEval α z = 0) (hbd : ∀ i, |z i| < (q.U:ℤ)) : z=0 :=
    eq_zero_of_short_kernel hf hρ gap (fun i => (hbd i).le) hz
  have subL : ((q.L - 1 : ℕ) : ℤ) = (q.L:ℤ) - 1 := by rw [Nat.cast_sub q.L_pos, Nat.cast_one]
  have hcoord : (Fintype.card (Finset ι):ℤ) * a * ((q.L:ℤ)-1) < (q.M:ℤ) := by
    rw [←subL,hI]; exact_mod_cast q.small_coord
  have hg : (Fintype.card (Finset ι):ℤ) * a * ((q.L:ℤ)-1)*(∑ i ∈ range D, (q.M:ℤ)^i)<(q.U:ℤ) := by
    rw [←subL,hI]; exact_mod_cast q.small_gap
  letI : Fact q.l.Prime := ⟨q.aux_prime⟩
  obtain ⟨H,hH⟩ := exists_frame_color J D s hDs (rootEval α) hρ two (signedEval β)
    q.M q.L q.U a Mpos q.M_odd.natCast Lpos (by positivity) hs hk hcoord hg (fun z hz hsmall =>
      signedEval_separates q.l β hβ hz (fun i => by have := hsmall i; linarith only [this,auxL,abs_nonneg (z i)]))
  let Γ := Palette (q.M:ℤ) q.L D (Finset ι) × ((ι→Bool)→K)
  refine ⟨Fintype.card Γ,fun x => Fintype.equivFin Γ (H x),?_,?_⟩
  · have hbucket : bucketCount (q.M:ℤ) (q.L:ℤ) = 2*(q.M/q.L)+3 := by rw [bucketCount,←Int.natCast_ediv]; norm_cast
    have hC : Fintype.card Γ = (2*(2*(q.M/q.L)+3))^(2^Fintype.card ι*D)*(q.l^2)^(2^Fintype.card ι) := by
      simp only [Γ,Fintype.card_prod,hbucket,hI,Fintype.card_fun,hK,Fintype.card_bool,Fintype.card_fin,←pow_mul]
      rw [mul_comm (2*(q.M/q.L)+3) 2]
    rw [hC]; exact q.palette
  · intro B A r r' h1 h2 h3 h4 h5 h6 μ V hv
    simpa only [Equiv.apply_eq_iff_eq] using hH B A r r' h1 h2 h3 h4 h5 h6 μ V hv
end
end Erdos66Hash
