import Submission.BaseSupport
import Submission.RankColor

/-! # Polynomial interpolation packets in a metric-independent physical chart

A hereditary density bound on polynomial evaluation rows gives an actual finite partition
into interpolating parts, refined to a prescribed cardinality. Coordinates and the
linear-algebra field may be different: if estimates were obtained over a field extension,
the interpolating polynomials descend without any change of degree. -/
namespace Erdos1083.PolynomialPackets
open Finset MvPolynomial Submodule Module
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E σ K : Type*} [Field K]

/-- Point selectors are indexed by the physical samples, not the distinct coordinates. -/
def Deltas (z : E → σ → K) (D : ℕ) (X : Finset E) : Prop :=
  ∀i:X, ∃p:MvPolynomial σ K, p.totalDegree≤D ∧ ∀j:X, eval (z j.val) p = if j.val=i.val then 1 else 0

theorem interpolate {z : E → σ → K} {D : ℕ} {X : Finset E}
    (h : LinearIndepOn K (fun i => BaseSupport.row D (z i)) (X : Set E)) (v : X → K) :
    ∃p:MvPolynomial σ K,p.totalDegree≤D ∧ ∀i:X, eval (z i.val) p = v i := by
  let V := restrictTotalDegree σ K D
  let F (i : X) := BaseSupport.row D (z i.val)
  let ev : V →ₗ[K] (X → K) := LinearMap.pi F
  have h1 : LinearIndependent K F := h
  have h2 := h1.map' (LinearMap.ltoFun K V K K)
    (LinearMap.ker_eq_bot_of_injective (fun _ _ h => DFunLike.coe_injective h))
  have h3 : ev.range=⊤ := by
    apply top_unique
    rw [←span_flip_eq_top_iff_linearIndependent.mpr h2]
    exact Submodule.span_le.mpr (by rintro _ ⟨p,rfl⟩; exact ⟨p,rfl⟩)
  obtain ⟨p,hp⟩ := LinearMap.range_eq_top.mp h3 v
  exact ⟨p.val, (mem_restrictTotalDegree _ _ _).mp p.property,fun i => (congrFun (aeval_eq_eval (z i.val)) p.val).symm.trans (congrFun hp i)⟩

theorem deltas_of_indepOn {z : E → σ → K} {D : ℕ} {X : Finset E}
    (h : LinearIndepOn K (fun i => BaseSupport.row D (z i)) (X : Set E)) : Deltas z D X :=
  fun i => interpolate h (fun j => if j.val=i.val then 1 else 0)

/-- The partition conclusion is written out so this module can be consumed as
`MotionMoment3.Packets` without adding any motion-specific imports to the rank library. -/
theorem partition_of_row_bound [Fintype σ] (P : Finset E) (z : E → σ → K) (B : ℝ)
    (c : ℕ) (hc : 0 < c) (hrow : ∀ (D k : ℕ), 0 < D → 0 < k → B≤(k:ℝ)*D → ∀ T ⊆ P,
      T.card ≤ 2*k*D^2 → T.card ≤ c*k*finrank K (span K ((fun i => BaseSupport.row D (z i)) '' (T:Set E)))) :
    ∀ (D k m : ℕ), 0 < D → 0 < k → 0 < m → B≤(k:ℝ)*D → ∀ S ⊆ P, S.card ≤ 2*k*D^2 →
      ∃ π : Finpartition S, π.parts.card ≤ c*k + S.card/m ∧ ∀ X∈π.parts, X.card ≤ m ∧ Deltas z D X := by
  classical
  intro D k m hD hk hm hB S hSP hS
  obtain ⟨π,hπ,hparts⟩ := RankColor.exists_independent_packets S (fun i => BaseSupport.row D (z i))
    (c*k) m (Nat.mul_pos hc hk) hm fun T hT => hrow D k hD hk hB T (hT.trans hSP) ((card_le_card hT).trans hS)
  exact ⟨π,hπ,fun X hX => ⟨(hparts X hX).1,deltas_of_indepOn (hparts X hX).2⟩⟩

section Descent
variable {F : Type*} [Field F] [Algebra K F]

/-- Project coefficients by a linear functional over the coordinate field. -/
private def coeffProj (s : F →ₗ[K] K) (p : MvPolynomial σ F) : MvPolynomial σ K :=
  ∑ m∈p.support, monomial m (s (coeff m p))

private lemma proj_degree (s : F →ₗ[K] K) (p : MvPolynomial σ F) :
    (coeffProj s p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  exact fun a ha => (totalDegree_monomial_le _ _).trans (le_totalDegree ha)

private lemma proj_eval (s : F →ₗ[K] K) (p : MvPolynomial σ F) (x : σ → K) :
    eval x (coeffProj s p) = s (eval (algebraMap K F ∘ x) p) := by
  rw [eval_eq (algebraMap K F ∘ x) p]; simp only [map_sum,coeffProj,eval_monomial,Function.comp_apply,Finsupp.prod]
  apply sum_congr rfl; intro a _
  simp_rw [←map_pow]; rw [← map_prod,mul_comm (coeff a p),← Algebra.smul_def,map_smul]; ring

/-- Actual polynomials on `K` for a rank calculation over *any* extension `F/K`.
The retraction used on coefficients is linear, not a field retraction. -/
theorem deltas_descend (F : Type*) [Field F] [Algebra K F] (z : E → σ → K) (X : Finset E) (D : ℕ)
    (h : Deltas (fun x => algebraMap K F ∘ z x) D X) : Deltas z D X := by
  let ρ := Algebra.linearMap K F
  obtain ⟨s,hs⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot_of_injective (RingHom.injective _))
  have hone : s 1=1 := by simpa [ρ] using congrArg (fun f : K →ₗ[K] K => f 1) hs
  intro i
  obtain ⟨p,hp,he⟩ := h i
  refine ⟨coeffProj s p,(proj_degree s p).trans hp,?_⟩
  intro j; rw [proj_eval,he]; split <;> simp_all

theorem partition_over_extension [Fintype σ] (F : Type*) [Field F] [Algebra K F]
    (P : Finset E) (z : E → σ → K) (B : ℝ) (c : ℕ) (hc : 0 < c)
    (hrow : ∀(D k : ℕ), 0 < D → 0 < k → B≤(k:ℝ)*D → ∀ T ⊆ P, T.card ≤ 2*k*D^2 →
      T.card ≤ c*k*finrank F (span F ((fun i => BaseSupport.row D (algebraMap K F ∘ z i)) '' (T:Set E)))) :
    ∀ (D k m : ℕ), 0 < D → 0 < k → 0 < m → B≤(k:ℝ)*D → ∀ S ⊆ P, S.card ≤ 2*k*D^2 →
      ∃ π : Finpartition S, π.parts.card ≤ c*k + S.card/m ∧ ∀ X∈π.parts, X.card ≤ m ∧ Deltas z D X := by
  intro D k m hD hk hm hB S hSP hS
  obtain ⟨π,hπ,hparts⟩ := partition_of_row_bound P (fun x => algebraMap K F ∘ z x) B c hc hrow D k m hD hk hm hB S hSP hS
  exact ⟨π,hπ,fun X hX => ⟨(hparts X hX).1, deltas_descend F z X D (hparts X hX).2⟩⟩

end Descent
end
end Erdos1083.PolynomialPackets
