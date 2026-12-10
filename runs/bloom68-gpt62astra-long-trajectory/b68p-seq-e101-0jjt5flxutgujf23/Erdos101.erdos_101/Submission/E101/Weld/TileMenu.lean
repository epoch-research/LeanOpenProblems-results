import Submission.E101.Weld.TileLocal
import Submission.E101.Weld.TileBasis

/-! # One exceptional set for a finite menu, before the crop grows

Literal columns may have denominators. Use the finite divisor support of
each nonzero entry and nonzero basis minor. No prime support of a frame
placement in the physical crop is charged to the menu. -/
namespace E101.Weld
open Finset Function Matrix Submodule Module Filter Local
open scoped Classical
noncomputable section
variable {K Γ I : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {m e : ℕ}

structure Clean (v : Valuation K Γ) (L : Finset I) (x : I → Vec m K) : Prop where
  entries : ∀ i ∈ L, ∀ j, x i j ≠ 0 → v (x i j) = 1
  minors : ∀ b : Fin m → L, (Matrix.of fun i j => x (b j).val i).det ≠ 0 →
    v (Matrix.of fun i j => x (b j).val i).det = 1

variable {v : Valuation K Γ} {L : Finset I} {x : I → Vec m K}

theorem Clean.integral (h : Clean v L x) {i} (hi : i ∈ L) (j) : v (x i j) ≤ 1 := by
  by_cases eqn : x i j = 0
  · simp [eqn]
  · exact (h.entries i hi j eqn).le

theorem Clean.primitive (h : Clean v L x) {i} (hi : i ∈ L) (nz : x i ≠ 0) : reduce v ∘ x i ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  apply Function.ne_iff.mpr; refine ⟨j,red_ne_zero v ?_⟩
  rw [coe_liftInt v (h.integral hi j)]; exact h.entries i hi j hj

/-- Characteristic-zero breadth is sufficient. A large residual slice would
contain the reductions of a full basis from the same source sublist. -/
theorem Clean.cap (h : Clean v L x) (bound : Residue.HyperplaneCap K L x e) :
    Residue.HyperplaneCap (F v) L (fun i => reduce v ∘ x i) e := by
  intro f hf
  apply (card_filter_le_iff ..).mpr
  intro U sub big
  by_contra! every
  obtain ⟨b,hb,lin⟩ := basis_of_over_cap bound sub big
  let B : Mat m K := of fun i j => x (b j) i
  let B₀ : Mat m (O v) := B.map (liftInt v)
  have eu := (Matrix.isUnit_iff_isUnit_det B).mp (linearIndependent_cols_iff_isUnit.mp (show LinearIndependent K B.col from lin))
  have unit : v B.det = 1 := h.minors (fun i => ⟨b i,sub (hb i)⟩) eu.ne_zero
  have eqn : B₀.map (inc v) = B := Matrix.ext fun i j => coe_liftInt v (h.integral (sub (hb j)) i)
  have det : inc v B₀.det = B.det := by rw [RingHom.map_det]; exact congrArg Matrix.det eqn
  have nz : (B₀.map (red v)).det ≠ 0 := by rw [← RingHom.mapMatrix_apply,← RingHom.map_det]; apply red_ne_zero v; change v (inc v B₀.det) = 1; rw [det,unit]
  have ind := (linearIndependent_cols_iff_isUnit (A := B₀.map (red v))).mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
  have full := ind.span_eq_top_of_card_eq_finrank' (by simp)
  apply hf; apply LinearMap.ker_eq_top.mp; apply top_unique; rw [← full,span_le]
  rintro _ ⟨j,rfl⟩; exact every _ (hb j)

/-- Divisor support interface for any collection of valuations. The next
lemma discharges it at the finite places of a number field. -/
theorem menu_clean {π τ : Type*} (v : π → Valuation K Γ)
    (finite_unit : ∀ a : K, a ≠ 0 → ∀ᶠ p in cofinite, v p a = 1)
    (menu : Finset τ) (slots : τ → Finset I) (col : τ → I → Vec m K) :
    ∃ S : Finset π, ∀ p ∉ S, ∀ t ∈ menu, Clean (v p) (slots t) (col t) := by
  suffices ev : ∀ᶠ p in cofinite, ∀ t ∈ menu, Clean (v p) (slots t) (col t) by
    obtain ⟨S,hS⟩ := (eventually_cofinite.mp ev).exists_finset
    exact ⟨S, fun p hp => Classical.not_not.mp (fun h => hp ((hS p).mpr h))⟩
  apply menu.eventually_all.mpr; intro t _
  have ev (a : K) : ∀ᶠ p in cofinite, a ≠ 0 → v p a = 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · simpa [ha] using finite_unit a ha
  filter_upwards [(slots t).eventually_all.mpr (fun i _ => eventually_all.mpr (fun j => ev (col t i j))),
    eventually_all.mpr (fun b : Fin m → slots t => ev (Matrix.of fun i j => col t (b j).val i).det)]
    with p entries minors using ⟨entries,minors⟩

open IsDedekindDomain
/-- Only finite divisors of a scalar of the *ordinary* field of fractions
are used. `D = 𝓞 K` gives all nonarchimedean primes of a number field. -/
theorem cofinite_unit (D : Type*) [CommRing D] [IsDedekindDomain D] [Algebra D K] [IsFractionRing D K]
    (a : K) (ha : a ≠ 0) : ∀ᶠ p : HeightOneSpectrum D in cofinite, p.valuation K a = 1 := by
  have le (b : K) : ∀ᶠ p : HeightOneSpectrum D in cofinite, p.valuation K b ≤ 1 :=
    eventually_cofinite.mpr (by simpa only [not_le, HeightOneSpectrum.Support] using HeightOneSpectrum.Support.finite D b)
  filter_upwards [le a,le a⁻¹] with p hp hi
  have nz := ((p.valuation K).ne_zero_iff).mpr ha
  rw [map_inv₀,inv_le_one₀ (zero_lt_iff.mpr nz)] at hi
  exact le_antisymm hp hi

end
end E101.Weld
