import Submission.SlowEdgeWitness
import Submission.GroundSupport

/-! Cartesian marked support witnesses for finite lists with bounded pair multiplicity. -/

namespace Erdos104.PhysicalWitness
open Finset MvPolynomial Erdos104 Erdos104.FFEndpoint Erdos104.SlowEdgeWitness

variable {k F Ω ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [DecidableEq F] [Algebra k F] [Field Ω] [DecidableEq Ω]
    [IsAlgClosed Ω] [CharZero Ω] [Algebra k Ω]

/-- `c` bounds multiplicity, not the number of sites or marks. Only named marks carry compatibility data. -/
theorem marked_roles (hF : TauCeti.IsFunctionField k F) (σ₀ σ₁ : F →ₐ[k] Ω) (H K c : ℕ) :
    ∃ D M : ℕ, ∀ (N : ℕ) (S T : Finset (F × F)) (E : Finset ι)
      (slot : ι → Fin 3 → F × F) (j l : Fin 3),
      let pair := fun t => (slot t j, slot t l)
      S.card ≤ N → T.card ≤ N → N^2 ≤ K * E.card →
      (∀ p ∈ E.image pair, (E.filter fun t => pair t = p).card ≤ c) →
      (∀ t ∈ E, let a := slot t j; let b := slot t l; let d := (a.1-b.1)*(a.2-b.2)
        a ∈ S ∧ b ∈ T ∧ within k H a ∧ within k H b ∧ IsSquare (delta a b) ∧ σ₀ d ≠ σ₁ d) →
      ∃ s : Fin 4, ∃ f : MvPolynomial (Fin 2) Ω, f ≠ 0 ∧ f.totalDegree ≤ D ∧
        N^2 ≤ M * (E.filter fun t => eval (observed σ₀ σ₁ s (slot t j) (slot t l)) f = 0).card := by
  obtain ⟨D, M, h⟩ := bounded_witness (A := F × F) (B := F × F) hF σ₀ σ₁ H (K*c)
  refine ⟨D, M, ?_⟩
  intro N S T E slot j l pair hS hT hden hcap hgood
  have hin : E.image pair ⊆ S ×ˢ T := by
    intro p hp; obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨(hgood t ht).1, (hgood t ht).2.1⟩
  have hd : N^2 ≤ (K*c) * (E.image pair).card := by
    rw [Nat.mul_assoc]; exact hden.trans (Nat.mul_le_mul_left _ (card_le_mul_card_image E c hcap))
  obtain ⟨s, f, hf, hdeg, hits⟩ := h N S T (E.image pair) id id hS hT hin hd (by
    intro p hp; obtain ⟨t, ht, rfl⟩ := mem_image.mp hp; exact (hgood t ht).2.2)
  rw [filter_image] at hits
  exact ⟨s, f, hf, hdeg, hits.trans (Nat.mul_le_mul_left _ card_image_le)⟩

omit [DecidableEq F] [DecidableEq Ω] [CharZero k] [CharZero Ω] [IsAlgClosed k] [IsAlgClosed Ω] in
/-- Old/new observed split coordinates commute with a further snapshot embedding. -/
lemma observed_comp {T : Type*} [Field T] [Algebra k T] (φ : Ω →ₐ[k] T) (σ₀ σ₁ : F →ₐ[k] Ω)
    (s : Fin 4) (a b : F × F) :
    observed (φ.comp σ₀) (φ.comp σ₁) s a b = φ ∘ observed σ₀ σ₁ s a b := by
  funext i; fin_cases s <;> fin_cases i <;> rfl

omit [IsAlgClosed Ω] [DecidableEq Ω] in
/-- The root target `Ω` and the Cartesian ground field `R` need not be algebraically
closed. The Cartesian chart is verified only for the designated observations on retained
marks. The denominator and the roots of the discriminant are never required over `R`. -/
theorem physical_mark_witness {R : Type*} [Field R] [DecidableEq R]
    (hF : TauCeti.IsFunctionField k F) (σ₀ σ₁ : F →ₐ[k] Ω)
    (φ : R →+* Ω) (u : Ω) (hu : u ≠ 0) (H K c : ℕ) :
    ∃ D M : ℕ, ∀ (N : ℕ) (S T : Finset (F × F)) (E : Finset ι)
        (slot : ι → Fin 3 → F × F) (j l : Fin 3) (physical : Fin 4 → ι → R × R),
      let pair := fun t => (slot t j, slot t l)
      S.card ≤ N → T.card ≤ N → N^2 ≤ K * E.card →
      (∀ p ∈ E.image pair, (E.filter fun t => pair t = p).card ≤ c) →
      (∀ t ∈ E, let a := slot t j; let b := slot t l; let d := (a.1-b.1)*(a.2-b.2)
        a ∈ S ∧ b ∈ T ∧ within k H a ∧ within k H b ∧ IsSquare (delta a b) ∧ σ₀ d ≠ σ₁ d) →
      (∀ t ∈ E, ∀ s : Fin 4, let p := physical s t; observed σ₀ σ₁ s (slot t j) (slot t l) =
        ![φ p.1 + u*φ p.2, φ p.1 - u*φ p.2]) →
      ∃ s : Fin 4, ∃ f : MvPolynomial (Fin 2) R, f ≠ 0 ∧ f.totalDegree ≤ D ∧
        N^2 ≤ M * (E.filter fun t => let p := physical s t; eval ![p.1,p.2] f = 0).card := by
  classical
  let e := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  obtain ⟨D,M,hm⟩ := marked_roles (ι := ι) hF (e.comp σ₀) (e.comp σ₁) H K c
  refine ⟨D,M,?_⟩
  intro N S T E slot j l phys pair hS hT hden hcap hgood hobs
  obtain ⟨s,f,hf,hdeg,hh⟩ := hm N S T E slot j l hS hT hden hcap (fun t ht => by
    obtain ⟨a,b,ha,hb,hs,hneq⟩ := hgood t ht
    exact ⟨a,b,ha,hb,hs, fun h => hneq (e.injective h)⟩)
  let ρ := e.toRingHom.comp φ
  obtain ⟨F,hF',hdeg',H0⟩ := GroundSupport.restrict_split ρ (e u) (by simpa using hu) (by norm_num) f hf
  refine ⟨s,F,hF',hdeg'.trans hdeg,hh.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro t ht
  obtain ⟨hm,hh'⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨hm,H0 _ _ ?_⟩
  rw [observed_comp, hobs t hm s] at hh'
  have heq : e ∘ ![φ (phys s t).1 + u * φ (phys s t).2, φ (phys s t).1 - u * φ (phys s t).2] =
      ![ρ (phys s t).1 + e u * ρ (phys s t).2, ρ (phys s t).1 - e u * ρ (phys s t).2] := by
    funext i; fin_cases i <;> simp [ρ]
  rwa [← heq]

end Erdos104.PhysicalWitness
