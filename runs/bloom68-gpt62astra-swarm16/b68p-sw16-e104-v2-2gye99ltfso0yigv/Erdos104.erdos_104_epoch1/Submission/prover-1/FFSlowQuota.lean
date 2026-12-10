import Submission.FFPool

/-! Uniform quota of genuine edges containing at least one bounded-height site,
for an arbitrary fixed slow pin pool inside a one-variable function field. -/
namespace Erdos104.FFPool
open TauCeti MvPolynomial FFHeight SlowStarTally

variable {k K Ω : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [Field Ω]

/-- Both coordinates of a bounded site should be tested, even though the common split
height usually makes the second inequality redundant. -/
def bounded (k : Type*) [Field k] [Algebra k K] (H : ℕ) (s : K × K) : Prop :=
  height k s.1 ≤ H ∧ height k s.2 ≤ H

/-- A certificate on the *same* fixed field and pin pool for all finite diagrams. -/
structure PoolCertificate {L : ℕ} (σ : K →+* Ω) (pins : Fin L → K × K) (k : Type*) [Field k] [Algebra k K] where
  H : ℕ
  poly : MvPolynomial (Fin 2) Ω
  ne_zero : poly ≠ 0
  degree_le : poly.totalDegree ≤ 2*L^3
  classify (b : K × K) : height k b.2 ≤ height k b.1 →
    (∃ f : Fin 2304 ↪ Fin L, ∀ i, unitMates (pins (f i)) b) →
    bounded k H b ∨ eval ![σ b.1,σ b.2] poly = 0

/-- Certificate existence, with the exceptional cover already mapped to the
ambient field in which the original drawing can be tested. -/
theorem certificate (hK : IsFunctionField k K) {L : ℕ} (σ : K →+* Ω) (pins : Fin L → K × K)
    (hx : Function.Injective (Prod.fst ∘ pins)) (hy : Function.Injective (Prod.snd ∘ pins)) :
    Nonempty (PoolCertificate σ pins k) := by
  obtain ⟨H,p,hp,hdeg,ht⟩ := pool_cover hK pins hx hy
  refine ⟨⟨H,map σ p,?_,?_,?_⟩⟩
  · exact fun h => hp ((map_injective σ σ.injective) (h.trans (map_zero (map σ)).symm))
  · simpa only [totalDegree, support_map_of_injective _ σ.injective] using hdeg
  intro b hb hm
  rcases ht b hb hm with h|h
  · exact Or.inl ⟨h,hb.trans h⟩
  right
  have h' : σ ∘ ![b.1,b.2] = ![σ b.1,σ b.2] := by funext i; fin_cases i <;> rfl
  rw [← h',← MvPolynomial.map_eval,h,map_zero]

omit [IsAlgClosed k] [CharZero k]

variable {L : ℕ} {σ : K →+* Ω} {pins : Fin L → K × K}
variable {V E : Type*} {Vs : Finset V} {Es : Finset E} {supp : E → Finset V} {a : Fin L → V}

set_option maxRecDepth 4000 in
/-- All the neighbors of a site rich at level 2304 can be chosen *distinctly*
from the fixed palette. The field certificate can therefore classify that site. -/
theorem PoolCertificate.of_rich (c : PoolCertificate σ pins k) (pos : V → K × K) (cen : E → K × K)
    (hbar : ∀ e ∈ Es, ∀ v ∈ supp e, ((pos v).1-(cen e).1)*((pos v).2-(cen e).2) = 1)
    (hpin : ∀ i, pos (a i) = pins i) {v : V} (h : Rich Es supp a 2304 v)
    (hbal : height k (pos v).2 ≤ height k (pos v).1) :
    bounded k c.H (pos v) ∨ eval ![σ (pos v).1,σ (pos v).2] c.poly = 0 := by
  let S := neighborPins Es supp a v
  let f := S.orderEmbOfCardLe h
  apply c.classify (pos v) hbal
  refine ⟨f.toEmbedding, fun i => ?_⟩
  have hmem : f i ∈ S := Finset.orderEmbOfCardLe_mem _ _ _
  obtain ⟨_,e,he,hv,hu⟩ := mem_neighborPins.mp hmem
  refine ⟨(cen e).1,(cen e).2,?_,hbar e he v hv⟩
  rw [← hpin]; apply hbar e he _ hu

/-- Explicit slow-hit target for combining with `OneRole` and rank sampling. -/
theorem PoolCertificate.slow_hits (c : PoolCertificate σ pins k) (pos : V → K × K) (cen : E → K × K)
    (hbar : ∀ e ∈ Es, ∀ v ∈ supp e, ((pos v).1-(cen e).1)*((pos v).2-(cen e).2) = 1)
    (hpin : ∀ i, pos (a i) = pins i) (hbal : ∀ v ∈ Vs, height k (pos v).2 ≤ height k (pos v).1)
    {d n D C : ℕ} (hsub : ∀ e ∈ Es, supp e ⊆ Vs) (hsize : ∀ e ∈ Es, 2 ≤ (supp e).card ∧ (supp e).card ≤ 3)
    (hdeg : ∀ v ∈ Vs, d ≤ (incident Es supp v).card) (hmem : ∀ i, a i ∈ Vs)
    (hcap : ∀ v ∈ Vs, ∀ u ∈ Vs, v ≠ u → (commonEdges Es supp v u).card ≤ C)
    (hn : Vs.card ≤ n) (hd : n ≤ D*d) (hL : 0 < L) (hroom : 2*2304*C*D ≤ L)
    (hbad : 12*C*D^2*(hits Es supp (fun v => eval ![σ (pos v).1,σ (pos v).2] c.poly = 0)).card ≤ n^2) :
    n^2 ≤ 12*C*D^2*(hits Es supp (fun v => bounded k c.H (pos v))).card :=
  quota hsub hsize hdeg hmem hcap (fun v hv h => c.of_rich pos cen hbar hpin h (hbal v hv)) hn hd hL hroom hbad

end Erdos104.FFPool

#print axioms Erdos104.FFPool.certificate
#print axioms Erdos104.FFPool.PoolCertificate.slow_hits
