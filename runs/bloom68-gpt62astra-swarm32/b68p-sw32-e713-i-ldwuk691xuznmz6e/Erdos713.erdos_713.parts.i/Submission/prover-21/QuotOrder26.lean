import Submission.Q25Table
import Submission.ClanLiftBridge29
import Submission.WPattern
import Submission.Endpoint26

/-! Uniform order conclusion for quotients from a near-full graph table order conclusion. -/
open Finset Function Filter
open scoped Classical
namespace Erdos713.Endpoint

/-- Group size evidence on the padded table side `d`. -/
def SmallGroup (d : ℕ) : Prop :=
  ∃ b j : ℕ, 100*b ≤ d ∧ d-b ≤ 2^j ∧ 2^j*(d-2*b) ≤ d^2

/-- Absolute hole tolerance for the local table must precede the fixed pattern multiplicity.
Only the minimum side length can depend on `m`. -/
abbrev LargeTableRule := ∃ γ : ℝ, 0 < γ ∧ ∀ m : ℕ, ∃ d₀ : ℕ,
  ∀ {A : Type} [Fintype A] [Nonempty A] (S : A → A → Prop) {d : ℕ} (o : A) (f : AlmostLatin.Triple A),
    (∀ i, (AlmostLatin.coords S o (AlmostLatin.vec f i)).card ≤ d) →
    d₀ ≤ d → (1-γ)*(d:ℝ)^2 ≤ (AlmostLatin.table S o f).card →
    ¬ ClanLift.Hosted (@WPattern.Inc m) S → SmallGroup d

/-- Uniform quotient order rule ready to use with the finite clan-extraction result. -/
abbrev QuotOrderRule := ∃ η : ℝ, 0<η ∧ ∀ m : ℕ, ∃ N₀ : ℕ,
  ∀ {A : Type} [Fintype A] (Q : A → A → Prop) (N : ℕ), Fintype.card A = N → N₀ ≤ N → 0<N →
    (1-η)*N*Real.sqrt N ≤ QuotTail.edgeMass Q univ univ →
    (QuotTail.tailMass Q 1:ℝ) ≤ η*N^2 → (QuotTail.tailMass (swap Q) 1:ℝ) ≤ η*N^2 →
    ¬ ClanLift.Hosted (@WPattern.Inc m) Q →
    ∃ d : ℕ, (95/100:ℝ)*Real.sqrt N ≤ d ∧ (d:ℝ) ≤ (105/100:ℝ)*Real.sqrt N ∧ SmallGroup d

private lemma hosted_mono {A : Type*} {S Q : A→A→Prop} {m : ℕ} (h : ∀x y, S x y → Q x y) :
    ClanLift.Hosted (@WPattern.Inc m) S → ClanLift.Hosted (@WPattern.Inc m) Q := by
  rintro ⟨p,l,h⟩; exact ⟨p,l,fun i j hi => ‹∀x y, S x y → Q x y› _ _ (h _ _ hi)⟩

theorem quotient_order_of_large_table (ht : LargeTableRule) : QuotOrderRule := by
  classical
  obtain ⟨γ,hγ,ht⟩ := ht
  let κ : ℝ := min (1/100) (γ/20)
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hsmall : κ ≤ 1/100 := min_le_left ..
  have hρκ : 18*κ ≤ γ := by have := min_le_right (1/100:ℝ) (γ/20); dsimp [κ]; linarith
  let η := QuotTrim.tol κ
  have hη : 0 < η := by dsimp [η,QuotTrim.tol]; positivity
  refine ⟨η,hη,fun m => ?_⟩
  obtain ⟨d0,hd0⟩ := ht m
  let b : ℝ := max (d0:ℝ) (2/η)
  use ⌈b^2⌉₊
  intro A inst Q N hA hlarge hN he hm hm' hno
  haveI : Nonempty A := Fintype.card_pos_iff.mp (hA ▸ hN)
  have hq : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hb : b ≤ Real.sqrt N := by
    apply (Real.le_sqrt (by dsimp [b]; positivity) (Nat.cast_nonneg N)).2
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hlarge)
  obtain ⟨S,d,o,f,hS,hqd,hdq,hcoords,htab⟩ := QuotTrim.large_graph_table hκ (by linarith)
    hA hA hq (Real.sq_sqrt (Nat.cast_nonneg N)) ((le_max_right _ _).trans hb) he hm hm'
  refine ⟨d,by linarith,?_,?_⟩
  · exact hdq.trans (mul_le_mul_of_nonneg_right (by linarith) hq.le)
  · refine hd0 S o f hcoords (by exact_mod_cast (((le_max_left _ _).trans hb).trans hqd)) ?_
      (hno ∘ hosted_mono hS)
    exact (mul_le_mul_of_nonneg_right (by linarith : 1-γ ≤ 1-18*κ) (sq_nonneg _)).trans htab

end Erdos713.Endpoint
