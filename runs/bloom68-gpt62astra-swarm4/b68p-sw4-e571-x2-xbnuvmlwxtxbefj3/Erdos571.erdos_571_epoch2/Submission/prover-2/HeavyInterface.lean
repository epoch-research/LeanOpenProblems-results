import Submission.PathWords
import Submission.Apex

/-! # Uniform path threshold needed for the induction and the two-apex link -/

namespace Erdos571.Routing
open Finset SimpleGraph

open Classical in
/-- Uniform threshold forcing the two-apex obstruction from many admissible paths
with rich endpoint fibers but bounded multiplicity through a pinned interior. -/
def HeavyStep {V E : Type*} (L : Apex.Pattern V E) (k : ℕ) : Prop :=
  ∀ (K z j b : ℕ), 0 < K → 0 < z → 2 ≤ j → j ≤ k+1 → 0 < b →
  ∃ M d₀ : ℕ, ∀ (n : ℕ) [Nonempty (Fin n)] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (A : Finset (Word (Fin n) j)), d₀ ≤ d → (∀ w, G.degree w ≤ K*d) →
    (∀ p ∈ A, Word.Valid G p) → n*d^j ≤ z*A.card →
    (∀ e ∈ A.image Word.ends, M ≤ (A.filter (fun p ↦ Word.ends p = e)).card) →
    (∀ e w, (A.filter (fun p ↦ Word.ends p = e ∧ Word.Through p w)).card ≤ b) →
    L.subGraph k ⊑ G

open Classical in
/-- For each positive length up to `s`, `T` stores light paths and `B` stores
admissible-heavy paths. All proper segments light ⇒ light or heavy. -/
def LightLayers {n : ℕ} (G : SimpleGraph (Fin n)) (d s z F : ℕ)
    (T B : (j : ℕ) → Finset (Word (Fin n) j)) : Prop :=
  (∀ j, 0 < j → j ≤ s → ∀ e : Fin n × Fin n, ((T j).filter (fun p ↦ Word.ends p = e)).card ≤ F) ∧
  (∀ j, 0 < j → j ≤ s → z*(B j).card ≤ n*d^j) ∧
  (∀ j, 0 < j → j ≤ s → ∀ p : Word (Fin n) j, Word.Valid G p →
    (∀ i m : ℕ, ∀ h : i+m≤j, 0 < m → m < j → Word.seg p i m h ∈ T m) → p ∈ T j ∨ p ∈ B j)

open Classical in
/-- Uniform controllable path-length thresholds up to the substituted length. -/
def HasLightLayers {V E : Type*} (L : Apex.Pattern V E) (k : ℕ) : Prop :=
  ∀ K z : ℕ, 0<K → 0<z → ∃ F d₀ : ℕ, ∀ (n : ℕ) [Nonempty (Fin n)]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ), d₀≤d →
    (L.subGraph k).Free G → (∀ w, G.degree w ≤ K*d) →
    ∃ T B, LightLayers G d (k+1) z F T B

open Classical in
/-- Path-count input for the final extremal-number estimate. -/
def CleanData {V E : Type*} (L : Apex.Pattern V E) (k : ℕ) : Prop :=
  ∀ K : ℕ, 0 < K → ∃ C F d₀ : ℕ, ∀ (n : ℕ) [Nonempty (Fin n)]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d →
    (L.subGraph k).Free G → (∀ w, d ≤ G.degree w ∧ G.degree w ≤ K*d) →
    ∃ (S : Finset (Word (Fin n) (k+3))) (T : (j : ℕ) → Finset (Word (Fin n) j)),
      n*d^(k+3) ≤ C*S.card ∧ (∀ p ∈ S, Word.Valid G p) ∧
      (∀ p ∈ S, ∀ i j : ℕ, ∀ hi : i+j≤k+3, 0<j → j≤k+1 → Word.seg p i j hi ∈ T j) ∧
      (∀ j, 0<j → j≤k+1 → ∀ e : Fin n × Fin n, ((T j).filter (fun q ↦ Word.ends q = e)).card ≤ F)

end Erdos571.Routing
