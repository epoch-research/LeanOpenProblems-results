import Submission.Interfaces
import Submission.PoolSize
import Submission.PoolPorts

/-! Supplies of bounded-degree inter-label edges for simultaneous connections. -/
namespace EG184
open Finset PoolProof

/-- Keep a bounded pool on all of `S`, then choose demand endpoints only among
its unmarked vertices. This leaves enough supply in every unordered label pair. -/
theorem get_supplies : ∀ h : ℕ, ∃ K : ℕ, ∀ (E : Edges) (U S : Finset ℕ) (f : ℕ → ℕ) (k : ℕ),
    K ≤ k → k^40 ≤ U.card → S ⊆ U → U.card ≤ 32*S.card → (∀ v ∈ S, f v < k^3) →
    (∀ v : ℕ, s(v,v) ∉ E) → Nonempty (Supplies E U S f k h) := by
  intro h
  refine ⟨2048*(h+1), ?_⟩
  intro E U S f k hk hku _hSU hsize hr _hloop
  let M := 8*(h+1)*U.card
  obtain ⟨F,hF,hb,hM,hmax⟩ := maximal_pool (allowed E S f) f (k^8) M
  obtain ⟨I,hI,hi,hroom,hload⟩ := choose_inputs hk hku hsize hr hF hM
  have hcap : 2*(h*U.card) ≤ M := calc
    _ = (2*h)*U.card := by ring
    _ ≤ (8*(h+1))*U.card := Nat.mul_le_mul_right _ (by omega)
  refine ⟨{
    I := I
    subS := hI
    large := hi
    P := away F I
    subE := ((away_subset F I).trans hF).trans (filter_subset _ _)
    ports := ports_away hF I
    cap := fun v => ((deg_le_inc _ v).trans (inc_mono (away_subset F I) v)).trans (hb v)
    enough := fun i j hij => enough_away hF hI hroom hmax hload hcap i j hij }⟩

end EG184
