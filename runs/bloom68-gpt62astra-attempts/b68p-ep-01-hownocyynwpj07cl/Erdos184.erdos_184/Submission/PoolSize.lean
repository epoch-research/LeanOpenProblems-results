import Submission.PoolEdges
import Submission.PoolRound

/-! Select demand endpoints among unmarked vertices. The discard for saturation
and the additive loss in simultaneous rounding are small relative to `u`. -/
namespace EG184.PoolProof
open Finset

private lemma marked_small {k h u d : ℕ} (hk : 1024*(h+1) ≤ k)
    (hd : d*k^8 ≤ 2*(k^6*(8*(h+1)*u))) : 64*d ≤ u := by
  have hk0 : 0 < k := by omega
  have hc : 1024*(h+1) ≤ k^2 := hk.trans (by
    simpa using Nat.pow_le_pow_right hk0 (by decide : 1 ≤ 2))
  apply Nat.le_of_mul_le_mul_right (c := k^8) _ (pow_pos hk0 _)
  calc
    (64*d)*k^8 = 64*(d*k^8) := by ring
    _ ≤ 64*(2*(k^6*(8*(h+1)*u))) := Nat.mul_le_mul_left _ hd
    _ = (1024*(h+1)) * k^6 * u := by ring
    _ ≤ k^2 * k^6 * u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = u*k^8 := by ring

private lemma rounding_cost {u k q : ℕ} (hk : 2048 ≤ k) (hku : k^40 ≤ u)
    (hq : q ≤ k^6) : 1024*(q+1) ≤ u := by
  have hk0 : 0 < k := by omega
  have hpos : 0 < k^6 := pow_pos hk0 _
  calc
    1024*(q+1) ≤ 2048*k^6 := by omega
    _ ≤ k*k^6 := Nat.mul_le_mul_right _ hk
    _ = k^7 := by ring
    _ ≤ k^40 := Nat.pow_le_pow_right hk0 (by decide)
    _ ≤ u := hku

/-- Rounding on the unmarked vertices only. The loads count incidences with
*all* pool edges, including edges ending at a marked vertex. -/
theorem choose_inputs {k h u : ℕ} {E F S f} (hk : 2048*(h+1) ≤ k) (hku : k^40 ≤ u)
    (hsize : u ≤ 32*S.card) (hr : ∀ v ∈ S, f v < k^3) (hF : F ⊆ allowed E S f)
    (hM : ∀ p, (fiber f F p).card ≤ 8*(h+1)*u) :
    ∃ I ⊆ S, u ≤ 1024*I.card ∧ (∀ v ∈ I, inc F v < k^8) ∧
      ∀ p, 4 * (∑ v ∈ I, inc (fiber f F p) v) ≤ (fiber f F p).card := by
  classical
  let J := keys (k^3)
  let B := marked S F (k^8)
  let T := S \ B
  have hin : ∀ e ∈ F, e.map f ∈ J := fun _ he => in_keys hF hr he
  have hJ : J.card ≤ k^6 := (card_keys (k^3)).trans_eq (by ring)
  have htotal := (card_pool_le hin hM).trans (Nat.mul_le_mul_right _ hJ)
  have hB : 64*B.card ≤ u := marked_small (by omega : 1024*(h+1) ≤ k)
    ((marked_cost S F (k^8)).trans (Nat.mul_le_mul_left 2 htotal))
  have hT : T.card + B.card = S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  obtain ⟨I,hIT,hi,hloads⟩ := select_loads T (fun v (p : J) => inc (fiber f F p.val) v)
  rw [Fintype.card_coe] at hi
  have hcost := rounding_cost (by omega : 2048 ≤ k) hku hJ
  refine ⟨I, hIT.trans sdiff_subset, by omega, ?_, ?_⟩
  · intro v hv
    obtain ⟨hS,hn⟩ := mem_sdiff.mp (hIT hv)
    exact lt_of_not_ge (fun hb => hn (mem_filter.mpr ⟨hS,hb⟩))
  · intro p
    by_cases hp : p ∈ J
    · have h₁ := hloads ⟨p,hp⟩
      have h₂ := sum_inc_le T (fiber f F p)
      change 8 * (∑ v ∈ I, inc (fiber f F p) v) ≤ ∑ v ∈ T, inc (fiber f F p) v at h₁
      omega
    · have hempty : fiber f F p = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨heF,hl⟩ := mem_filter.mp he
        exact hp (hl ▸ hin e heF)
      simp [hempty, inc, incident]

end EG184.PoolProof
