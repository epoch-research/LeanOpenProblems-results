import Submission.PathBase

/-! Greedy counting of ordered simple paths, before imposing any segment bounds. -/
namespace Ex571.Sieve
open Finset

variable {V : Type} [Fintype V] [Inhabited V]

open Classical in
/-- At each of the first `s` steps, at most `s` neighbors are forbidden by simplicity. -/
private theorem grow_paths (G : SimpleGraph V) (d s : ℕ) (deg : ∀ x, d ≤ G.degree x)
    (t : ℕ) (ht : t ≤ s) : ∃ A : Finset (List V), Paths G t A ∧
      Fintype.card V * (d-s)^t ≤ A.card := by
  classical
  induction t with
  | zero =>
    refine ⟨univ.image (fun x : V => [x]), ?_, ?_⟩
    · intro p hp
      obtain ⟨v, _, rfl⟩ := mem_image.mp hp
      exact ⟨rfl, by simp, List.isChain_singleton v⟩
    · simp [card_image_of_injective _ List.singleton_injective]
  | succ t ih =>
    obtain ⟨A, paths, large⟩ := ih (by omega)
    let fresh (p : List V) := G.neighborFinset (p.headD default) \ p.toFinset
    let next (p : List V) := (fresh p).image (· :: p)
    refine ⟨A.biUnion next, ?_, ?_⟩
    · intro q hq
      obtain ⟨p, hp, hext⟩ := mem_biUnion.mp hq
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hext
      obtain ⟨hadj, hnew⟩ := mem_sdiff.mp hx
      obtain ⟨hlen, hnd, hc⟩ := paths p hp
      refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨by simpa using hnew, hnd⟩, ?_⟩
      cases p with
      | nil => exact List.isChain_singleton x
      | cons v l => exact List.isChain_cons_cons.mpr ⟨((G.mem_neighborFinset v x).mp hadj).symm, hc⟩
    · have choices (p : List V) (hp : p ∈ A) : d-s ≤ (next p).card := by
        have hlen := (paths p hp).1
        have hc := p.toFinset_card_le
        have hd : d ≤ (G.neighborFinset (p.headD default)).card := deg _
        calc
          d-s ≤ (G.neighborFinset (p.headD default)).card - p.toFinset.card := by omega
          _ ≤ (fresh p).card := le_card_sdiff ..
          _ = (next p).card := (card_image_of_injective _ (fun _ _ e => (List.cons.inj e).1)).symm
      have disj : (A : Set (List V)).PairwiseDisjoint next := by
        intro p _ q _ hpq
        apply disjoint_left.mpr
        intro l hl hl'
        obtain ⟨x, _, rfl⟩ := mem_image.mp hl
        obtain ⟨y, _, he⟩ := mem_image.mp hl'
        exact hpq (List.cons.inj he).2.symm
      calc
        Fintype.card V * (d-s)^(t+1) = (Fintype.card V * (d-s)^t) * (d-s) := by
          rw [pow_succ, mul_assoc]
        _ ≤ A.card * (d-s) := Nat.mul_le_mul_right _ large
        _ = ∑ _p ∈ A, (d-s) := by simp
        _ ≤ ∑ p ∈ A, (next p).card := sum_le_sum choices
        _ = (A.biUnion next).card := (card_biUnion disj).symm

open Classical in
/-- With `d ≥ 2*s`, the initial density denominator for length `s` can be `2^s`. -/
theorem greedy_paths (G : SimpleGraph V) (d s : ℕ) (hd : 2*s ≤ d) (deg : ∀ x, d ≤ G.degree x) :
    ∃ A : Finset (List V), Paths G s A ∧ Fintype.card V * d^s ≤ 2^s * A.card := by
  obtain ⟨A, paths, large⟩ := grow_paths G d s deg s le_rfl
  refine ⟨A, paths, ?_⟩
  calc
    Fintype.card V * d^s ≤ Fintype.card V * (2*(d-s))^s := by gcongr; omega
    _ = 2^s * (Fintype.card V * (d-s)^s) := by rw [mul_pow]; ac_rfl
    _ ≤ 2^s * A.card := Nat.mul_le_mul_left _ large

end Ex571.Sieve
