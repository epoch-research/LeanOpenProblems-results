import Submission.LightAPI

/-! # A lower bound on the number of simple ordered paths from minimum degree -/
namespace E571
open Finset
variable {V : Type*}

private lemma sp_snoc {j : ℕ} {G : SimpleGraph V} {p : PFrame V j} {x : V} (h : IsSP G p)
    (hnew : ∀ i, p i ≠ x) (hadj : G.Adj (p (Fin.last j)) x) :
    IsSP G (k := j+1) (Fin.snoc p x) := by
  constructor
  · intro a b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp [hnew, fun i => (hnew i).symm, h.1.eq_iff]
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [Fin.succ_last] using hadj
    | cast i => simpa [← Fin.castSucc_succ] using h.2 i

open Classical in
private noncomputable def allSP [Fintype V] (G : SimpleGraph V) (r : ℕ) :=
  (univ : Finset (PFrame V r)).filter (IsSP G)

private theorem allSP_lower [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r d : ℕ) (h : ∀ v, d+r ≤ G.degree v) : Fintype.card V * d^r ≤ (allSP G r).card := by
  classical
  induction r with
  | zero =>
    rw [pow_zero, Nat.mul_one, ← card_univ (α := V)]
    refine card_le_card_of_injOn (fun x (_ : Fin 1) => x) ?_ ?_
    · intro x _
      apply mem_filter.mpr
      exact ⟨mem_univ _, fun i j _ => Fin.ext (by omega), fun i => Fin.elim0 i⟩
    · intro x _ y _ h
      exact congrFun h 0
  | succ r ih =>
    specialize ih (fun v => (by omega : d+r ≤ d+(r+1)).trans (h v))
    let S (p : PFrame V r) := G.neighborFinset (p (Fin.last r)) \ (univ.image p)
    have hs (p : PFrame V r) : d ≤ (S p).card := by
      have hm := card_le_card_sdiff_add_card (s := G.neighborFinset (p (Fin.last r))) (t := univ.image p)
      have hi := card_image_le (s := univ) (f := p)
      rw [card_univ, Fintype.card_fin] at hi
      rw [G.card_neighborFinset_eq_degree] at hm
      specialize h (p (Fin.last r))
      dsimp [S]
      omega
    calc _ = Fintype.card V * d^r * d := by rw [pow_succ]; ac_rfl
      _ ≤ (allSP G r).card * d := by gcongr
      _ = ∑ _ ∈ allSP G r, d := by simp
      _ ≤ ∑ p ∈ allSP G r, (S p).card := sum_le_sum fun p _ => hs p
      _ = ((allSP G r).sigma S).card := (card_sigma ..).symm
      _ ≤ (allSP G (r+1)).card := by
        apply card_le_card_of_injOn (fun u : (p : PFrame V r) × V => (Fin.snoc u.1 u.2 : PFrame V (r+1)))
        · intro ⟨p,x⟩ hx
          obtain ⟨hp,hx⟩ := mem_sigma.mp hx
          obtain ⟨hn,hz⟩ := mem_sdiff.mp hx
          apply mem_filter.mpr
          exact ⟨mem_univ _, sp_snoc (mem_filter.mp hp).2 (fun i hi => hz (mem_image.mpr ⟨i, mem_univ _,hi⟩)) ((G.mem_neighborFinset _ _).mp hn)⟩
        · intro ⟨p,x⟩ _ ⟨q,y⟩ _ h
          rcases Fin.snoc_inj.mp h with ⟨rfl,rfl⟩
          rfl

open Classical in
/-- Ordered simple paths in a finite graph with minimum degree at least `δ`. -/
theorem SPlower [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r δ : ℕ)
    (hδ : 2 * (r+1) ≤ δ) (h : ∀v, δ ≤ G.degree v) :
    Fintype.card V * δ^r ≤ 2^r * ((univ : Finset (PFrame V r)).filter (IsSP G)).card := by
  have h' := allSP_lower G r (δ-r) (fun v => (by omega : δ-r+r ≤ δ).trans (h v))
  change _ ≤ 2^r * (allSP G r).card
  calc Fintype.card V * δ^r ≤ Fintype.card V * (2 * (δ-r))^r := by gcongr; omega
    _ = 2^r * (Fintype.card V * (δ-r)^r) := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h'

end E571
