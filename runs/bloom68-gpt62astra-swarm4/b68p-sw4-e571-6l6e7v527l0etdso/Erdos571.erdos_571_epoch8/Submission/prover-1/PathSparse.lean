import Submission.PathMass

/-! Cleared paths in a light family are sparse in a host satisfying `NoDense`. -/

namespace Erdos571.PathCount

open Finset SimpleGraph

/-- Possible last vertices of paths of length `r` starting at `a`. -/
private noncomputable def reachableEnds {V : Type} [Fintype V] (G : SimpleGraph V)
    (r : ℕ) (a : V) : Finset V := open Classical in
  ((paths G r).filter (fun p ↦ p 0 = a)).image (fun p ↦ p (Fin.last r))

open scoped Classical in
/-- With the second vertex fixed at `a`, encode a path by its last vertex `b`, its first
vertex (a clear partner of `b`), and its suffix from `a` to `b`. Lightness bounds the
number of choices for that suffix. -/
private theorem card_cleared_at_second_le {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r M L : ℕ} (a : V) (Q : Finset (Tuple V (r + 1)))
    (hQ : Q ⊆ paths G (r + 1)) (hl : Light Q r L) :
    ((cleared G Q M).filter (fun p ↦ p (0 : Fin (r + 1)).succ = a)).card ≤
      (∑ b ∈ reachableEnds G r a,
        ((G.neighborFinset a).filter (fun x ↦ Clear G (r + 1) M x b)).card) * L := by
  classical
  let tail (p : Tuple V (r + 1)) := segment p 1 r (by omega)
  let X (b : V) := (G.neighborFinset a).filter (fun x ↦ Clear G (r + 1) M x b)
  let Y (b : V) := (Q.image tail).filter (fun q ↦ endpoints q = (a, b))
  have last_eq (p : Tuple V (r + 1)) : tail p (Fin.last r) = p (Fin.last (r + 1)) :=
    congrArg p (Fin.ext (Nat.add_comm 1 r))
  let code (p : Tuple V (r + 1)) : Σ _ : V, V × Tuple V r :=
    ⟨p (Fin.last (r + 1)), p 0, tail p⟩
  calc
    _ ≤ ((reachableEnds G r a).sigma (fun b ↦ (X b) ×ˢ (Y b))).card := by
      apply card_le_card_of_injOn code
      · intro p hp
        obtain ⟨hbad, ha⟩ := mem_filter.mp hp
        obtain ⟨hpQ, hclear⟩ := mem_filter.mp hbad
        have hpath := hQ hpQ
        have hs : tail p ∈ paths G r := segment_mem_paths hpath (by omega)
        have hadj : G.Adj (p 0) (p (0 : Fin (r + 1)).succ) := (mem_paths.mp hpath).1 0
        have hx : p 0 ∈ G.neighborFinset a :=
          (G.mem_neighborFinset a _).mpr (ha ▸ hadj.symm)
        apply mem_sigma.mpr
        refine ⟨mem_image.mpr ⟨tail p, mem_filter.mpr ⟨hs, ha⟩, last_eq p⟩, ?_⟩
        exact mem_product.mpr ⟨mem_filter.mpr ⟨hx, hclear⟩,
          mem_filter.mpr ⟨mem_image_of_mem _ hpQ, Prod.ext ha (last_eq p)⟩⟩
      · intro p _ q _ he
        have hx : p 0 = q 0 := congrArg (fun z : Σ _ : V, V × Tuple V r ↦ z.2.1) he
        have ht : tail p = tail q := congrArg (fun z : Σ _ : V, V × Tuple V r ↦ z.2.2) he
        funext i
        cases i using Fin.cases with
        | zero => exact hx
        | succ i => simpa only [tail, segment, Nat.one_add] using! congrFun ht i
    _ = ∑ b ∈ reachableEnds G r a, (X b).card * (Y b).card := by
      simp only [card_sigma, card_product]
    _ ≤ ∑ b ∈ reachableEnds G r a, (X b).card * L :=
      sum_le_sum fun b _ ↦ Nat.mul_le_mul_left _ (hl 1 r (by omega) le_rfl (a, b))
    _ = _ := (sum_mul _ _ _).symm

/-- After scaling by `C`, each of the thin fibres costs at most `m`, while only
fibres meeting the density threshold need the larger bound `C * m`. -/
private theorem scaled_sum_le {V : Type} (S : Finset V) (f : V → ℕ) (C m : ℕ)
    (hf : ∀ b ∈ S, f b ≤ m) :
    C * (∑ b ∈ S, f b) ≤
      S.card * m + C * (S.filter (fun b ↦ m ≤ C * f b)).card * m := by
  calc
    _ = ∑ b ∈ S, C * f b := mul_sum _ _ _
    _ ≤ ∑ b ∈ S, (m + if m ≤ C * f b then C * m else 0) := by
      refine sum_le_sum fun b hb ↦ ?_
      by_cases h : m ≤ C * f b
      · simpa only [if_pos h] using
          (Nat.mul_le_mul_left C (hf b hb)).trans (Nat.le_add_left _ m)
      · simp only [if_neg h, add_zero]
        omega
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
      ac_rfl

/-- On a light path family, the paths with cleared endpoints have arbitrarily small
mass (on the `|V| * d^j` scale) under the uniform `NoDense` exclusion. -/
theorem sparse_cleared {U : Type} {H : SimpleGraph U} {j k K : ℕ}
    (hH : NoDense H k K) (hj : 2 ≤ j) (hjk : j ≤ k) (hK : 1 ≤ K) (T L : ℕ) :
    ∃ M D0 : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), D0 ≤ d → G.maxDegree ≤ K * d → d ≤ G.minDegree → H.Free G →
      ∀ (Q : Finset (Tuple V j)), Q ⊆ paths G j → Light Q (j - 1) L →
        T * (cleared G Q M).card ≤ Fintype.card V * d^j := by
  classical
  cases j with
  | zero => omega
  | succ r =>
    let C := T * L * (K^(r + 1) + K) + K
    have hC : 1 ≤ C := hK.trans (Nat.le_add_left _ _)
    obtain ⟨M, D0, hND⟩ := hH (r + 1) hj hjk C hC
    refine ⟨M, D0, ?_⟩
    intro V _ G _ d hd hΔ hδ hfree Q hQ hl
    let second (p : Tuple V (r + 1)) := p (0 : Fin (r + 1)).succ
    have atVertex (a : V) :
        T * ((cleared G Q M).filter (fun p ↦ second p = a)).card ≤ d^(r + 1) := by
      let A := G.neighborFinset a
      let B₀ := reachableEnds G r a
      let f (b : V) := (A.filter (fun x ↦ Clear G (r + 1) M x b)).card
      let B := B₀.filter (fun b ↦ A.card ≤ C * f b)
      have hAlo : d ≤ A.card := (hδ.trans (G.minDegree_le_degree a)).trans_eq
        (G.card_neighborFinset_eq_degree a).symm
      have hAhi : A.card ≤ K * d := (G.card_neighborFinset_eq_degree a).le.trans
        ((G.degree_le_maxDegree a).trans hΔ)
      have hB₀ : B₀.card ≤ (K * d)^r := card_image_le.trans (card_start_le a hΔ)
      -- The neighbourhood and the dense fibres would witness the forbidden density.
      have hB : C * B.card ≤ d^r := by
        apply le_of_lt
        apply lt_of_not_ge
        intro hlarge
        exact hND G d hd hΔ hfree a A B (fun x hx ↦ (G.mem_neighborFinset a x).mp hx)
          (hAlo.trans (Nat.le_mul_of_pos_left _ hC)) hlarge (fun _ hb ↦ (mem_filter.mp hb).2)
      have hthin : B₀.card * A.card ≤ K^(r + 1) * d^(r + 1) := calc
        _ ≤ (K * d)^r * (K * d) := Nat.mul_le_mul hB₀ hAhi
        _ = _ := by rw [← pow_succ, mul_pow]
      have hdense : C * B.card * A.card ≤ K * d^(r + 1) := calc
        _ ≤ d^r * (K * d) := Nat.mul_le_mul hB hAhi
        _ = _ := by rw [pow_succ]; ac_rfl
      have hsum : C * (∑ b ∈ B₀, f b) ≤ (K^(r + 1) + K) * d^(r + 1) := by
        rw [add_mul (K^(r + 1)) K]
        exact (scaled_sum_le B₀ f C A.card (fun _ _ ↦ card_filter_le ..)).trans
          (Nat.add_le_add hthin hdense)
      refine (Nat.mul_le_mul_left T (card_cleared_at_second_le (M := M) G a Q hQ hl)).trans ?_
      apply Nat.le_of_mul_le_mul_left (hc := hC)
      calc
        C * (T * ((∑ b ∈ B₀, f b) * L)) = (T * L) * (C * ∑ b ∈ B₀, f b) := by ac_rfl
        _ ≤ (T * L) * ((K^(r + 1) + K) * d^(r + 1)) := Nat.mul_le_mul_left _ hsum
        _ = (T * L * (K^(r + 1) + K)) * d^(r + 1) := (Nat.mul_assoc ..).symm
        _ ≤ C * d^(r + 1) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have hpartition := card_eq_sum_card_fiberwise (s := cleared G Q M) (t := univ) (f := second)
      (fun ⦃_⦄ _ ↦ mem_univ _)
    calc
      T * (cleared G Q M).card =
          ∑ a : V, T * ((cleared G Q M).filter (fun p ↦ second p = a)).card := by
            rw [← mul_sum, ← hpartition]
      _ ≤ ∑ _a : V, d^(r + 1) := sum_le_sum fun a _ ↦ atVertex a
      _ = _ := by simp

end Erdos571.PathCount
