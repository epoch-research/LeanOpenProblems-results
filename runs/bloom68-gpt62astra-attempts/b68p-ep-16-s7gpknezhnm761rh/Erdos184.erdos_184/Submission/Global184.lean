import Submission.GlobalCharge184
import Submission.GlobalScale184

/-! The global reduction: payable cycles decrease a summable potential;
on a light patch, the uniform peeling hypothesis (or the bounded-order
singleton construction) pays for the pieces by retiring vertices. -/
namespace EG184
namespace Global

private theorem rule_of_peel.{u} (peel : Peel.{u}) : ∃ K : ℕ, ∀ {V : Type u} [Fintype V], PatchRule K V := by
  classical
  obtain ⟨C, t₀, _hC, hpeel⟩ := peel
  obtain ⟨L, hscale⟩ := patch_scale.{u} t₀
  let K := max (C*C) (L*L)
  refine ⟨K, ?_⟩
  intro V _ E U S W onE hs hSW hWU hcard hlight closed
  let J := induced E W
  have onJ : On J W := induced_on onE
  have allJ {x y : V} (hx : x ∈ S) (hxy : s(x,y) ∈ E) : s(x,y) ∈ J :=
    mem_induced.mpr ⟨hxy, hSW hx, closed x hx y hxy⟩
  by_cases large : L ≤ W.card
  · let d := fun x => (nb E U x).card
    obtain ⟨t, ht, hlo, hhi, hdense⟩ := hscale S W.card d large hcard hlight
    let H := S.filter fun x => t^999 ≤ d x
    have hHS : H ⊆ S := Finset.filter_subset ..
    have dJ {x : V} (hx : x ∈ S) : nb J W x = nb E U x := by
      apply Finset.Subset.antisymm (nb_sub induced_sub hWU x)
      intro y hy; have he := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨closed _ hx _ he, allJ hx he⟩
    have hdeg : ∀ x ∈ H, t^999 ≤ (nb J W x).card := by
      intro x hx; rw [dJ (hHS hx)]; exact (Finset.mem_filter.mp hx).2
    obtain ⟨D, A, hp, hAH, hWA, hlen, hcov⟩ :=
      hpeel t W H J ht hlo hhi onJ (hHS.trans hSW) hdense hdeg
    have hAS := hAH.trans hHS
    have hWpos := Finset.card_pos.mpr (hs.mono hSW)
    have hne : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hWpos.trans_le hWA))
    refine ⟨D, A, pack_sub hp induced_sub, hne, hAS.trans (hSW.trans hWU), ?_, ?_⟩
    · calc
        _ ≤ C * W.card := hlen
        _ ≤ C * (C * A.card) := Nat.mul_le_mul_left _ hWA
        _ = C*C*A.card := by rw [Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left ..)
    · exact fun x hx y hy => hcov x hx y (allJ (hAS hx) hy)
  · obtain ⟨D, hp, hfull, hlen⟩ := singletons J
    refine ⟨D, S, pack_sub hp induced_sub, hs, hSW.trans hWU, ?_, ?_⟩
    · have hWL : W.card ≤ L := Nat.le_of_not_ge large
      calc
        D.length = J.card := hlen
        _ ≤ W.card * W.card := card_on onJ
        _ ≤ L*L := Nat.mul_le_mul hWL hWL
        _ ≤ K := le_max_right ..
        _ ≤ K * S.card := Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr hs)
    · intro x hx y hy; rw [hfull]; exact allJ hx hy

end Global

/-- Uniform one-sided peeling at integral scales implies a linear partition
bound for every finite simple graph in the same universe. -/
theorem linear_of_peel.{u} (h : Peel.{u}) : ∃ K : ℕ, ∀ {V : Type u} [Fintype V] (U : Finset V) (E : Finset (Sym2 V)),
    On E U → ∃ D, Packing D E ∧ used D = E ∧ D.length ≤ K * U.card := by
  obtain ⟨K, rule⟩ := Global.rule_of_peel h
  obtain ⟨M, hM⟩ := Global.pot_bound.{u}
  refine ⟨M + K, fun {V} _ U E onE => ?_⟩
  obtain ⟨D, hp, hfull, hlen⟩ := Global.amortized K rule U E onE
  refine ⟨D, hp, hfull, ?_⟩
  exact_mod_cast (show (D.length : ℝ) ≤ (M + K : ℝ) * U.card by linarith [hM U E])

end EG184
