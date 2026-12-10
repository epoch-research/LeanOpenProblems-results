import Submission.PortGlobal
import Submission.PortLocal

/-! The multiplicity-sensitive two-scale planting lemma. -/
namespace E713.Ports
open Finset
open scoped Classical
universe u

private noncomputable def qual {V : Type*} [Fintype V] (R : V → V → Prop) (K : ℕ) :=
 (univ : Finset (V × V)).filter fun p => p.1 ≠ p.2 ∧ K ≤ cdeg R p.1 p.2

private theorem wedge_eq_qual {V : Type*} [Fintype V] (R : V → V → Prop) (K : ℕ) :
    wedgeMass R K = ∑ p ∈ qual R K, cdeg R p.1 p.2 := by
  simp only [qual, sum_filter, wedgeMass, Fintype.sum_prod_type]

private theorem mass_split {V : Type*} [Fintype V] (R : V → V → Prop) (k K : ℕ) :
    wedgeMass R k ≤ (qual R k).card * K + wedgeMass R K := by
  rw [wedge_eq_qual, wedge_eq_qual]
  have ht : ∀ p ∈ qual R k, cdeg R p.1 p.2 ≤ K + (if p ∈ qual R K then cdeg R p.1 p.2 else 0) := by
    intro p hp
    by_cases h : p ∈ qual R K
    · simp [h]
    · simp only [if_neg h, add_zero]; apply le_of_not_ge; intro hc
      exact h <| mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1, hc⟩
  refine (sum_le_sum ht).trans ?_
  simp only [sum_add_distrib, sum_const, smul_eq_mul]
  gcongr
  calc
    _ ≤ ∑ p : V × V, (if p ∈ qual R K then cdeg R p.1 p.2 else 0) := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := by simp

private theorem wedge_eq_cells {V : Type*} [Fintype V] (R : V → V → Prop) (K : ℕ) :
    wedgeMass R K = ∑ l : V, (((pointNbr R l) ×ˢ (pointNbr R l)).filter
      (fun p => p.1 ≠ p.2 ∧ K ≤ cdeg R p.1 p.2)).card := by
  rw [wedge_eq_qual]
  trans ∑ p ∈ qual R K, ∑ l ∈ joint R p.1 p.2, (1:ℕ)
  · simp [cdeg]
  rw [Finset.sum_comm' (t' := (univ : Finset V)) (s' := fun l => (((pointNbr R l) ×ˢ (pointNbr R l)).filter
    (fun p => p.1 ≠ p.2 ∧ K ≤ cdeg R p.1 p.2))) (fun p l => ?_)]
  · simp
  · simp [qual, and_assoc, and_comm]

/-- At fixed square degree cap, positive wedge mass on pairs of codegree
at least `k` forces the entire spaced layout, with distinct ordinary labels. -/
theorem plant_of_mass {Y X A E : Type*} [Fintype Y] [Fintype X] [Fintype A] [Fintype E]
    (T : Layout Y X A E) (k C B : ℕ) (hy : 2 ≤ Fintype.card Y) (hk : 0 < k)
    (hc : 0 < C) (hb : 0 < B) : ∃ N : ℕ, ∀ {V : Type u} [Fintype V]
      (R : V → V → Prop) (D : ℕ), N ≤ Fintype.card V → D^2 ≤ C * Fintype.card V →
      (∀ x, (lineNbr R x).card ≤ D ∧ (pointNbr R x).card ≤ D) → (∀ x, ¬ R x x) →
      Fintype.card V ^ 2 ≤ B * wedgeMass R k → Nonempty (Placement T k R) := by
  obtain ⟨K, N₁, hK, hloc⟩ := local_plant.{u,_,_,_,_} T k C (2*B) hy hc (by omega)
  have hK0 : 0 < K := hk.trans_le hK
  obtain ⟨N₂, hglob⟩ := global_plant.{u,_,_,_,_} T k C (2*B*K) hy hk hc (by positivity)
  refine ⟨N₁+N₂+1, fun {V} _ R D hn hD hdeg hlo hmass => ?_⟩
  let n := Fintype.card V
  have hn0 : 0 < n := by dsimp [n]; omega
  by_cases hg : n^2 ≤ 2*B*K * (qual R k).card
  · exact hglob R D (by omega) hD hdeg hlo hg
  · have hm := mass_split R k K
    have ht : n^2 ≤ (2*B) * wedgeMass R K := by
      have hs := Nat.mul_le_mul_left B hm
      change n^2 ≤ B * _ at hmass
      rw [Nat.mul_add] at hs
      nlinarith only [hs,hmass,lt_of_not_ge hg]
    rw [wedge_eq_cells, mul_sum] at ht
    let f (l : V) := (((pointNbr R l) ×ˢ (pointNbr R l)).filter
      (fun p => p.1 ≠ p.2 ∧ K ≤ cdeg R p.1 p.2)).card
    have hl : ∃ l : V, n ≤ 2*B*f l := by
      by_contra hh
      push Not at hh
      have : Nonempty V := Fintype.card_pos_iff.mp hn0
      have hs := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset V)) univ_nonempty
        (fun i _ => hh i)
      simp only [sum_const, card_univ, smul_eq_mul] at hs
      exact (not_lt_of_ge ht) (by simpa only [pow_two] using hs)
    obtain ⟨l,hl⟩ := hl
    exact hloc R D (pointNbr R l) (by omega) hD hdeg hlo (hdeg l).2 hl

end E713.Ports
