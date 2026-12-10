import Submission.R970.GraphEuler5
import Submission.R970.FundamentalBags10

/-! Optional integration client for f299 (not an import of `GraphEuler5`). One
fundamental-lemma exponent, uniform f185 margin, and exactly the aggregate
forced-count discrepancies on squarefree moduli required by `transfer_marked`. -/
namespace Erdos970.GraphEuler5.F299
open Finset Filter

example (b : ℕ) (S : Finset ℕ) : V' b S = FundamentalUnits.euler (den b) S := rfl
example (S : Finset ℕ) : V S = Fundamental.euler S := rfl
example {a m : ℤ} {b : ℕ} {r : Phase} {I E : Finset ℕ}
    (h₂ : TwoOK a b m r) (hI : ∀ p ∈ I, p.Prime) (hE : ∀ p ∈ E, p.Prime)
    (hu : ∀ p ∈ E, Unaligned a b r p) :
    FundamentalUnits.Admissible (active a b m r I ∪ remaining b m E) (den b) :=
  active_remaining_admissible h₂ hI hE hu

noncomputable abbrev level (Q : ℝ) (J : ℕ) : ℕ := ⌊Q^(2/5 : ℝ)⌋₊ ^ J

/-- Conditional weighted lower at the *actual* graph sieve sets. Choose `J`
before the height exponent `J₀`, then take the threshold in `Q`; thus there is
no circularity even if the height exponent depends on the chosen level. -/
theorem exists_level_transfer {ι : Type*} :
    ∃ J : ℕ, ∀ J₀ : ℕ, ∀ᶠ Q : ℝ in atTop, ∀ {a m : ℤ} {b : ℕ} {r : Phase} {I E : Finset ℕ},
      0 < b → m ≠ 0 → a.natAbs.Coprime b → TwoOK a b m r → (bm b m : ℝ) ≤ Q^(2*J₀+2) →
      (∀ p ∈ I, p.Prime ∧ (p : ℝ) ≤ (2*Q)^(1/3 : ℝ)) →
      (∀ p ∈ E, p.Prime ∧ InMarkWindow Q p ∧ Unaligned a b r p) → tau185/3 ≤ mass E →
      ∀ {A : Finset ι} {w : ι → ℝ} {hit : ι → Finset ℕ} {X err : ℝ},
      (∀ i ∈ A, 0 ≤ w i) → 0 ≤ X → 0 ≤ err →
      (∀ d, Squarefree d → d.primeFactors ⊆ active a b m r I ∪ remaining b m E → d ≤ level Q J →
        |Fundamental.forced A w hit d - X * FundamentalUnits.model (den b) d| ≤ err) →
      X * ((1/1000 : ℝ) * Fundamental.euler (unaligned a b r I)) - 2 * (level Q J : ℝ) * err ≤
        Fundamental.weighted A w hit (Fundamental.marked (active a b m r I) (remaining b m E)) := by
  obtain ⟨J, hJ⟩ := FundamentalUnits.fundamental (1/1000) (by norm_num)
  refine ⟨J, fun J₀ => ?_⟩
  filter_upwards [eventually_f185_margin J₀, eventually_ge_atTop (256 : ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (2/5 : ℝ))).eventually_ge_atTop 2] with Q hmargin hQ hz
  intro a m b r I E hb hm ha h₂ hsize hI hE hmE A w hit X err hw hX herr he
  let F := active a b m r I
  let G := remaining b m E
  let z := ⌊Q^(2/5 : ℝ)⌋₊
  have hz' : 2 ≤ z := Nat.le_floor (by exact_mod_cast hz)
  have hp : ∀ p ∈ F ∪ G, p.Prime ∧ p ≤ z := by
    intro p hp; rcases mem_union.mp hp with hi | hg
    · obtain ⟨hpr, hz⟩ := hI p (mem_active.mp hi).1
      exact ⟨hpr, Nat.le_floor (hz.trans ((inner_le_mark_cutoff hQ).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))))⟩
    · obtain ⟨hpr, hw, _⟩ := hE p (mem_remaining.mp hg).1
      exact ⟨hpr, Nat.le_floor hw.2⟩
  have hd : FundamentalUnits.Admissible (F ∪ G) (den b) := active_remaining_admissible h₂
    (fun p hp => (hI p hp).1) (fun p hp => (hE p hp).1) (fun p hp => (hE p hp).2.2)
  obtain ⟨B⟩ := hJ z hz' F (fun p hp' => hp p (mem_union_left _ hp')) (den b)
    (fun p hp' => hd p (mem_union_left _ hp'))
  obtain ⟨U⟩ := hJ z hz' (F ∪ G) hp (den b) hd
  have hg := hmargin hb hm ha h₂ hsize hI hE hmE
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hg hX) _).trans (B.transfer_marked U hw hX herr he)

end Erdos970.GraphEuler5.F299
