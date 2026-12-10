import Submission.Proof.FundedKeys18
/-! The dictionary only needs rarity at actually realized heavy parents. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Brun18.DelMeso.Keys.Run
open Finset Filter Erdos970
noncomputable section
variable {ι κ : Type*}
theorem used_dictionary {a g K : ℕ} (a0 : 0 < a) (a1 : a + 1 < 16) (g0 : 0 < g)
    (k0 : 0 < K) (A : ℕ) {E : ℕ → ℕ} (expense : ShelfFiscal17.Small E) :
    ShelfFiscal17.Small (ShelfFiscal17.envelope a A E) ∧
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, H ≤ N^K → N ≤ H^K →
      ∀ (x : Run) (d : Scheme ι κ) (L : ℕ), x.Admissible N L → 0 < x.g →
      (∀ s ∈ d.bands, ∃ j ∈ ShelfFiscal17.band a H, d.probes s = Meso17.shell j) →
      (∀ s ∈ d.bands, ∀ k ∈ d.tests, 0 < d.period s k) →
      1 ≤ ((ShelfFiscal17.gridW g H ^ A : ℕ) : ℝ) * x.θ →
      let Q := fun s ↦ (d.probes s).sup id
      let G := ShelfFiscal17.envelope a A E H
      (∀ s ∈ d.bands, ∀ k ∈ d.tests, ∀ y ∈ x.active d s k,
        ∀ q ∈ d.probes s, (catalog (d.test s k q) (d.period s k) q (x.sig d s k y)).card *
          ShelfFiscal17.gridW g H ^ (2*A+8) ≤ q) →
      ∃ C : CloudBook.Catalog ι κ Key,
        (∀ s k, C.keys s k = menu (d.period s k) (Q s * (L+1))) ∧
        (∀ s k v y, C.group s k v y ↔ x.sig d s k y = v) ∧
        C.Covers (x.book d) x.A x.g x.S x.E (rep x.b) x.θ ∧
        ∀ s ∈ d.bands, ∀ k ∈ d.tests, ∀ v ∈ C.keys s k,
          (C.F s k v).card ≤ G^3 ∧
          (∀ f ∈ C.F s k v, 0 < f.1 ∧ f.1 ≤ 4*G^8 ∧ f.2.natAbs ≤ 8*N*G^8) ∧
          C.X s k v ⊆ Icc 1 N ∧ (E H)^2 * (C.X s k v).card ≤ N := by
  obtain ⟨hsmall, hevent⟩ := funded_receipts (ι := ι) (κ := κ) a0 a1 g0 k0 A expense
  refine ⟨hsmall, ?_⟩
  filter_upwards [hevent] with H receipts
  intro N hHN hNH x d L hx hg hscope hp hθ Q G hsize
  apply x.dictionary d Q hx hg hp
  · intro s hs q hq
    obtain ⟨j, _, hj⟩ := hscope s hs
    exact ⟨(Meso17.shell_info (hj ▸ hq)).1.pos, le_sup (f := id) hq⟩
  · intro s hs k hk v hv
    obtain ⟨j, hj, heq⟩ := hscope s hs
    have hpos : 0 < ShelfFiscal17.gridW g H ^ A := by
      by_contra! hz
      norm_num [Nat.eq_zero_of_le_zero hz] at hθ
    by_cases hne : (x.graph d s k v).Nonempty
    · obtain ⟨z,hz⟩ := hne
      obtain ⟨y,hy,hsig,_⟩ := (x.graph_iff ..).1 hz
      apply receipts j hj N hHN hNH _ hpos le_rfl x d s k v L heq hx hθ
      simpa only [←hsig] using hsize s hs k hk y hy
    · have hd := not_nonempty_iff_eq_empty.mp hne
      exact ⟨{ F := ∅, X := ∅, count := by simp, bounded := by simp,
               x_range := by simp, price := by simp, geom := by simp [hd] }⟩

end
end Brun18.DelMeso.Keys.Run
#print axioms Brun18.DelMeso.Keys.Run.used_dictionary
