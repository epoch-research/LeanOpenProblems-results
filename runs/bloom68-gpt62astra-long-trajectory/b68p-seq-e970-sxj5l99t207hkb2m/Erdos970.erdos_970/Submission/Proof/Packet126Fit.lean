import Submission.Proof.Packet126Catalogue
import Submission.Proof.LinePack125Banks

/-! # From one fixed high group to one common, short catalogue of weak lists

`weak_catalogue` is the finite interface. Data that may vary with the owner
are an installed index table and a bounded grid label. Only the selected
name/digit pairs and label are transmitted. The collision and erasure
hypotheses are explicit numerical inequalities; there are no probabilistic
or rational-frequency-count hypotheses. No PNT is needed by the theorem.
-/
namespace Erdos970.Research.Packet126
open Finset LinePack125
open scoped BigOperators
noncomputable section

theorem Slots.exists_honest_fit {r k d G V m S j Y Qhi : ℕ} (A : Slots r)
    (bound : ∀ i x, A.name i x < V) (cap : ∀ i, k ≤ A.len i) (lo : ∀ i, d ≤ A.len i)
    (hk : 0 < k) (hd : 0 < d) {B : Bank} {W : ℚ} (win : Window B Y W) (upper : ∀ q ∈ B.Q, q ≤ Qhi)
    (h : ℤ) (hh : ∀ q ∈ B.Q, (h : ZMod q) ≠ 0) (C : Rule r G V)
    (hc : ∀ b q, q ∈ B.Q → ∀ u, ‖C b q u‖ ≤ 1) (g : Glyph) (p : ℕ) (b : Fin G) (w : ℕ → Fin V)
    {δ : ℚ} (hδ : 0 < δ) (collision : (r*k : ℝ)^2/d ≤ δ)
    (eraseCost : momentBudget r k j Y (V^r) Qhi W ≤ (δ : ℝ) * ((S+1 : ℕ) * (δ : ℝ)^(2*j)))
    (high : 4 * (δ : ℝ) ≤ ∑ q ∈ B.Q, (B.weight q : ℝ) *
      ‖𝔼 y, A.integrand bound C m h b w (fun q => g q p) q y‖) :
    ∃ x : A.Seed, let R := A.encode bound cap b w x
      R ∈ catalogue r k G V ∧ Fits B g (R.menu C m h S δ) δ p := by
  classical
  have dt : 0 < (δ : ℝ) := by exact_mod_cast hδ
  let f := A.integrand bound C m h b w (fun q => g q p)
  have hf (q) (hq : q ∈ B.Q) (x) : ‖f q x‖ ≤ 1 := by
    unfold f integrand; rw [norm_mul]
    exact mul_le_one₀ (masked_bound _ _ (hc _ q hq _)) (norm_nonneg _) (norm_phase_le ..)
  obtain ⟨x, sep, score⟩ := A.select cap hk hd lo B f hf (ρ := 3*(δ : ℝ)) (by positivity)
    (show _ ≤ _ from (by linarith : 3*(δ : ℝ) + (r*k : ℝ)^2/d ≤ 4*δ).trans high)
  let R := A.encode bound cap b w x
  have hR : R ∈ catalogue r k G V := mem_filter.mpr ⟨mem_univ _,sep⟩
  refine ⟨x,hR,?_⟩
  apply fits_of_score B g p (R.score C m h) S dt.le _
  · have he := R.erased_le (S := S) (m := m) (j := j) hR C win upper hk dt hh hc
    have cost : (0 : ℝ) < (S+1 : ℕ) * (δ : ℝ)^(2*j) := by positivity
    have er := he.trans ((div_le_iff₀ cost).mpr eraseCost)
    dsimp only [f] at score
    simp_rw [A.honest_score] at score
    change 3*(δ : ℝ) ≤ ∑ q ∈ B.Q, (B.weight q : ℝ) * R.score C m h q (g q p) at score
    linarith
  · exact fun q hq => trial_le_one hk (fun t => masked_bound _ _ (hc _ q hq (R.row t))) _

/-- Public family-level theorem: `catalogue` / `Record.menu` are the *same*
for every owner of `H`. Pair with `Record.compatible` for the (13) pullback. -/
theorem weak_catalogue {r k d G V m S j Y Qhi : ℕ} (A : Slots r)
    (bound : ∀ i x, A.name i x < V) (cap : ∀ i, k ≤ A.len i) (lo : ∀ i, d ≤ A.len i)
    (hk : 0 < k) (hd : 0 < d) {B : Bank} {W : ℚ} (win : Window B Y W) (upper : ∀ q ∈ B.Q, q ≤ Qhi)
    (h : ℤ) (hh : ∀ q ∈ B.Q, (h : ZMod q) ≠ 0) (C : Rule r G V)
    (hc : ∀ b q, q ∈ B.Q → ∀ u, ‖C b q u‖ ≤ 1) (H : Finset ℕ) (g : Glyph)
    (grid : ℕ → Fin G) (w : ℕ → ℕ → Fin V) {δ : ℚ} (hδ : 0 < δ) (collision : (r*k : ℝ)^2/d ≤ δ)
    (eraseCost : momentBudget r k j Y (V^r) Qhi W ≤ (δ : ℝ) * ((S+1 : ℕ) * (δ : ℝ)^(2*j)))
    (high : ∀ p ∈ H, 4 * (δ : ℝ) ≤ ∑ q ∈ B.Q, (B.weight q : ℝ) *
      ‖𝔼 y, A.integrand bound C m h (grid p) (w p) (fun q => g q p) q y‖) :
    (catalogue r k G V).card ≤ G*(V*V)^(r*k) ∧
    (∀ R ∈ catalogue r k G V, Width B (R.menu C m h S δ) S) ∧
    (∀ p ∈ H, ∃ R ∈ catalogue r k G V, Fits B g (R.menu C m h S δ) δ p) := by
  refine ⟨catalogue_card .., fun R _ => truncate_width _ _ _, ?_⟩
  intro p hp
  obtain ⟨x,hx⟩ := A.exists_honest_fit bound cap lo hk hd win upper h hh C hc g p (grid p)
    (w p) hδ collision eraseCost (high p hp)
  exact ⟨_,hx⟩

/-- With the post-CRT physical equation on unit targets, all decoded menus
are compatible, including forged records at nonunits (empty by construction). -/
theorem Record.compatible {r k G V m S : ℕ} (R : Record r k G V) (C : Rule r G V)
    (h : ℤ) {τ : ℝ} (ht : 0 < τ) {X : OwnerBox} {B : Bank} {g : Glyph}
    {a₀ : ℤ} {c : ℕ → ℤ} {target : (q : ℕ) → ZMod q}
    (origin : ∀ p ∈ X.H, c p = a₀ + m * X.a p)
    (indexEq : ∀ p ∈ X.H, ∀ q ∈ B.Q, ¬ q ∣ m → (c p : ZMod q) + (p*m : ℕ) * g q p = target q) :
    Compatible X B g (fun q => (target q - (a₀ : ZMod q)) * (m : ZMod q)⁻¹) (R.menu C m h S τ) := by
  have nu (q) (hn : (R.menu C m h S τ q).Nonempty) : ¬q ∣ m := by
    intro hd; rw [R.menu_of_dvd C h ht hd] at hn; exact not_nonempty_empty hn
  apply compatible_of_physical origin
  · intro q hq hn
    let : Fact q.Prime := ⟨B.prime q hq⟩
    exact isUnit_iff_ne_zero.mpr fun he => nu q hn ((ZMod.natCast_eq_zero_iff ..).mp he)
  · exact fun p hp q hq H => indexEq p hp q hq (nu q ⟨_,H⟩)

end
end Erdos970.Research.Packet126
