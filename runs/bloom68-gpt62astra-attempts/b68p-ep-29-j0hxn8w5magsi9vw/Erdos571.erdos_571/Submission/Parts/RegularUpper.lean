import Submission.Parts.Pattern
import Submission.Parts.RegularDensity

/-! Reduction of a bipartite embedding bound to hosts of comparable maximum and
minimum degree. The comparison factor depends only on the exponent. -/
namespace ET.Regular
open Finset

/-- A dense graph has a nonempty induced almost-regular subgraph. `b` is fixed from
`g` before choosing `M`. All sets and restricted degrees are in the original host. -/
lemma extract {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (s₀ : Finset V)
    {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) {M b : ℕ} (hM : 0 < M) (hb : 0 < b)
    (hbig : 36 ≤ (b : ℝ) ^ g)
    (he : ((b : ℝ) + 16*M) * (s₀.card : ℝ) ^ (1+g) < mass G s₀ s₀) :
    ∃ u ⊆ s₀, u.Nonempty ∧ ∃ d : ℕ, M ≤ d ∧ (M : ℝ) * (u.card : ℝ)^g ≤ d ∧
      ∀ v ∈ u, d ≤ degIn G v u ∧ degIn G v u ≤ (16*b)*d := by
  classical
  have hC : 0 < (b : ℝ) + 16*M := by positivity
  obtain ⟨s, D, hss, hs, hD', heq, hmax⟩ := maximise G s₀ hC he
  have hD := hC.trans hD'
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hn₁ : (1 : ℝ) ≤ s.card := by exact_mod_cast (show 1 ≤ s.card from hs.card_pos)
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hM)
  have hp := Real.one_le_rpow hn₁ hg.le
  let a := D * (s.card : ℝ)^g
  have hDa : D ≤ a := le_mul_of_one_le_right hD.le hp
  have ha := hD.trans_le hDa
  have htot : mass G s s = a*s.card := by
    rw [heq, Real.rpow_add hn, Real.rpow_one]; dsimp only [a]; ring
  have han : a ≤ (s.card : ℝ) := by
    apply (mul_le_mul_iff_left₀ hn).mp; rw [← htot]; exact mass_le_product G s s
  have hbsize : b ≤ s.card := by exact_mod_cast (by linarith : (b : ℝ) ≤ s.card)
  obtain ⟨l, hls, hl, hlv⟩ := trim G s hg hg₁ hb hbig hbsize hD heq hmax
  -- Round a sixteenth of the average up; the rounding costs at most one more sixteenth.
  let d := ⌈a/16⌉₊
  have hdl : a/16 ≤ (d : ℝ) := Nat.le_ceil _
  have hMD : 16*(M : ℝ) ≤ D := by linarith [Nat.cast_nonneg (α := ℝ) b]
  have ha₁₆ : 16 ≤ a := by linarith
  have hdu : (d : ℝ) ≤ a/8 := by
    have : (d : ℝ) < a/16+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hlcard : (l.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hls
  have hpr : 2*(d : ℝ)*l.card < mass G l l := calc
    _ ≤ 2*(a/8)*s.card := mul_le_mul (by linarith) hlcard (by positivity) (by positivity)
    _ < mass G s s / 2 := by rw [htot]; linarith only [mul_pos ha hn]
    _ ≤ _ := hl
  obtain ⟨u, hul, hu, hud⟩ := prune G l d hpr
  have hus := hul.trans hls
  have hMd : (M : ℝ)*(s.card : ℝ)^g ≤ d := by
    have hh : 16 * (M : ℝ) * (s.card : ℝ)^g ≤ a :=
      mul_le_mul_of_nonneg_right hMD (Real.rpow_nonneg hn.le _)
    linarith
  refine ⟨u, hus.trans hss, hu, d, ?_, ?_, ?_⟩
  · exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) M) hp).trans hMd
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)) hMd
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast card_le_card hus) hg.le
  · intro v hv
    refine ⟨hud v hv, ?_⟩
    have h₁ : (degIn G v u : ℝ) ≤ degIn G v s := by exact_mod_cast degIn_mono G v hus
    have h₂ : (degIn G v s : ℝ) ≤ b * a := hlv v (hul hv)
    have h₃ := mul_le_mul_of_nonneg_left (by linarith only [hdl] : a ≤ 16*(d : ℝ)) (Nat.cast_nonneg (α := ℝ) b)
    exact_mod_cast (by linarith only [h₁, h₂, h₃] : (degIn G v u : ℝ) ≤ (16*(b : ℝ))*d)

end ET.Regular

namespace ET
open Finset

/-- It suffices to establish the embedding theorem for almost-regular bipartite
hosts. The allowed degree ratio is chosen independently of the degree threshold. -/
theorem regularUpper (P : Pat) {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    (∀ t : ℕ, 0 < t → ∀ K : ℕ, 0 < K → ∃ M : ℕ, 0 < M ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool),
        (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) → ∀ d : ℕ, M ≤ d →
        M * (Fintype.card V : ℝ)^g ≤ (d : ℝ) → 0 < Fintype.card V →
        (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → P.Occurs t G c) → P.Upper g := by
  classical
  intro h t ht
  obtain ⟨b, hb⟩ := exists_nat_gt ((36 : ℝ) ^ g⁻¹)
  have hb' : 0 < b := by exact_mod_cast (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 36) _).trans hb
  have hbig := (Real.rpow_inv_le_iff_of_pos (by norm_num : (0 : ℝ) ≤ 36) (Nat.cast_nonneg b) hg0).mp hb.le
  obtain ⟨M, hM, hreg⟩ := h t ht (16*b) (by positivity)
  refine ⟨(b : ℝ) + 16*M, by positivity, ?_⟩
  intro V _ G _ c hc he
  have hdense : ((b : ℝ) + 16*M) * ((univ : Finset V).card : ℝ) ^ (1+g) < Regular.mass G univ univ := by
    rw [card_univ, Regular.mass_univ]; linarith [Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
  obtain ⟨u, _, hu, d, hdM, hdn, hdv⟩ := Regular.extract G univ hg0 hg1 hM hb' hbig hdense
  let H := G.induce (u : Set V)
  have ho : P.Occurs t H (fun v => c v.val) := by
    apply hreg H _ (fun {_ _} h => hc h) d hdM
    · simpa using hdn
    · simpa using hu.card_pos
    · intro v; change d ≤ (G.induce _).degree v ∧ (G.induce _).degree v ≤ _
      rw [Regular.degIn_induce]; exact hdv _ v.prop
  obtain ⟨f, i, hcol, hadj⟩ := ho
  exact ⟨f.trans (Function.Embedding.subtype _), i, hcol, hadj⟩

end ET
