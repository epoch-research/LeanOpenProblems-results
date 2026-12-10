import Submission.E713.PLBGroup
import Submission.E713.PLBIsotope

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Choose the dense set of uniformly good rows and apply finite repair at
every sufficiently large order. The cardinal bounds squeeze the group/host
ratio to one; neither equal orders nor an everywhere bijection is needed. -/
noncomputable section
open Filter Topology
open scoped Classical
namespace Erdos713Partial.Prism.PLB

private lemma ratio_of_fits {hs : Hosts} (c : ∀ i, Chart (V hs i)) (I : ∀ i, Finset (V hs i))
    (dense : UA (fun i x ↦ x ∈ I i)) (δ : ℕ → ℝ) (lim : Tendsto δ atTop (𝓝 0))
    (bounds : ∀ᶠ i in atTop, (I i).card ≤ Nat.card (c i).K ∧
      (Nat.card (c i).K : ℝ) ≤ (I i).card / (1-2*δ i)) :
    Tendsto (fun i ↦ (Nat.card (c i).K : ℝ)/(hs.n i : ℝ)) atTop (𝓝 1) := by
  let s i := ((I i).card : ℝ)/(hs.n i : ℝ)
  have h : Tendsto s atTop (𝓝 1) := by
    apply ((ua_iff_rate_tendsto_one (eventually_nonempty hs)).mp dense).congr
    intro i; change (Nat.card ↥(I i) : ℝ)/(Nat.card (Fin (hs.n i)) : ℝ) = _
    rw [Nat.card_fin,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hden : Tendsto (fun i ↦ 1-2*δ i) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (2:ℝ))).mul lim)
  have hu : Tendsto (fun i ↦ s i/(1-2*δ i)) atTop (𝓝 1) := by
    have hh := h.div hden one_ne_zero
    rw [div_one] at hh
    exact hh.congr (fun _ ↦ rfl)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu
  · filter_upwards [bounds] with i hi
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi.1) (Nat.cast_nonneg _)
  · filter_upwards [bounds] with i hi
    exact (div_le_div_of_nonneg_right hi.2 (Nat.cast_nonneg (hs.n i))).trans_eq (div_right_comm ..)

lemma choose_charts {hs : Hosts} (h : Covered hs) (hr : Reverses h) :
    ∃ (b : ∀ i, Base (V hs i)) (c : ∀ i, Chart (V hs i)),
      Tendsto (fun i ↦ (Nat.card (c i).K : ℝ)/(hs.n i : ℝ)) atTop (𝓝 1) ∧
      UA (fun i x ↦ x ∈ (c i).keep) ∧
      UA (fun i (p : V hs i × V hs i) ↦ (c i).law (h.t i) (b i) p.1 p.2) := by
  obtain ⟨b,ε,hε₀,hε,hits⟩ := isotope_hits h hr
  obtain ⟨θ,hθ₀,hθ,rows⟩ := hits.fubini
  let good i (x : V hs i) := rate (fun y ↦ ¬Hit (h.t i) (b i) (ε i) x y) ≤ θ i
  let I i := Finset.univ.filter (good i)
  have dense : UA (fun i x ↦ x ∈ I i) := rows.mono fun i x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  let δ i := ε i + 2 * θ i + 2 * loss (I i)
  have hL : Tendsto (fun i ↦ loss (I i)) atTop (𝓝 0) := dense
  have hδ : Tendsto δ atTop (𝓝 0) := by simpa [δ] using
    (hε.add ((tendsto_const_nhds (x := (2:ℝ))).mul hθ)).add ((tendsto_const_nhds (x := (2:ℝ))).mul hL)
  have ex : ∀ᶠ i in atTop, ∃ c : Chart (V hs i), Fits c (h.t i) (b i) (I i) (ε i) (δ i) := by
    filter_upwards [eventually_nonempty hs, hδ.eventually_lt_const (by norm_num : (0:ℝ) < 1/200)] with i hi small
    apply finite_chart (θ := θ i)
    have hpos : 0 ≤ loss (I i) := rate_nonneg _
    exact ⟨fun _ hx ↦ (Finset.mem_filter.mp hx).2, hθ₀ i, by dsimp [δ]; linarith [hθ₀ i],
      by dsimp [δ]; linarith [hε₀ i], small⟩
  obtain ⟨c,hc⟩ := selectEventually (fun i ↦ Chart.dummy (V hs i)) ex
  refine ⟨b,c,ratio_of_fits c I dense δ hδ (hc.mono fun _ hi ↦ ⟨hi.lower,hi.upper⟩), ?_, ?_⟩
  · exact dense.mono_eventually (hc.mono fun i hi x hx ↦ hi.keep_eq.symm ▸ hx)
  · have left := dense.prod_fst (Y := V hs)
    have right := dense.prod_snd (Y := V hs)
    have out := right.comp_rows fun i x ↦ perm (h.t i) (b i) x
    exact (((left.and right).and out).and hits).mono_eventually
      (hc.mono fun _ hi p ⟨⟨⟨hx,hy⟩,hz⟩,hit⟩ ↦ hi.law _ hx _ ⟨hy,hz,hit⟩)

end Erdos713Partial.Prism.PLB
