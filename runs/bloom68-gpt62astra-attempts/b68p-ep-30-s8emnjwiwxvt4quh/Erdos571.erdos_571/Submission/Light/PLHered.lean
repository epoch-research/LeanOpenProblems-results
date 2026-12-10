import Submission.Light.PLHost
import Submission.Light.PLPorts

/-! # Applying the hereditary induction hypothesis to filtered subgraphs -/
namespace PP.PL
open Finset Filter
noncomputable section
open Classical

variable {V : Type} [Fintype V] {G H : SimpleGraph V}

theorem codeg_mono (h : H ≤ G) (x y : V) : codeg H x y ≤ codeg G x y :=
  card_le_card (filter_subset_filter _ (Subset.rfl : (univ : Finset V) ⊆ univ)) |>.trans (by
    apply card_le_card; intro a ha; obtain ⟨ha,h₁,h₂⟩ := mem_filter.mp ha; exact mem_filter.mpr ⟨ha,h h₁,h h₂⟩)

theorem bad_mono (h : H≤G) (B : ℕ) : badTwo H B⊆badTwo G B := by
  intro p hp; obtain ⟨hp,hne,h₁,h₂,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,hne,h h₁,h h₂,he.trans_le (codeg_mono h ..)⟩

def Host.subgraph {K : ℕ} (w : Host K) (H : SimpleGraph (Fin w.n)) (h : H≤w.G) (b : Bool) : Host K :=
  { w with G := H, b := b, proper := fun _ _ he => w.proper (h he), deg := fun v => (H.degree_le_of_le h).trans (w.deg v) }

/-- Every event can be required hereditarily, simultaneously in all spanning
subgraphs and with either orientation. The order n and degree scale d are
unchanged. This assertion is about absolute errors, not relative path fractions. -/
theorem hereditary {β : ℝ} {K : ℕ} {P : Host K→Prop} (he : ∀ᶠ w in regime β K, P w) :
    ∀ᶠ w in regime β K, ∀ H (hh : H≤w.G) b, P (w.subgraph H hh b) := by
  obtain ⟨ε,hε,h⟩ := he
  refine ⟨ε,hε,fun B => ?_⟩; obtain ⟨C,hC,N,hN⟩ := h B
  refine ⟨C,hC,N,?_⟩; intro w hB hn hd hbad H hh b
  apply hN (w.subgraph H hh b) hB hn hd
  exact le_trans (Nat.cast_le.mpr (card_le_card (bad_mono hh w.B))) hbad

theorem sub_light {β c : ℝ} {K : ℕ} (hK : 1≤K) {U : Page} (IH : LightBound U β) (s : ℕ) (hs : 0<s)
    (hc : 0<c) : ∀ᶠ w in regime β K, ∀ H ≤ w.G, c*w.n*w.d ≤ H.edgeFinset.card → ∀ b, Oriented U s H w.col b := by
  filter_upwards [hereditary ((lightBound_iff U β).mp IH s hs K hK c hc)] with w hw
  exact fun H hh h b => hw H hh b h

/-- Interface to the finite black/white extraction: its only quantitative
outputs must be a *positive, fixed* edge prefactor and a fixed degree floor.
Forces any finite list of such port tests by `Filter.eventually_all`. -/
theorem port_exception {β : ℝ} (hb : 0≤β) {K : ℕ} (hK : 1≤K) {U : Page} (IH : LightBound U β)
    (s : ℕ) (hs : 0<s) (bad : (w : Host K)→Finset (Fin w.n)) (q : ℕ)
    (sample : ∃ c : ℝ, 0<c ∧ ∃ d₀ : ℕ, ∀ w, d₀ ≤ w.d → w.n < q*(bad w).card →
      ∃ H ≤ w.G, c*w.n*w.d ≤ H.edgeFinset.card ∧ ∃ b, ¬Oriented U s H w.col b) :
    ∀ᶠ w in regime β K, q*(bad w).card ≤ w.n := by
  obtain ⟨c,hc,d₀,h⟩ := sample
  filter_upwards [sub_light hK IH s hs hc,eventually_degree hb K (fun _ => d₀)] with w good hd
  by_contra! hn; obtain ⟨H,hh,hdens,b,hneg⟩ := h w hd hn; exact hneg (good H hh hdens b)

end
end PP.PL
