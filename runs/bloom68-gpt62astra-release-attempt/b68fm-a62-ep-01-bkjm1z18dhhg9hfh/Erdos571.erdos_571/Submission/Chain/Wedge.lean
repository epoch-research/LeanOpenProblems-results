import Submission.Chain.WedgeFrame
import Submission.Chain.WedgePacking

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Pure heavy-two-path forcing

`wedge_finite` is the finite assertion: a positive fraction of wedges of a
single ordered type, of sufficiently high amplitude, forces a labelled power
of the specified chain. No edge-density lower bound, strip exponent, or
smallness assumption enters that implication. `wedge_persistent` is its
`Chain.Contract` interface. -/
namespace SC
open Finset Filter
open scoped Classical
noncomputable section

/-- Uniform in the host and in all amplitude thresholds above `M₀`. The
orientation is chosen so that the interval's first site is on side `op`. -/
theorem wedge_finite {k : ℕ} (hk : 2≤k) (m : ℕ → ℕ) (l h b C K : ℕ) :
    ∃ M₀ d₀ : ℕ, ∀ {H : Host} {n d M : ℕ} {op : Bool}, 0<n → d₀ ≤ d → M₀ ≤ M →
      H.verts.card ≤ n → (∀ x, (H.nb x).card ≤ K*d) →
      n*d^2 ≤ C*(amps (pathForm 2) H op M).card →
      Occurs (chain k m l h) H (Wedge.orientation k l op) b := by
  obtain ⟨M₀,d₀,make⟩ := Wedge.frame_of_core K (Wedge.coeff C K) (Wedge.arity (chain k m l h) b)
  refine ⟨M₀,d₀+1,?_⟩
  intro H n d M op hn hd hM hv hD hm
  obtain ⟨D⟩ := Wedge.core_of_amps hn (by omega) hv hD hm
  obtain ⟨F⟩ := make D hM (by omega)
  exact Wedge.occurs_of_frame hk F

/-- On the given sequence, failure of negligibility already suffices. The
ultrafilter fixes a single reciprocal-density coefficient *before* the
threshold for each requested power is chosen. -/
theorem wedge_of_not_negl {k m l h W G op} (hk : 2≤k) (hB : World.Bounded W G)
    (hn : ¬ W.Negl G (pathForm 2) op) :
    ∀ b, ∀ᶠ i in W.u.toFilter, Occurs (chain k m l h) (G i) (Wedge.orientation k l op) b := by
  unfold World.Negl at hn
  simp only [not_forall,not_exists] at hn
  obtain ⟨C,hC⟩ := hn
  intro b
  obtain ⟨M,d₀,force⟩ := wedge_finite hk m l h b C W.K
  have hmass : ∀ᶠ i in W.u.toFilter, W.n i*W.d i^2 ≤ C*(amps (pathForm 2) (G i) op M).card := by
    simpa only [path_edges_card,not_lt] using Ultrafilter.eventually_not.mpr (hC M)
  filter_upwards [hmass,W.npos,tendsto_atTop.mp W.d_top d₀,hB] with i hm hn hd hb
  exact force hn hd le_rfl hb.1 hb.2 hm

-- Keep the named `hh` argument of the shared interface; the finite theorem
-- also covers the empty chain.
set_option linter.unusedVariables false in
/-- Pure wedge stage of the stripped-chain argument. Produces `AnyOcc` on the
original labels, with arbitrary multiplicity and no clean-path hypotheses. -/
theorem wedge_persistent {k m l h W G op} (hk : 2≤k) (hh : 0<h) (hD : World.Dense W G)
    (hB : W.Bounded G) (hp : Persistent W G (pathForm 2) op) :
    ∀ b, ∀ᶠ i in W.u.toFilter, AnyOcc (chain k m l h) (G i) b := by
  have ref : W.Ref G G := ⟨hD,Eventually.of_forall (fun _ ↦ ⟨rfl,rfl,Subset.rfl⟩)⟩
  intro b
  filter_upwards [wedge_of_not_negl (m:=m) (l:=l) (h:=h) hk hB (hp G ref) b] with i hi
  exact ⟨_,hi⟩

end
end SC
