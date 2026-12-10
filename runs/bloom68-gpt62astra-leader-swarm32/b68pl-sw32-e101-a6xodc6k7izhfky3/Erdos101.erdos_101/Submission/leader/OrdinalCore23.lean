import Submission.OrdinalSeed21
import Submission.FrequencyPrime23

/-! Transfer of the inward frequent-pair catalog from the geometric ordinal web. -/

open Erdos101.Seed.Ordinal Erdos101.FrequencyPrime23
open Filter
namespace Erdos101.Seed.Ordinal.Web
variable {L E : Type*} (W : Web L E) (P : W.Params)

-- Catalog threshold in a `(P.σ / 2) * R` wrapper is extensionally equal,
-- even for small R; both definitions use the same finite biUnion as support.
private lemma nearby_eq_catalog23 (σ R : ℝ) :
    nearby W.rows (W.inside R) ((σ / 2) * R) = W.catalog σ R := by
  classical
  rw [show σ / 2 * R = σ * R / 2 by ring]
  rfl

-- No global Inhabited/Nonempty assumption on L is needed for old_partners.
private lemma inward_at {R : ℝ} (hR : 0 ≤ R) (hlarge : 2 ≤ P.σ * R) {e : E}
    (hin : e ∈ W.inside ((1 + P.η) * R)) (hnb : e ∉ W.bad P R) :
    ∃ a ∈ nearby W.rows (W.inside R) ((P.σ / 2) * R),
    ∃ b ∈ nearby W.rows (W.inside R) ((P.σ / 2) * R),
      a ∈ W.rows e ∧ b ∈ W.rows e ∧ a ≠ b := by
  classical
  rw [nearby_eq_catalog23]
  have he := (W.mem_inside e _).mp hin
  have hg : W.Good P.ε R e := by by_contra hn; exact hnb ((W.mem_bad P).mpr ⟨he, hn⟩)
  obtain ⟨l, _⟩ := Finset.card_pos.mp (show 0 < (W.rows e).card by rw [W.card_rows]; decide)
  obtain ⟨a, ha, b, hb, _, _, hab, hae, hbe⟩ := W.old_partners P hR hlarge he hg l
  exact ⟨a, ha, b, hb, hae, hbe, hab⟩

lemma inside_mono : Monotone W.inside := fun _ _ h _ he => (W.mem_inside _ _).mpr (((W.mem_inside _ _).mp he).trans h)

lemma freq_pairs (hp : Erdos101.Seed.PairLinear (fun l e => l ∈ W.rows e)) {e f : E} {a b : L}
    (hae : a ∈ W.rows e) (haf : a ∈ W.rows f) (hbe : b ∈ W.rows e) (hbf : b ∈ W.rows f)
    (hne : a ≠ b) : e = f := hp hne hae hbe haf hbf

lemma inward_frequent : ∀ᶠ R : ℝ in atTop, ∀ e ∈ W.inside ((1 + P.η) * R), e ∉ W.bad P R →
    ∃ a ∈ nearby W.rows (W.inside R) ((P.σ / 2) * R), ∃ b ∈ nearby W.rows (W.inside R) ((P.σ / 2) * R),
    a ∈ W.rows e ∧ b ∈ W.rows e ∧ a ≠ b := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (2/P.σ)] with R hR hbig e hin hnb
  have hlarge : 2 ≤ P.σ * R := by simpa only [mul_comm] using (div_le_iff₀ P.σpos).mp hbig
  exact inward_at W P hR hlarge hin hnb

end Erdos101.Seed.Ordinal.Web
