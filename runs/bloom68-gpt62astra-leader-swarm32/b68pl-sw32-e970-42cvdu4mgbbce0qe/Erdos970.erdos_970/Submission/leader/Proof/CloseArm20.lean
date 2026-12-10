import Submission.Proof.Close20
import Submission.Proof.ArmSource20

/-! The final local boost conditional only on the actual high/high errors and
a genuine positive-density natural rough arm at the chosen rational host. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Host20
open Finset Real Filter Shell20 HostArm20
open scoped Classical
noncomputable section

/-- Within the support radius all nonmatched factors are retained in the exact
exclusion/size test. No artificial exclusion of tiny primes. -/
def off (Y : ℝ) (h : ℚ) (r : ℕ→ℤ) := (safe Y).primesLE.filter (fun p ↦ ¬Matched h r p)

private lemma band_props {Y l a : ℝ} (hY : 1<Y) (h : ℚ) (r : ℕ→ℤ) {p : ℕ}
    (hp : p∈band Y l a h r) : p.Prime ∧ p∉off Y h r ∧ Y^l≤p ∧ (p:ℝ)≤Y^a := by
  obtain ⟨hpr,hm⟩ := mem_filter.mp hp
  obtain ⟨hh,hp0⟩ := Nat.mem_primesLE.mp hpr
  exact ⟨hp0,fun he ↦ (mem_filter.mp he).2 ((matched_iff hp0).mpr hm.2),hm.1.le,(by exact_mod_cast hh : (p:ℝ)≤⌊Y^a⌋₊).trans
    (Nat.floor_le (rpow_nonneg (by linarith) _))⟩

/-- Full parameter order from a single (not necessarily contiguous) hosted arm.
`G` bounds the ramified/deleted-prime height, e.g. `max Q U` in
`HostArm20.varying_projections`. The shelf lower exponents and thinning mass
are uniform in the rows. Any actual `O(H)` cross errors are weaker than the
required signed upper bound for all sufficiently large `H`. -/
theorem local_exit {S : Count} {cross : Cross} (front : Front S cross) (law : ArmLaw)
    (δ κ : ℝ) (hδ : 0<δ) (hκ : 0<κ) :
    ∃ al ah ql u : ℝ, 0<al ∧ al<ah ∧ ah≤1/10000 ∧ 0<ql ∧ ql<al/20000 ∧ 0<u ∧
    ∀ C : ℝ, 0≤C → ∃ b>0, ∀ᶠ H : ℕ in atTop,
      ∀ (w N G : ℕ) (D : Finset ℕ) (h : ℚ) (r : ℕ→ℤ),
        (w:ℝ)≤(H:ℝ)^ql → (G:ℝ)≤(H:ℝ)^ql → (H:ℝ)^κ ≤ N → Dense δ w N G D h r →
        ∃ A' ⊆ band H al ah h r, u ≤ ∑ p∈A',(p:ℝ)⁻¹ ∧ (∑ p∈A',(p:ℝ)⁻¹)≤2 ∧
          ∀ (a drop s : ℤ) (P : Finset ℕ), (safe H).primesLE ⊆ P → (∀p∈P,Int.ModEq p s (r p)) →
            cross a H drop s (extension H b (al/200) A' (off H h r)) (safe H) (cut H b) (upper H b) ≤ H*log (log H) →
            (S a H P r:ℝ) ≤ H / price H C := by
  let ah := min (1/10000:ℝ) (κ/20)
  have hapos : 0<ah := by positivity
  have hahi : ah≤1/10000 := min_le_left ..
  have hack : ah<κ/10 := (min_le_right ..).trans_lt (by linarith)
  obtain ⟨al,⟨hal,hla⟩,h1⟩ := law δ κ ah hδ hκ hapos hack
  let ξ := al/200
  let qh := ξ/100
  have hξ : 0<ξ := by positivity
  have hξ8 : ξ≤1/8 := by dsimp [ξ]; linarith
  have hqpos : 0<qh := by positivity
  have hqal : qh<al := by dsimp [qh,ξ]; linarith
  obtain ⟨ql,⟨hql,hlq⟩,h2⟩ := law δ κ qh hδ hκ hqpos (hqal.trans (hla.trans hack))
  obtain ⟨u,hu,hboost⟩ := boosted_row (al:=al) (ah:=ah) (ql:=ql) (qh:=qh) (ηA:=1) (ηQ:=1)
    front hξ hξ8 hal (by linarith) hql (by dsimp [qh]; linarith) hqal zero_lt_one zero_lt_one
  refine ⟨al,ah,ql,u,hal,hla,hahi,hql,(show qh=al/20000 by dsimp [qh,ξ]; ring) ▸ hlq,hu,?_⟩
  intro C hC
  obtain ⟨b,hb,hh⟩ := hboost C hC
  refine ⟨b,hb,?_⟩
  have t : Tendsto ((↑):ℕ→ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hh,t.eventually h1,t.eventually h2,t.eventually (eventually_gt_atTop 1)] with H hh hA hQ hY
  intro w N G D h r hw hG hN hd
  have hpow := rpow_le_rpow_of_exponent_le (by exact hY.le : 1≤(H:ℝ)) (hlq.trans hqal).le
  let A := band H al ah h r
  let Q := band H ql qh h r
  have ha : 1≤∑p∈A,(p:ℝ)⁻¹ := hA w N G D h r (hw.trans hpow) (hG.trans hpow) hN hd
  have hq : 1≤∑p∈Q,(p:ℝ)⁻¹ := hQ w N G D h r hw hG hN hd
  obtain ⟨A0,h0,hl,hu2⟩ := extract_band (S:=A) (fun p:ℕ ↦ (p:ℝ)⁻¹) (a:=1) (e:=1) zero_le_one zero_le_one ha (by
    intro p hp; exact inv_le_one_of_one_le₀ (by exact_mod_cast (band_props hY h r hp).1.one_lt.le))
  have hsl : Shelves A0 Q (off H h r) H al ah ql qh 1 1 := by
    refine ⟨?_,fun p hp ↦ (band_props hY h r (h0 hp)).2.2,fun p hp ↦ (band_props hY h r hp).2.2,hl,hq⟩
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · have hx := band_props hY h r (h0 hp); exact ⟨hx.1,hx.2.1⟩
    · have hx := band_props hY h r hp; exact ⟨hx.1,hx.2.1⟩
  obtain ⟨A',ha',hlo,hrest⟩ := hh A0 Q _ hsl
  refine ⟨A',ha'.trans h0,hlo,?_,fun a drop s P hP hr hs ↦ hrest a drop s r P hP hr hs⟩
  exact (sum_le_sum_of_subset_of_nonneg ha' (fun p _ _ ↦ by positivity)).trans (by linarith)

end
end Erdos970.Host20
