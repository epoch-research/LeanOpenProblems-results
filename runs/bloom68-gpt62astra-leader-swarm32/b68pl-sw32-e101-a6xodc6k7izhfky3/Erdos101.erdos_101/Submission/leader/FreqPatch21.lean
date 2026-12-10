import Submission.OrdinalSeed21

/-! Finite patches of the frequency-catalog ordinal core. Finite witnesses
    may extend outside the root disk by a fixed collar; it is their vertex
    congestion, not their total number of possible types, that matters. -/
namespace Erdos101.Seed
open Filter
open scoped Classical
noncomputable section

/-- Finitely many components: no incidence component can acquire its first
    known label from a meet/join of other known components. -/
theorem Telescope.component_range {L E X : Type*} {I : L → E → Prop}
    (T : Telescope I) (hp : PairLinear I) (component : L → X)
    (hcomp : ∀ {l m e}, I l e → I m e → component l = component m) :
    Set.range component = ↑((T.catalog 0).image component) := by
  apply le_antisymm
  · rintro x ⟨l,rfl⟩
    apply T.propagate hp (known:=fun a => component a ∈ (T.catalog 0).image component) _ _ l
    · intro m e f hef hme hmf he hf
      obtain ⟨a,_,ha,_,_,hae,_⟩ := he; rwa [hcomp hme hae]
    · exact fun i hi => Finset.mem_image_of_mem _ hi
  · intro x hx; obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hx; exact Set.mem_range_self _

namespace Ordinal.Web
variable {L E J : Type*} (W : Web L E) (P : W.Params)

/-- A witness is fully contained in the *row* catalog (not merely a predicate
    on its root event). Subsets can carry arbitrary coefficient/type marks. -/
def captured (R : ℝ) (notes : J → Finset E) (j : J) : Prop :=
  ∀ e ∈ notes j, ∀ l ∈ W.rows e, l ∈ W.catalog P.σ (2*R)

def loss (R : ℝ) (notes : J → Finset E) (family : Finset J) : Finset J :=
  family.filter (fun j => ¬ W.captured P R notes j)

/-- Finite incidence cover count with bounded congestion. -/
lemma charge_loss {R : ℝ} (hR : 0 < R) (hlarge : 2 ≤ P.σ*(2*R)) (M : ℕ)
    (notes : J → Finset E) (family : Finset J)
    (hnear : ∀ j ∈ family, ∀ e ∈ notes j, ‖W.pos e‖ ≤ (1-P.η)*(2*R))
    (hM : ∀ e : E, (family.filter (fun j => e ∈ notes j)).card ≤ M) :
    (W.loss P R notes family).card ≤ (W.bad P (2*R)).card * M := by
  classical
  let B := W.bad P (2*R)
  let fibers := fun e : E => family.filter (fun j => e ∈ notes j)
  have hs : W.loss P R notes family ⊆ B.biUnion fibers := by
    intro j hj; obtain ⟨hjf,hj'⟩ := Finset.mem_filter.mp hj
    change ¬ ∀ e ∈ notes j, ∀ l ∈ W.rows e, l ∈ W.catalog P.σ (2*R) at hj'
    push Not at hj'
    obtain ⟨e,he,l,hl,ha⟩ := hj'
    have hne := hnear j hjf e he
    apply Finset.mem_biUnion.mpr ⟨e,?_,Finset.mem_filter.mpr ⟨hjf,he⟩⟩
    apply (W.mem_bad P).mpr ⟨?_,?_⟩
    · exact hne.trans (mul_le_mul_of_nonneg_right (by linarith [P.ηpos]) (by positivity))
    · intro hg; apply ha ((W.mem_catalog (show 0 < P.σ*(2*R) by linarith)).mpr ?_)
      apply W.rich_of_clock (by positivity) P.σle P.room hlarge hl hg (P.max_speed l) (t:=0)
      · simp; positivity
      · simpa using hne
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun e _ => hM e)).trans_eq (by simp [B])))

/-- For a fixed or a radius-dependent family of marked certificates with a
    fixed collar and node congestion, ALL BUT o(R²) certificates have their
    ENTIRE row support in the same finite catalog C(2R). -/
theorem bounded_witness_loss (T : W.Tails P.ε) {d : ℝ} (M : ℕ)
    (notes : ℝ → J → Finset E) (family : ℝ → Finset J)
    (hnear : ∀ᶠ R : ℝ in atTop, ∀ j ∈ family R, ∀ e ∈ notes R j, ‖W.pos e‖ ≤ R+d)
    (hM : ∀ᶠ R : ℝ in atTop, ∀ e : E, ((family R).filter (fun j => e ∈ notes R j)).card ≤ M) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ R : ℝ in atTop, ((W.loss P R (notes R) (family R)).card:ℝ) ≤ δ*R^2 := by
  intro δ hδ
  have h2 : Tendsto (fun R : ℝ => 2*R) atTop atTop := by
    apply tendsto_atTop.mpr; intro m; filter_upwards [eventually_ge_atTop (m/2)] with R hR; linarith
  let u := 4*((M:ℝ)+1)
  have hu : 0 < u := by dsimp [u]; positivity
  have hGlob := h2.eventually (W.global_bad P T (δ:=δ/u) (by positivity))
  filter_upwards [hGlob,hnear,hM,eventually_ge_atTop (2*d),eventually_ge_atTop (1/P.σ)] with R hg hn hc hR₁ hR₂
  have hs := P.σpos
  have hR : 0 < R := (div_pos one_pos hs).trans_le hR₂
  have hq := (div_le_iff₀ hs).mp hR₂
  have hn' : ∀ j ∈ family R, ∀ e ∈ notes R j, ‖W.pos e‖ ≤ (1-P.η)*(2*R) := by
    intro j hj e he; nlinarith only [hn j hj e he, hR₁, mul_le_mul_of_nonneg_right P.ηle hR.le]
  have cnt := W.charge_loss P hR (by nlinarith only [hq]) M (notes R) (family R) hn' hc
  have hc' : ((W.loss P R (notes R) (family R)).card:ℝ) ≤ ((W.bad P (2*R)).card:ℝ)*M := by exact_mod_cast cnt
  refine hc'.trans ((mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg M)).trans ?_)
  apply le_of_mul_le_mul_right (a:=u) _ hu
  dsimp [u]; field_simp [u] at *; nlinarith [mul_nonneg hδ.le (sq_nonneg R)]

/-- The same all-scale finite patches use at most a *linear* number of row
    labels. This holds without an arclength-intensity bound. -/
theorem eventually_linear (T : W.Params) {C : ℝ}
    (hC : ∀ᶠ R : ℝ in atTop, ((W.inside R).card:ℝ) ≤ C*R^2) :
    ∀ᶠ R : ℝ in atTop, ((W.catalog T.σ R).card:ℝ) ≤ (8*C/T.σ)*R := by
  filter_upwards [hC,eventually_gt_atTop (0:ℝ)] with R hc hR
  have hσ := T.σpos; have h := W.catalog_count (mul_pos hσ hR)
  apply le_of_mul_le_mul_right (a:=T.σ*R/2) _ (by positivity)
  calc ((W.catalog T.σ R).card:ℝ)*(T.σ*R/2) ≤ 4*(W.inside R).card := h
       _ ≤ 4*(C*R^2) := by linarith
       _ = (8*C/T.σ)*R*(T.σ*R/2) := by field_simp; ring

end Ordinal.Web
end
end Erdos101.Seed
