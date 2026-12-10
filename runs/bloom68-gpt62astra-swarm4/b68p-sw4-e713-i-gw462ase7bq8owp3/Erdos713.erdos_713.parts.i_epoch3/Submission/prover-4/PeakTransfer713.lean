import FormalConjecturesUtil

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # A pure power satisfying the dyadic lower bound is near peak on every square order -/
namespace Erdos713.PeakTransfer

open Filter Asymptotics
open scoped Topology

private noncomputable def R (f : ℕ → ℕ) (q : ℕ) : ℝ := 2*(f (5*q^2):ℝ)/(25*(q:ℝ)^3)

private theorem ratio_dichotomy (f : ℕ → ℕ) {a c : ℝ} (hc : 0<c)
    (he : (fun n => (f n:ℝ)) ~[atTop] (fun n => c*(n:ℝ)^a)) :
    (∃ l : ℝ, Tendsto (R f) atTop (𝓝 l)) ∨ Tendsto (R f) atTop atTop := by
  let k := 2*c*(5:ℝ)^a/25
  let g (q:ℕ) := (f (5*q^2):ℝ)/(c*((5:ℝ)*q^2)^a)
  have hk : 0<k := by dsimp [k]; positivity
  have hg : Tendsto g atTop (𝓝 1) := by
    have hne : ∀ᶠ n :ℕ in atTop, (fun n:ℕ => c*(n:ℝ)^a) n ≠ 0 := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact mul_ne_zero hc.ne' (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
    have ht : Tendsto (fun q:ℕ => 5*q^2) atTop atTop :=
      tendsto_atTop_mono (f:=(id:ℕ→ℕ)) (fun q => by dsimp; nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) q]) tendsto_id
    simpa [g,Function.comp_def,Pi.div_apply] using (isEquivalent_iff_tendsto_one hne|>.mp he).comp ht
  have heq : (fun q:ℕ => g q * (k * (q:ℝ)^(2*a-3))) =ᶠ[atTop] R f := by
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hqr : (0:ℝ)<q := by exact_mod_cast hq
    dsimp [R,g,k]
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), Real.rpow_sub hqr]
    simp only [show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast]
    rw [show (q:ℝ)^(2*a) = ((q:ℝ)^2)^a by simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul hqr.le 2 a]
    field_simp
  by_cases h : 0 < 2*a-3
  · exact Or.inr ((Tendsto.pos_mul_atTop one_pos hg (Tendsto.const_mul_atTop hk ((tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop))).congr' heq)
  · left
    obtain hh|hh := lt_or_eq_of_le (le_of_not_gt h)
    · have ht := tendsto_rpow_neg_atTop (by linarith : 0 < -(2*a-3))
      rw [neg_neg] at ht
      exact ⟨_,(hg.mul ((ht.comp tendsto_natCast_atTop_atTop).const_mul k)).congr' heq⟩
    · rw [hh] at heq
      simp only [Real.rpow_zero,mul_one] at heq
      exact ⟨_,(hg.mul_const k).congr' heq⟩

theorem force_all_orders (f : ℕ → ℕ)
    (hp : ∀ j : ℕ, 0<j → let q := 2^j; 25*(q^2*(q-1)) ≤ 2*f (5*q^2))
    {a c : ℝ} (hc : 0<c) (he : (fun n => (f n:ℝ)) ~[atTop] (fun n => c*(n:ℝ)^a))
    {ε:ℝ} (hε : 0<ε) : ∀ᶠ q:ℕ in atTop, (1-ε)*25*(q:ℝ)^3 ≤ 2*(f (5*q^2):ℝ) := by
  have hpows : Tendsto (fun j:ℕ => (2:ℕ)^j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlu : ∀ᶠ j:ℕ in atTop, 1-((2^j:ℕ):ℝ)⁻¹ ≤ R f (2^j) := by
    filter_upwards [eventually_gt_atTop 0] with j hj
    let q:ℕ := 2^j
    have hq : 1≤q := Nat.one_le_pow _ _ (by decide)
    have hq' : 0<(q:ℝ) := by exact_mod_cast hq
    have hl := hp j hj
    change 25*(q^2*(q-1)) ≤ 2*f (5*q^2) at hl
    have hc' : (25:ℝ)*(q^2*((q:ℝ)-1)) ≤ 2*(f (5*q^2):ℝ) := by
      have hlr : ((25*(q^2*(q-1)):ℕ):ℝ) ≤ ((2*f (5*q^2):ℕ):ℝ) := by exact_mod_cast hl
      push_cast [Nat.cast_sub hq] at hlr
      exact hlr
    change 1-(q:ℝ)⁻¹ ≤ 2*(f (5*q^2):ℝ)/(25*(q:ℝ)^3)
    rw [le_div_iff₀ (by positivity)]
    convert! hc' using 1; field_simp
  have hall : ∀ᶠ q:ℕ in atTop, 1-ε ≤ R f q := by
    obtain ⟨l,hl⟩|hl := ratio_dichotomy f hc he
    · have hp' : Tendsto (fun j : ℕ => ((2^j:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hpows
      have hlow : Tendsto (fun j:ℕ => 1-((2^j:ℕ):ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hp')
      have hle : 1≤l := le_of_tendsto_of_tendsto hlow (hl.comp hpows) hlu
      filter_upwards [(tendsto_order.mp hl).1 (1-ε) (by linarith)] with q h using h.le
    · exact (tendsto_atTop.mp hl) _
  filter_upwards [hall,eventually_gt_atTop 0] with q h hq
  change 1-ε ≤ _ / (25*(q:ℝ)^3) at h
  simpa only [mul_assoc] using (le_div_iff₀ (by positivity)).mp h

open SimpleGraph
open scoped Classical

/-- The exact universal statement, used solely as a hypothesis. -/
abbrev Universal := ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
  ∃ a c : ℝ, a ∈ Set.Ico 1 2 ∧ 0 < c ∧
    (fun n : ℕ => (extremalNumber n G:ℝ)) ~[atTop] (fun n : ℕ => c*(n:ℝ)^a)

theorem hosts_of_universal {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hbi : F.IsBipartite) (h2 : 2 ≤ F.edgeFinset.card)
    (hp : ∀ j : ℕ, 0<j → let q := 2^j; 25*(q^2*(q-1)) ≤ 2*extremalNumber (5*q^2) F)
    (hall : Universal) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ q : ℕ in atTop, ∃ G : SimpleGraph (Fin (5*q^2)), F.Free G ∧
      (1-ε)*25*(q:ℝ)^3 ≤ 2*(G.edgeFinset.card:ℝ) := by
  let K := F.overFin rfl
  let e : F ≃g K := F.overFinIso rfl
  obtain ⟨a,c,_,hc,he⟩ := hall _ K (Colorable.of_hom e.symm.toHom hbi) (e.card_edgeFinset_eq ▸ h2)
  have he' : (fun n : ℕ => (extremalNumber n F:ℝ)) ~[atTop] (fun n => c*(n:ℝ)^a) := by
    simpa only [←extremalNumber_congr_right e] using he
  have hne : F ≠ ⊥ := by
    intro hh
    subst F
    simp only [edgeFinset_card, ← Nat.card_eq_fintype_card, edgeSet_bot] at h2
    simp at h2
  filter_upwards [force_all_orders (fun n => extremalNumber n F) hp hc he' hε] with q h
  obtain ⟨G,_,hG⟩ := exists_isExtremal_free (V:=Fin (5*q^2)) hne
  obtain ⟨hf,hs⟩ := isExtremal_free_iff.mp hG
  refine ⟨G,hf,?_⟩
  simp only [edgeFinset_card, ←Nat.card_eq_fintype_card] at hs ⊢
  simpa only [hs, Nat.card_fin] using h

theorem disproof_of_peak_gap {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hbi : F.IsBipartite) (h2 : 2 ≤ F.edgeFinset.card)
    (hp : ∀ j : ℕ, 0<j → let q := 2^j; 25*(q^2*(q-1)) ≤ 2*extremalNumber (5*q^2) F)
    (hgap : ∃ ε:ℝ, 0<ε ∧ ∀ᶠ j:ℕ in atTop, let q := 3*2^j;
      ∀ G : SimpleGraph (Fin (5*q^2)), F.Free G →
        2*(G.edgeFinset.card:ℝ) < (1-ε)*25*(q:ℝ)^3) : ¬ Universal := by
  intro hall
  obtain ⟨ε,hε,hs⟩ := hgap
  have hr := hosts_of_universal F hbi h2 hp hall hε
  have ht : Tendsto (fun j:ℕ => 3*2^j) atTop atTop := tendsto_atTop_mono
    (fun j : ℕ => show 2^j ≤ 3*2^j by omega) (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1< (2:ℕ)))
  obtain ⟨j,hl, G,hf,hm⟩ := (hs.and (ht.eventually hr)).exists
  exact (hl G hf).not_ge hm

end Erdos713.PeakTransfer