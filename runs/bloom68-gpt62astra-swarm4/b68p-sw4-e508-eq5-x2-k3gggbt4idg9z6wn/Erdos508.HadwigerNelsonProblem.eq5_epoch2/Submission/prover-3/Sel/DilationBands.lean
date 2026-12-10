import FormalConjecturesUtil

/-! Real-line dynamics near a one-sided gap. The fixed center gives a point of
`A` in every multiplicative band. Starting with one point outside `A`, pulling
back at this same center gives a frontier point in *each* smaller band. -/
namespace HNSel.Dilation
open Set Filter Metric
open scoped Topology
noncomputable section

/-- Actual points arbitrarily close to zero on its right. -/
def RightAcc (S : Set ℝ) : Prop := ∀ t > 0, ∃ x ∈ S, 0 < x ∧ x < t

/-- `S` meets the multiplicative band `[t/K,t]`. -/
def Band (S : Set ℝ) (K t : ℝ) : Prop := ∃ x ∈ S, x ∈ Icc (t/K) t

/-- Uniform bounds on positive secants on `[0,R]` (including zero length). -/
def Secants (G : ℝ → ℝ) (R l K : ℝ) : Prop :=
  ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → v ≤ R →
    l*(v-u) ≤ G v - G u ∧ G v - G u ≤ K*(v-u)

/-- Only the positive cone where the opposite test is in the fixed left gap
will be used. `c` can be arbitrarily small, as long as it is uniform. -/
structure Patch (A : Set ℝ) (G : ℝ → ℝ) (R l K c : ℝ) : Prop where
  radius : 0 < R
  expand : 1 < l
  upper : l ≤ K
  cone_pos : 0 < c
  cone_le : c ≤ 1
  zero : G 0 = 0
  mixed : 0 ∈ frontier A
  cont : ContinuousOn G (Icc 0 R)
  sec : Secants G R l K
  move : ∀ ⦃y u : ℝ⦄, 0 ≤ y → 0 < u → u ≤ R → y ≤ c*u → y ∈ frontier A →
    u ∈ A → y + G (u-y) ∈ A

/-- A bounded family of relative lengths containing a positive length cannot
have uniform multiplicative amplification. -/
lemma no_amplification {S : Set ℝ} {q : ℝ} (hq : 1 < q) (hb : BddAbove S)
    (hs : ∃ x ∈ S, 0 < x) (step : ∀ x ∈ S, ∃ z ∈ S, q*x ≤ z) : False := by
  obtain ⟨x,hx,hx₀⟩ := hs
  have hm := hx₀.trans_le (le_csSup hb hx)
  have hq₀ : 0 < q := by linarith
  have h : sSup S ≤ sSup S / q := by
    apply csSup_le ⟨x,hx⟩
    intro a ha
    obtain ⟨z,hz,haz⟩ := step a ha
    exact (le_div_iff₀ hq₀).mpr (by simpa only [mul_comm a q] using haz.trans (le_csSup hb hz))
  have := (le_div_iff₀ hq₀).mp h
  nlinarith only [this,mul_pos hm (sub_pos.mpr hq)]

variable {A : Set ℝ} {G : ℝ → ℝ} {R l K c : ℝ}

lemma Patch.Kpos (P : Patch A G R l K c) : 0 < K := (zero_lt_one.trans P.expand).trans_le P.upper

lemma Patch.bounds (P : Patch A G R l K c) {x : ℝ} (hx : 0 ≤ x) (hR : x ≤ R) :
    l*x ≤ G x ∧ G x ≤ K*x := by simpa only [sub_zero,P.zero] using P.sec (u := 0) le_rfl hx hR

lemma Patch.fixed (P : Patch A G R l K c) {x : ℝ} (hx : 0 < x) (hR : x ≤ R) (ha : x ∈ A) :
    G x ∈ A := by simpa using P.move (y := 0) le_rfl hx hR (mul_pos P.cone_pos hx).le P.mixed ha

lemma Patch.mono (P : Patch A G R l K c) {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) (hz : z ≤ R) :
    G x ≤ G z := by
  have h := (P.sec hx hxz hz).1
  linarith [mul_nonneg (zero_lt_one.trans P.expand).le (sub_nonneg.mpr hxz)]

/-- One single inverse step, obtained by the intermediate value theorem. -/
lemma Patch.pre (P : Patch A G R l K c) {x : ℝ} (hx : 0 < x) (hR : x ≤ R) :
    ∃ v, 0 < v ∧ v ≤ x ∧ G v = x := by
  have h := (P.bounds hx.le hR).1
  have hex : x ≤ G x := by nlinarith [mul_pos (sub_pos.mpr P.expand) hx]
  obtain ⟨v,hv,hvx⟩ := intermediate_value_Icc hx.le (P.cont.mono (Icc_subset_Icc_right hR))
    (show x ∈ Icc (G 0) (G x) from ⟨by simpa only [P.zero] using hx.le,hex⟩)
  refine ⟨v,lt_of_le_of_ne hv.1 (fun he => ?_),hv.2,hvx⟩
  exact hx.ne (P.zero.symm.trans (he.symm ▸ hvx))

/-- Forward transport at zero forces `A` to meet every band. -/
lemma Patch.band_A (P : Patch A G R l K c) (ha : RightAcc A) {t : ℝ} (ht : 0 < t) (hR : t ≤ R) :
    Band A K t := by
  by_contra hn
  let S := A ∩ Ioc 0 t
  obtain ⟨x,hx,hx₀,hxt⟩ := ha t ht
  apply no_amplification (S := S) P.expand ⟨t,fun _ h => h.2.2⟩ ⟨x,⟨hx,hx₀,hxt.le⟩,hx₀⟩
  rintro a ⟨ha',ha₀,hat⟩
  have hlt : a < t/K := lt_of_not_ge fun h => hn ⟨a,ha',h,hat⟩
  have ⟨h₁,h₂⟩ := P.bounds ha₀.le (hat.trans hR)
  exact ⟨G a,⟨P.fixed ha₀ (hat.trans hR) ha',(mul_pos (zero_lt_one.trans P.expand) ha₀).trans_le h₁,
    h₂.trans (by rw [mul_comm]; exact ((lt_div_iff₀ P.Kpos).mp hlt).le)⟩,h₁⟩

/-- From one actual missing point `s`, the complement meets every lower band.
The infimum argument is just repeated single-step pullback. -/
lemma Patch.band_compl (P : Patch A G R l K c) {s t : ℝ} (hs : s ∉ A) (hR : s ≤ R)
    (ht : 0 < t) (hts : t ≤ s) : Band Aᶜ K t := by
  by_contra hn
  let S := Aᶜ ∩ Icc t s
  have hsS : s ∈ S := ⟨hs,hts,le_rfl⟩
  have hb : BddBelow S := ⟨t,fun _ h => h.2.1⟩
  have hm : 0 < sInf S := ht.trans_le (le_csInf ⟨s,hsS⟩ (fun _ h => h.2.1))
  have h : l * sInf S ≤ sInf S := by
    apply le_csInf ⟨s,hsS⟩
    rintro a ⟨ha,hta,has⟩
    obtain ⟨v,hv,hva,hG⟩ := P.pre (ht.trans_le hta) (has.trans hR)
    have hvout : v ∉ A := fun h => ha (hG ▸ P.fixed hv (hva.trans (has.trans hR)) h)
    obtain ⟨hv₁,hv₂⟩ := P.bounds hv.le (hva.trans (has.trans hR)); rw [hG] at hv₁ hv₂
    have htv : t/K ≤ v := (div_le_iff₀ P.Kpos).mpr (by simpa [mul_comm] using hta.trans hv₂)
    have hvt : t < v := lt_of_not_ge (fun h => hn ⟨v,hvout,htv,h⟩)
    have hvS : v ∈ S := ⟨hvout,hvt.le,hva.trans has⟩
    exact (mul_le_mul_of_nonneg_left (csInf_le hb hvS) (zero_lt_one.trans P.expand).le).trans hv₁
  nlinarith only [h,mul_pos (sub_pos.mpr P.expand) hm]

lemma band_frontier {S : Set ℝ} {K t : ℝ} (ha : Band S K t) (hb : Band Sᶜ K t) :
    Band (frontier S) K t := by
  obtain ⟨a,ha,hat⟩ := ha; obtain ⟨b,hb,hbt⟩ := hb
  obtain ⟨y,hy,hy'⟩ := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := t/K) (b := t))
    (closure S) (closure Sᶜ) isClosed_closure isClosed_closure
    (fun x _ => by by_cases h : x ∈ S; exact Or.inl (subset_closure h); exact Or.inr (subset_closure h))
    ⟨a,hat,subset_closure ha⟩ ⟨b,hbt,subset_closure hb⟩
  exact ⟨y,(by rw [frontier_eq_closure_inter_closure]; exact hy'),hy⟩

end
end HNSel.Dilation
