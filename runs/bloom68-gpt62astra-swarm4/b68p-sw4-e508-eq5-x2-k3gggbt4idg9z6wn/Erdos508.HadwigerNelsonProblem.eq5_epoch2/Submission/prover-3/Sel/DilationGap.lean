import Submission.Sel.DilationBands

/-! Pull back a hole first at zero and then at a moving frontier center. The
second pullback extends the first one by a fixed fraction of its width. The
resulting gain dominates the arbitrarily small variation of secant slopes. -/
namespace HNSel.Dilation
open Set
noncomputable section

/-- A closed, positive-length interval of missing points below a cap `s`. -/
structure Hole (A : Set ℝ) (s a b : ℝ) : Prop where
  pos : 0 < a
  lt : a < b
  cap : b ≤ s
  miss : Icc a b ⊆ Aᶜ

/-- Fraction of a center displacement available for extending a pullback. -/
def shift (l : ℝ) := (l-1)/l

private lemma shift_bounds {l : ℝ} (hl : 1 < l) :
    0 < shift l ∧ shift l < 1 ∧ shift l ≤ l-1 ∧ l*(1-shift l) = 1 := by
  have hl₀ := zero_lt_one.trans hl
  unfold shift
  refine ⟨div_pos (sub_pos.mpr hl) hl₀,(div_lt_one hl₀).mpr (by linarith),
    (div_le_iff₀ hl₀).mpr ?_,?_⟩
  · nlinarith only [sq_nonneg (l-1)]
  · field_simp; ring

variable {A : Set ℝ} {G : ℝ → ℝ} {R l K c : ℝ}

/-- If `[a,b]` is missing, choose `G u = a, G v = b` and a frontier center
`y` comparable to `c*(v-u)`. All of `[u,v+shift l*y]` then misses `A`.
The bound below compares the new and old *relative* widths. -/
lemma Patch.enlarge (P : Patch A G R l K c) {s a b p H : ℝ}
    (hs : s ≤ R) (hf : ∀ t > 0, t ≤ s → Band (frontier A) K t)
    (hp : 0 < p) (hH : 0 < H) (fine : Secants G s p H) (gap : Hole A s a b) :
    ∃ u w, Hole A s u w ∧
      ((1+shift l*c/K)*p/H)*((b-a)/a) ≤ (w-u)/u := by
  have ha := gap.pos; have hab := gap.lt; have hb := ha.trans hab
  have hbR := gap.cap.trans hs
  obtain ⟨u,hu,hua,hGu⟩ := P.pre ha (hab.le.trans hbR)
  obtain ⟨v,hv,hvb,hGv⟩ := P.pre hb hbR
  have huv : u < v := lt_of_not_ge fun hvu => hab.not_ge (hGu ▸ hGv ▸ P.mono hv.le hvu (hua.trans (hab.le.trans hbR)))
  let k := shift l
  obtain ⟨hk,hk₁,hkl,hke⟩ := shift_bounds P.expand
  have hw := sub_pos.mpr huv
  have hcv : c*(v-u) ≤ v := by nlinarith only [mul_le_mul_of_nonneg_right P.cone_le hw.le,hu.le]
  obtain ⟨y,hyF,hy₁,hy₂⟩ := hf (c*(v-u)) (mul_pos P.cone_pos hw) (hcv.trans (hvb.trans gap.cap))
  have hy : 0 ≤ y := (div_pos (mul_pos P.cone_pos hw) P.Kpos).le.trans hy₁
  have hyw : y ≤ v-u := hy₂.trans (by simpa using mul_le_mul_of_nonneg_right P.cone_le hw.le)
  have hyv := hy₂.trans hcv
  have hwcap : v + k*y ≤ b := by
    have h := (P.bounds hv.le (hvb.trans hbR)).1; rw [hGv] at h
    nlinarith only [h,mul_le_mul hkl hyv hy (sub_pos.mpr P.expand).le]
  have hky : 0 ≤ k*y := mul_nonneg hk.le hy
  have hwlt : u < v+k*y := by linarith
  refine ⟨u,v+k*y,⟨hu,hwlt,hwcap.trans gap.cap,?_⟩,?_⟩
  · rintro z ⟨huz,hzw⟩ hzA
    have hz := hu.trans_le huz
    have hzR := hzw.trans (hwcap.trans hbR)
    by_cases hzv : z ≤ v
    · have hmem : G z ∈ Icc a b := ⟨hGu ▸ P.mono hu.le huz hzR,hGv ▸ P.mono hz.le hzv (hvb.trans hbR)⟩
      exact gap.miss hmem (P.fixed hz hzR hzA)
    · have hvz := le_of_lt (lt_of_not_ge hzv)
      have hux : u ≤ z-y := by linarith
      have hxv : z-y ≤ v := by nlinarith only [hzw,mul_le_mul_of_nonneg_right hk₁.le hy]
      have h₁ := P.mono hu.le hux (hxv.trans (hvb.trans hbR)); rw [hGu] at h₁
      have h₂ := (P.sec (hu.le.trans hux) hxv (hvb.trans hbR)).1; rw [hGv] at h₂
      have h₃ : (1-k)*y ≤ v-(z-y) := by linarith only [hzw]
      have h₄ : y ≤ l*(v-(z-y)) := calc
        y = (l*(1-k))*y := by rw [hke,one_mul]
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₃ (zero_lt_one.trans P.expand).le
      have hmem : y+G (z-y) ∈ Icc a b := ⟨by linarith,by linarith⟩
      apply gap.miss hmem
      exact P.move hy hz hzR (hy₂.trans (mul_le_mul_of_nonneg_left (by linarith) P.cone_pos.le)) hyF hzA
  · have hfine := (fine hu.le huv.le (hvb.trans gap.cap)).2; rw [hGu,hGv] at hfine
    have hbase := (fine (u := 0) le_rfl hu.le (hua.trans (hab.le.trans gap.cap))).1
    rw [hGu,P.zero,sub_zero,sub_zero] at hbase
    have hratio : p/H*((b-a)/a) ≤ (v-u)/u := calc
      p/H*((b-a)/a) = ((b-a)/H)*(p/a) := by ring
      _ ≤ (v-u)*(1/u) := mul_le_mul ((div_le_iff₀ hH).mpr (by linarith only [hfine]))
        ((div_le_div_iff₀ ha hu).mpr (by linarith only [hbase])) (div_pos hp ha).le hw.le
      _ = _ := by ring
    have hgain : (1+k*c/K)*(v-u) ≤ v+k*y-u := calc
      (1+k*c/K)*(v-u) = (v-u)+k*(c*(v-u)/K) := by ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hy₁ hk.le]
    have he : 0 ≤ 1+k*c/K := by have := P.cone_pos; have := P.Kpos; positivity
    calc ((1+k*c/K)*p/H)*((b-a)/a) = (1+k*c/K)*(p/H*((b-a)/a)) := by ring
         _ ≤ (1+k*c/K)*((v-u)/u) := mul_le_mul_of_nonneg_left hratio he
         _ = ((1+k*c/K)*(v-u))/u := by ring
         _ ≤ _ := div_le_div_of_nonneg_right hgain hu.le

/-- With sufficiently close fine secant constants there are no holes. -/
lemma Patch.no_hole (P : Patch A G R l K c) (acc : RightAcc A) {a b p H : ℝ}
    (hbR : b ≤ R) (hp : 0 < p) (hH : 0 < H) (fine : Secants G b p H)
    (gain : 1 < (1+shift l*c/K)*p/H) (seed : Hole A b a b) : False := by
  let S : Set ℝ := {r | ∃ x z, Hole A b x z ∧ r = (z-x)/x}
  have hsout : b ∉ A := seed.miss (right_mem_Icc.mpr seed.lt.le)
  have hf (t : ℝ) (ht : 0 < t) (htb : t ≤ b) : Band (frontier A) K t :=
    band_frontier (P.band_A acc ht (htb.trans hbR)) (P.band_compl hsout hbR ht htb)
  have hb : BddAbove S := by
    refine ⟨K,?_⟩
    rintro r ⟨x,z,gap,rfl⟩
    obtain ⟨u,hu,hu₁,hu₂⟩ := P.band_A acc (gap.pos.trans gap.lt) (gap.cap.trans hbR)
    have hux : u < x := lt_of_not_ge fun h => gap.miss ⟨h,hu₂⟩ hu
    have h := (div_le_iff₀ P.Kpos).mp hu₁
    apply (div_le_iff₀ gap.pos).mpr
    nlinarith only [h,mul_le_mul_of_nonneg_right hux.le P.Kpos.le,gap.pos.le]
  apply no_amplification (S := S) gain hb ⟨(b-a)/a,⟨a,b,seed,rfl⟩,div_pos (sub_pos.mpr seed.lt) seed.pos⟩
  rintro r ⟨x,z,gap,rfl⟩
  obtain ⟨u,w,hgap,hg⟩ := P.enlarge hbR hf hp hH fine gap
  exact ⟨(w-u)/u,⟨u,w,hgap,rfl⟩,hg⟩

end
end HNSel.Dilation
