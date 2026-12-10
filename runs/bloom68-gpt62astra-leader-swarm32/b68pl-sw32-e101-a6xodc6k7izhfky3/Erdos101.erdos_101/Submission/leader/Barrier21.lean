import Mathlib

/-! Incidence-mass barriers and finite positive-rank catalogs. All asymptotics
    here refer to the *index* of the geometric sequence of observation radii. -/
namespace Erdos101.PositiveRank

open Filter
noncomputable section

/-- A mask with strictly positive normalized upper incidence density. -/
def Positive (a : ℕ → ℝ) := ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n : ℕ in atTop, δ ≤ a n

/-- `slow` is automatic for any monotone raw count at radii growing by at
    most √2. `jump` is the separated-drift rich-pair estimate with mixed
    events and bad nodes removed. Its uniformity in the mask is essential. -/
structure Barrier {H : Type*} (F : H → ℕ → ℝ) (τ : ℝ) : Prop where
  top_pos : 0 < τ
  slow (h n) : F h n ≤ 2*F h (n+1)
  jump : ∀ δ : ℝ, 0 < δ → δ ≤ τ → ∀ᶠ n : ℕ in atTop, ∀ h, δ ≤ F h (n+1) → 8*δ ≤ F h n

namespace Barrier
variable {H : Type*} {F : H → ℕ → ℝ} {τ : ℝ} (B : Barrier F τ)
include B

/-- A high count at a single sufficiently late index persists at ALL larger
    indices, simultaneously for arbitrary (even nonstationary) masks. -/
lemma persists {δ : ℝ} (hd : 0 < δ) (ht : δ ≤ τ) :
    ∀ᶠ n : ℕ in atTop, ∀ h, δ ≤ F h n → ∀ m ≥ n, δ ≤ F h m := by
  obtain ⟨b,hb⟩ := (B.jump δ hd ht).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (b+1)] with n hn h hh m hm
  induction m, hm using Nat.le_induction with
  | base => exact hh
  | succ j hj ih =>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have h' := hb u (by omega) h ih
    linarith only [h',B.slow h u,B.slow h (u+1),hd]

lemma eventual_of_frequent {h : H} {δ : ℝ} (hd : 0 < δ) (ht : δ ≤ τ)
    (hf : ∃ᶠ n : ℕ in atTop, δ ≤ F h n) : ∀ᶠ n : ℕ in atTop, δ ≤ F h n := by
  obtain ⟨n,hn,hp⟩ := (hf.and_eventually (B.persists hd ht)).exists
  exact eventually_atTop.mpr ⟨n,hp h hn⟩

/-- Without a mask-dependent rate: all nonpositive masks become uniformly
    sparse. This is stronger than each individual upper density vanishing. -/
lemma uniform_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ h, ¬Positive (F h) → F h n < δ := by
  let d := min δ τ
  have hdp : 0 < d := lt_min hd B.top_pos
  filter_upwards [B.persists hdp (min_le_right _ _)] with n hp h hn
  by_contra! h'
  exact hn ⟨d,hdp,(eventually_atTop.mpr ⟨n,hp h ((min_le_left _ _).trans h')⟩).frequently⟩

/-- A universal incidence lower bound for *every* positive mask, irrespective
    of how small its initial positive density witness was. -/
lemma floor_of_positive {h : H} (hp : Positive (F h)) : ∀ᶠ n : ℕ in atTop, τ ≤ F h n := by
  obtain ⟨δ,hd,hf⟩ := hp
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually_ge_atTop (τ/δ)).exists
  have hb (j : ℕ) : τ/2^j ≤ τ := div_le_self B.top_pos.le (one_le_pow₀ (by norm_num))
  have hr (j : ℕ) : 0 < τ/2^j := by positivity [B.top_pos]
  have hlift (j : ℕ) : (∀ᶠ n : ℕ in atTop, τ/2^j ≤ F h n) → ∀ᶠ n : ℕ in atTop, τ ≤ F h n := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro small; apply ih
      have hs := (tendsto_add_atTop_nat 1).eventually small
      filter_upwards [hs,B.jump _ (hr (j+1)) (hb _)] with n hn hg
      have hbig := hg h hn
      have hid : τ/2^j = 2*(τ/2^(j+1)) := by rw [pow_succ]; ring
      linarith only [hid,hbig,hr (j+1)]
  apply hlift k (B.eventual_of_frequent (hr k) (hb k) ?_)
  have hu := (div_le_iff₀ hd).mp hk
  exact hf.mono (fun n hn => ((div_le_iff₀ (show 0 < (2:ℝ)^k by positivity)).mpr (by linarith only [hu])).trans hn)

/-- Because the inward jump is itself uniform, transporting an arbitrarily
    late floor witness back to any fixed sufficiently large index removes
    even the horizon dependence on the *positive mask*. -/
lemma uniform_floor : ∀ᶠ n : ℕ in atTop, ∀ h, Positive (F h) → τ ≤ F h n := by
  obtain ⟨m,hm⟩ := (B.jump _ B.top_pos le_rfl).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop m] with n hn h hh
  by_contra! hlow
  have small (j : ℕ) (hj : n ≤ j) : F h j < τ := by
    induction j, hj using Nat.le_induction with
    | base => exact hlow
    | succ j hj ih => by_contra! hc; have hp := hm j (hn.trans hj) h hc; linarith [B.top_pos]
  obtain ⟨j,hj₁,hj₂⟩ := ((eventually_ge_atTop n).and (B.floor_of_positive hh)).exists
  exact hj₂.not_gt (small j hj₁)

/-- This is the countable heavy-family API: one floor and one sparsity
    horizon work simultaneously over both positive and nonpositive masks. -/
theorem stable {t : ℝ} (ht : 0 < t) : ∀ᶠ n : ℕ in atTop, ∀ h,
    (Positive (F h) → τ ≤ F h n) ∧ (¬Positive (F h) → F h n < t) := by
  filter_upwards [B.uniform_floor,B.uniform_small ht] with n h₁ h₂ h
  exact ⟨h₁ h,h₂ h⟩

end Barrier

/-- Pure scalar form of the inward collision estimate. Here `out` is already
    normalized by the *larger* disk, `m` is the frequent inner label count
    in units of the inner radius; `u` is mixed+bad in units of inner area. -/
lemma boost8 {out inn m u σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (htop : δ ≤ σ^2/2048)
    (hrare : u ≤ δ/8) (hm : 0 ≤ m) (hc : out ≤ 4*(u+m^2)) (hw : (σ/2)*m ≤ inn)
    (hot : δ ≤ out) : 8*δ ≤ inn := by
  have hx : δ/8 ≤ m^2 := by linarith
  by_contra! hlow
  have hlt : ((σ/2)*m)^2 < (8*δ)^2 := sq_lt_sq' (by nlinarith only [mul_nonneg hσ.le hm,hδ]) (hw.trans_lt hlow)
  nlinarith only [hlt,mul_le_mul_of_nonneg_left hx (sq_nonneg σ),
    mul_le_mul_of_nonneg_right htop hδ.le]

/-- Exact raw-count consumer of the finite `count_outer`, `near_weight`
    inequalities. `loss` counts exceptional+mixed outer marks, `many` counts
    the inner frequent IN labels. Input masks are unrestricted in cardinality.
    Never assumes a priori sparsity of the actual hyperplane masks. -/
theorem stable_counts {H : Type*} (σ : ℝ) (hσ : 0 < σ)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hmono : Monotone r) (hstep : ∀ n, r (n+1)^2 ≤ 2*r n^2)
    (A loss many : H → ℕ → ℕ) (incr : ∀ h n, A h n ≤ A h (n+1))
    (count_outer : ∀ᶠ n : ℕ in atTop, ∀ h, A h (n+1) ≤ 4*(loss h n + many h n^2))
    (near_weight : ∀ᶠ n : ℕ in atTop, ∀ h, (σ*r n/2)* (many h n) ≤ (A h n:ℝ))
    (rare : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ h, ((loss h n):ℝ) ≤ δ*r n^2) :
    Barrier (fun h n => ((A h n):ℝ)/r n^2) (σ^2/2048) := by
  constructor
  · positivity
  · intro h n
    have hA : (A h n:ℝ) ≤ A h (n+1) := Nat.cast_le.mpr (incr h n)
    apply (div_le_div_of_nonneg_right hA (sq_nonneg _)).trans
    rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos (hr _)) (sq_pos_of_pos (hr _))]
    nlinarith only [mul_le_mul_of_nonneg_left (hstep n) (Nat.cast_nonneg (α:=ℝ) (A h (n+1)))]
  · intro δ hδ ht
    filter_upwards [rare (δ/8) (by positivity),count_outer,near_weight] with n hN cout weight h hout
    have hpos := sq_pos_of_pos (hr n)
    have hrs : r n^2 ≤ r (n+1)^2 := by gcongr <;> first | exact hmono (by omega) | positivity [hr n]
    have hc : (A h (n+1):ℝ) ≤ 4*((loss h n:ℝ)+(many h n:ℝ)^2) := by exact_mod_cast cout h
    have hx : (A h (n+1):ℝ)/r (n+1)^2 ≤ (A h (n+1):ℝ)/r n^2 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hrs
    apply boost8 hσ hδ ht (m:=(many h n:ℝ)/r n) (u:=(loss h n:ℝ)/r n^2) _ (by positivity [hr n]) _ _ (hout.trans hx)
    · exact (div_le_iff₀ hpos).mpr (hN h)
    · rw [div_pow, ←add_div, mul_div_assoc', div_le_div_iff_of_pos_right hpos]; exact hc
    · rw [mul_div_assoc', div_le_div_iff₀ (hr _) hpos]
      have hl := mul_le_mul_of_nonneg_right (weight h) (hr n).le
      nlinarith only [hl]


/-- Upper-density positivity is invariant under fixed recentering: each disk
    about either center lies in the adjacent enlarged disk of the other.
    One only needs two shift-one inequalities, never a pointwise shell count. -/
lemma positive_transport {f g : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hf : ∀ᶠ n : ℕ in atTop, f n ≤ C*g (n+1)) (hp : Positive f) : Positive g := by
  obtain ⟨δ,hd,hF⟩ := hp
  refine ⟨δ/C,div_pos hd hC,frequently_atTop.mpr ?_⟩
  intro n
  obtain ⟨m,hm,hf',hest⟩ := frequently_atTop.mp (hF.and_eventually hf) n
  exact ⟨m+1,by omega,(div_le_iff₀ hC).mpr (by linarith only [hf',hest])⟩

end
end Erdos101.PositiveRank
