import Submission.E138.TaylorCover
import Submission.E138.FineCap
import Submission.E138.Sparse

/-! # A cover of the fitting blocks with a short coarse return

The five schedules in a code predict the coarse trace, patch, checksum, and
two scalar bins. Only the last two are approximate. We filter *after* decoding:
a predictor need not itself have small fibers, but must be near some word that does.
-/

namespace E138
open Filter ModPath
noncomputable section

namespace ShortRows

variable {m k : ℕ}

/-- Coarse word, exact patch and checksum words, and two scalar predictors. -/
abbrev Code (m k : ℕ) := (Fin k → Fin m → ℤ) × (Fin k → Fin m → ℤ) ×
  (Fin k → ℤ) × (Fin k → ℤ) × (Fin k → ℤ)

def codes (P : FinePair m) (q : Fin m → ℕ) (M : ℕ) (F G : Finset (Fin k → ℤ)) :
    Finset (Code m k) :=
  coarseWords m k M ×ˢ (coarseWords m k (FineCap.L P) ×ˢ
    (Checksum.slowCover k (maxPeriod q) q (wrapWords m k) ×ˢ (F ×ˢ G)))

def decode (D : (Fin m → ℤ) → Bool) : Code m k → Sparse.Row m k
  | (a, patch, t, f, g) => (D ∘ a, fun i => packKey (patch i) (t i) (f i) (g i))

/-- Exactly the short-row condition used by `eventually_sparseMask`. -/
def Admissible (u : Sparse.Row m k) : Prop :=
  ∃ w, (∀ i, Nearby (w i) (u.2 i)) ∧ Sparse.CapTwo w

def family (P : FinePair m) (q : Fin m → ℕ) (M : ℕ) (F G : Finset (Fin k → ℤ))
    (D : (Fin m → ℤ) → Bool) : Finset (Sparse.Row m k) := by
  classical
  exact ((codes P q M F G).image (decode D)).filter Admissible

theorem admissible_of_mem {P : FinePair m} {q : Fin m → ℕ} {M : ℕ} {F G : Finset (Fin k → ℤ)}
    {D : (Fin m → ℤ) → Bool} {u : Sparse.Row m k} (hu : u ∈ family P q M F G D) : Admissible u := by
  classical
  exact (Finset.mem_filter.mp hu).2

/-- A fitting short-return block survives the filter: its own fine keys
realize the predictor and already have fibers of size at most two. -/
theorem covers_fitting {A γ s : ℝ} (P : FinePair m) {q : Fin m → ℕ} (H : Setup q k A γ s)
    (hQ : 0 < maxPeriod q) {F G : Finset (Fin k → ℤ)}
    (hF : TaylorCover.Covers P.F s (FineCap.c P / (maxPeriod q : ℝ)^2) F)
    (hG : TaylorCover.Covers P.G s (FineCap.c P / (maxPeriod q : ℝ)^2) G)
    (D : (Fin m → ℤ) → Bool) {x d : ℕ} (hd : 0 < d)
    (hfit : ∀ i : Fin k, x+i.val*d < ⌈Real.exp (A*k)⌉₊)
    (hret : ¬ NoShort k.sqrt (coarseWord q k (sides s k) x d)) :
    ∃ p : Fin k → FineKey m, (D ∘ coarseWord q k (sides s k) x d, p) ∈ family P q (sides s k) F G D ∧
      ∀ i : Fin k, Nearby (FineCap.fineKey P k q (x+(i.val:ℤ)*d)) (p i) := by
  classical
  let a := coarseWord q k (sides s k) x d
  let y (i : Fin k) : ℤ := x+(i.val:ℤ)*d
  let w (i : Fin k) := FineCap.fineKey P k q (y i)
  let z (i : Fin k) := site q (rectifier k) (y i)
  have ha : a ∈ coarseWords m k (sides s k) := by
    dsimp only [a]
    rw [coarseWord_eq_cellWord q (sides_pos s k)]
    exact cellWord_mem_coarseWords H.two_le_k H.two_le_sides _ _
  have hpatch := FineCap.patch_mem_coarseWords P H.two_le_k q x d
  obtain ⟨e, _, hv, ht, v, hmem, hwrap⟩ := H.short_return hret
  have hq (j : Fin m) := (H.prime j).pos
  have hsum : Checksum.word z ∈ Checksum.slowCover k (maxPeriod q) q (wrapWords m k) :=
    Checksum.word_mem_slowCover (lt_of_lt_of_le (by decide : 0 < 2) H.two_le_k) hQ (le_maxPeriod q)
      (show Checksum.InBox q (site q (rectifier k) x) from fun j => digit_mem (hq j) ..)
      ht ⟨v, hmem, hwrap⟩
  obtain ⟨f, hf, hf'⟩ := hF.point_of_wrap P.perF hq hv hwrap
  obtain ⟨g, hg, hg'⟩ := hG.point_of_wrap P.perG hq hv hwrap
  let code : Code m k := (a, fun i => (w i).1, Checksum.word z, f, g)
  have hc : code ∈ codes P q (sides s k) F G := by
    simp only [code, codes, Finset.mem_product]
    exact ⟨ha, hpatch, hsum, hf, hg⟩
  have hnear (i : Fin k) : Nearby (w i) ((decode D code).2 i) := ⟨rfl, rfl, hf' i, hg' i⟩
  have hcap : Sparse.CapTwo w := FineCap.cap P H hd hfit
  refine ⟨(decode D code).2, ?_, hnear⟩
  change decode D code ∈ family P q (sides s k) F G D
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨code, hc, rfl⟩, w, hnear, hcap⟩

theorem card_family_le_codes (P : FinePair m) (q : Fin m → ℕ) (M : ℕ) (F G : Finset (Fin k → ℤ))
    (D : (Fin m → ℤ) → Bool) : (family P q M F G D).card ≤ (codes P q M F G).card := by
  classical
  unfold family
  exact (Finset.card_filter_le ..).trans Finset.card_image_le

/-- All factors independent of the block length and the periods. -/
def overhead (P : FinePair m) (cF cG : ℕ) : ℕ :=
  8^m * (8*(FineCap.L P)^2)^m * (2*200^m) * cF * cG

/-- Only the coarse chart costs a power of `M`. The checksum costs two powers
of the maximum period and the Taylor schedules cost `2*(J+1)` each. -/
theorem card_codes (P : FinePair m) (q : Fin m → ℕ) (M J : ℕ) {F G : Finset (Fin k → ℤ)}
    {cF cG : ℕ} (hF : F.card ≤ cF * (maxPeriod q)^(2*(J+1)))
    (hG : G.card ≤ cG * (maxPeriod q)^(2*(J+1))) :
    (codes P q M F G).card ≤ overhead P cF cG * (k+1)^(11*m) * (maxPeriod q)^(2+4*(J+1)) * M^(2*m) := by
  have hc : (coarseWords m k M).card ≤ 8^m*(k+1)^(3*m)*M^(2*m) := calc
    _ ≤ (8*k^3*M^2)^m := card_coarseWords ..
    _ = 8^m*k^(3*m)*M^(2*m) := by simp only [mul_pow, pow_mul]
    _ ≤ _ := by gcongr; exact Nat.le_succ k
  have hp : (coarseWords m k (FineCap.L P)).card ≤ (8*(FineCap.L P)^2)^m * (k+1)^(3*m) :=
    (FineCap.card_patchWords P k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) _))
  have hs := Checksum.card_slowCover (Q := maxPeriod q) q _ (card_wrapWords m k)
  have hk : (k+1)^(11*m) = (k+1)^(3*m) * ((k+1)^(3*m) * (k+1)^(5*m)) := by
    rw [show 11*m = 3*m+(3*m+5*m) by omega, pow_add, pow_add]
  have hQ : (maxPeriod q)^(2+4*(J+1)) = (maxPeriod q)^2 *
      ((maxPeriod q)^(2*(J+1)) * (maxPeriod q)^(2*(J+1))) := by
    rw [show 4*(J+1) = 2*(J+1)+2*(J+1) by omega, pow_add, pow_add]
  simp only [codes, Finset.card_product]
  refine (Nat.mul_le_mul hc (Nat.mul_le_mul hp (Nat.mul_le_mul hs (Nat.mul_le_mul hF hG)))).trans_eq ?_
  rw [hk, hQ, overhead]
  ac_rfl

end ShortRows

/-- For any coarse coloring, all fitting positive-step blocks with a short
coarse return are covered by a single family within the short-row budget. -/
theorem eventually_shortRows {A b f θ γ : ℝ} {m : ℕ} (r : ModPath.Rates A b f θ γ m) (P : FinePair m) :
    ∀ᶠ k : ℕ in atTop, ∀ q : Fin m → ℕ, ModPath.Setup q k A γ (θ*γ) →
      ∀ D : (Fin m → ℤ) → Bool, ∃ S : Finset (Sparse.Row m k),
        (S.card : ℝ) ≤ Real.exp ((f/2)*k) ∧
        (∀ u ∈ S, ∃ w, (∀ i, Nearby (w i) (u.2 i)) ∧ Sparse.CapTwo w) ∧
        ∀ (x d : ℕ), 0 < d → (∀ i : Fin k, x+i.val*d < ⌈Real.exp (A*k)⌉₊) →
          ¬ NoShort k.sqrt (coarseWord q k (sides (θ*γ) k) x d) →
          ∃ p : Fin k → FineKey m, (D ∘ coarseWord q k (sides (θ*γ) k) x d, p) ∈ S ∧
            ∀ i : Fin k, Nearby (FineCap.fineKey P k q (x+(i.val:ℤ)*d)) (p i) := by
  have hs := mul_pos r.theta_pos r.gamma_pos
  obtain ⟨cF, hF⟩ := TaylorCover.eventually_cover P.smoothF (taylorOrder θ) hs (FineCap.c_pos P) r.order_margin
  obtain ⟨cG, hG⟩ := TaylorCover.eventually_cover P.smoothG (taylorOrder θ) hs (FineCap.c_pos P) r.order_margin
  let C := ShortRows.overhead P cF cG
  filter_upwards [hF, hG, r.eventually_joint_price (Nat.cast_nonneg (α := ℝ) C) (11*m)] with k hkF hkG hprice
  intro q H D
  let Q := maxPeriod q
  have hQ : 0 < Q := (H.prime ⟨0, r.dim_pos⟩).pos.trans_le (le_maxPeriod q _)
  obtain ⟨F, hCF, hcovF⟩ := hkF Q hQ H.maxPeriod_upper
  obtain ⟨G, hCG, hcovG⟩ := hkG Q hQ H.maxPeriod_upper
  refine ⟨ShortRows.family P q (sides (θ*γ) k) F G D, ?_, fun _ hu => ShortRows.admissible_of_mem hu, ?_⟩
  · have hnat := (ShortRows.card_family_le_codes P q (sides (θ*γ) k) F G D).trans
      (ShortRows.card_codes P q _ (taylorOrder θ) hCF hCG)
    apply le_trans _ (hprice Q (Nat.cast_nonneg Q) H.maxPeriod_upper).le
    exact_mod_cast hnat
  · intro x d hd hfit hret
    exact ShortRows.covers_fitting P H hQ hcovF hcovG D hd hfit hret

end
end E138
