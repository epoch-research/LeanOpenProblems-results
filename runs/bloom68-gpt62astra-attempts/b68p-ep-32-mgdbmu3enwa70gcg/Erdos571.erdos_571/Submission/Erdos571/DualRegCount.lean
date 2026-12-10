import Submission.Erdos571.DensifyCount

/-! Ordered-edge estimates for regularization on actual vertex sets.
`mass G X X` counts each edge of the induced graph twice. -/
namespace E571Work.Dual.Reg
open E571Work.Densify Finset SimpleGraph
noncomputable section
open scoped Classical
variable {V : Type*} (G : SimpleGraph V)

/-- Degree into the indicated set, including when the vertex lies outside it. -/
abbrev degIn (T : Finset V) (x : V) : ℝ := (nb G T x).card

lemma sum_degIn (S T : Finset V) : (∑ x ∈ S, degIn G T x) = mass G S T := by
  simp only [degIn, card_nb, mass]

lemma degIn_mono {S T : Finset V} (h : S ⊆ T) (x : V) : degIn G S x ≤ degIn G T x := by
  exact_mod_cast card_le_card (show nb G S x ⊆ nb G T x from fun _ hy ↦
    (mem_nb G).mpr ⟨h ((mem_nb G).mp hy).1, ((mem_nb G).mp hy).2⟩)

lemma mass_mono {A B S T : Finset V} (ha : A ⊆ S) (hb : B ⊆ T) :
    mass G A B ≤ mass G S T := by
  rw [← sum_degIn, ← sum_degIn]
  exact (sum_le_sum (fun x _ ↦ degIn_mono G hb x)).trans
    (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ ↦ Nat.cast_nonneg _))

private lemma mass_split {S X : Finset V} (hS : S ⊆ X) (T : Finset V) :
    mass G (X \ S) T + mass G S T = mass G X T := by
  simp only [mass, sum_sdiff hS]

/-- Removing `S` costs at most twice its incident ordered mass. -/
lemma mass_remove {X S : Finset V} (hS : S ⊆ X) :
    mass G X X ≤ mass G (X \ S) (X \ S) + 2 * mass G S X := by
  have h₁ := mass_split G hS X
  have h₂ := mass_split G hS (X \ S)
  rw [mass_comm G X (X \ S)] at h₂
  linarith only [h₁, h₂, mass_mono G (Subset.rfl (s := S)) (sdiff_subset (s := X) (t := S))]

/-- Positive surplus over `2*d` times the order survives peeling every
vertex of degree less than `d`, so the result cannot be empty. -/
lemma peel (d : ℝ) (A : Finset V) (h : 2*d*A.card < mass G A A) :
    ∃ T ⊆ A, T.Nonempty ∧ ∀ x ∈ T, d ≤ degIn G T x := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hne : A.Nonempty := by
      by_contra! hA
      simp [hA, mass] at h
    by_cases hall : ∀ x ∈ A, d ≤ degIn G A x
    · exact ⟨A, Subset.rfl, hne, hall⟩
    push Not at hall
    obtain ⟨x,hx,hbad⟩ := hall
    have hloss := mass_remove G (singleton_subset_iff.mpr hx)
    rw [sdiff_singleton_eq_erase, show mass G {x} A = degIn G A x by
      rw [← sum_degIn, sum_singleton]] at hloss
    have hc : ((A.erase x).card : ℝ) + 1 = A.card := by exact_mod_cast card_erase_add_one hx
    obtain ⟨T,hT,ht,hdeg⟩ := ih _ (erase_ssubset hx) (by
      linarith only [h, hloss, hbad, congrArg ((2*d) * ·) hc])
    exact ⟨T, hT.trans (erase_subset ..), ht, hdeg⟩

/-- Cutoff in units of the average degree. At this scale the density gain
from restricting to a small set pays for all constant-factor losses. -/
def scale (β : ℝ) : ℝ := (16 : ℝ) ^ β⁻¹

lemma one_le_scale {β : ℝ} (hβ : 0 < β) : 1 ≤ scale β :=
  Real.one_le_rpow (by norm_num) (inv_nonneg.mpr hβ.le)

private lemma scale_pow {β : ℝ} (hβ : 0 < β) : scale β ^ β = 16 := by
  rw [scale, ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hβ.ne', Real.rpow_one]

/-- In a normalized-density maximizer, a set of at most `m / scale β`
vertices accounts for at most a quarter of the ordered edge mass. Sample
another set of *its own size* from the whole maximizer. The two sets need
not be disjoint: all ordered edges between them lie in their union. -/
private lemma small_incident {β ρ : ℝ} (hβ : 0 < β) (h₁ : β ≤ 1) (hρ : 0 ≤ ρ)
    {S X : Finset V} (hS : S ⊆ X) (hX : X.Nonempty)
    (hk : scale β * S.card ≤ X.card)
    (hmax : ∀ Z ⊆ X, mass G Z Z ≤ ρ * (Z.card : ℝ)^(1+β)) :
    mass G S X ≤ (ρ * (X.card : ℝ)^β / 4) * X.card := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [mass, sum_empty]; positivity
  let k : ℝ := S.card
  let m : ℝ := X.card
  have hk₀ : 0 < k := by dsimp only [k]; exact_mod_cast card_pos.mpr hne
  have hm : 0 < m := by dsimp only [m]; exact_mod_cast card_pos.mpr hX
  obtain ⟨T,hT,ht,havg⟩ := select_mean X (degIn G S) (mass G X S / m) S.card
    (card_le_card hS) (by rw [sum_degIn]; exact (div_mul_cancel₀ _ hm.ne').le)
  rw [sum_degIn] at havg
  have hz : ((T ∪ S).card : ℝ) ≤ 2*k := calc
    _ ≤ (T.card : ℝ) + S.card := by exact_mod_cast card_union_le T S
    _ = _ := by rw [ht]; dsimp only [k]; ring
  have hL := (one_le_scale hβ).trans' zero_le_one
  have hp : 16*k^β ≤ m^β := calc
    _ = (scale β * k)^β := by rw [Real.mul_rpow hL hk₀.le, scale_pow hβ]
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hL hk₀.le) hk hβ.le
  have htwo : (2:ℝ)^(1+β) ≤ 4 := calc
    _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by norm_num
  have hpow : (2*k)^(1+β) ≤ (m^β / 4)*k := calc
    _ = ((2:ℝ)^(1+β)*k^β)*k := by
      rw [Real.mul_rpow (by norm_num) hk₀.le, show k^(1+β) = k^β*k by
        rw [add_comm, Real.rpow_add_one hk₀.ne']]; ring
    _ ≤ (4*k^β)*k := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hp]) hk₀.le
  have hmass : mass G T S ≤ (ρ*m^β/4)*k := calc
    _ ≤ mass G (T ∪ S) (T ∪ S) := mass_mono G subset_union_left subset_union_right
    _ ≤ ρ * ((T ∪ S).card : ℝ)^(1+β) := hmax _ (union_subset hT hS)
    _ ≤ ρ * ((m^β/4)*k) := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (Nat.cast_nonneg _) hz (by linarith)).trans hpow) hρ
    _ = _ := by ring
  rw [mass_comm G S X]
  exact (div_le_iff₀ hm).mp (le_of_mul_le_mul_right (havg.trans hmass) hk₀)

/-- Trim high degrees in a density maximizer, then trim low degrees in
what remains. `a` is the maximizer's average degree. -/
private lemma core_of_max {β ρ : ℝ} (hβ : 0 < β) (h₁ : β ≤ 1) (hρ : 0 < ρ)
    {X : Finset V} (hX : X.Nonempty) (haX : mass G X X = (ρ * (X.card : ℝ)^β) * X.card)
    (hmax : ∀ Z ⊆ X, mass G Z Z ≤ ρ * (Z.card : ℝ)^(1+β)) :
    ∃ T ⊆ X, T.Nonempty ∧ ∀ x ∈ T, ρ * (X.card : ℝ)^β / 8 ≤ degIn G T x ∧
      degIn G T x ≤ scale β * (ρ * (X.card : ℝ)^β) := by
  let a := ρ * (X.card : ℝ)^β
  have hm : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hX
  have ha : 0 < a := mul_pos hρ (Real.rpow_pos_of_pos hm _)
  change mass G X X = a * X.card at haX
  let S := X.filter (fun x ↦ scale β * a < degIn G X x)
  have hS : S ⊆ X := filter_subset ..
  have hk : scale β * S.card ≤ X.card := by
    apply le_of_mul_le_mul_right _ ha
    calc (scale β * S.card) * a = (S.card : ℝ) * (scale β * a) := by ring
         _ ≤ mass G S X := by
           simpa only [nsmul_eq_mul, sum_degIn] using
             card_nsmul_le_sum S (degIn G X) (scale β * a) (fun _ hx ↦ (mem_filter.mp hx).2.le)
         _ ≤ mass G X X := mass_mono G hS Subset.rfl
         _ = X.card * a := haX.trans (mul_comm ..)
  have hsmall := small_incident G hβ h₁ hρ.le hS hX hk hmax
  let R := X \ S
  have hRX : R ⊆ X := sdiff_subset
  have hgood : 2*(a/8)*R.card < mass G R R := by
    have hloss := mass_remove G hS
    change mass G X X ≤ mass G R R + 2 * mass G S X at hloss
    change mass G S X ≤ (a/4)*X.card at hsmall
    have hsize : (R.card : ℝ) ≤ X.card := by exact_mod_cast card_le_card hRX
    linarith only [haX, hloss, hsmall, mul_le_mul_of_nonneg_left hsize ha.le, mul_pos ha hm]
  obtain ⟨T,hTR,ht,hmin⟩ := peel G (a/8) R hgood
  refine ⟨T, hTR.trans hRX, ht, fun x hx ↦ ⟨hmin x hx, ?_⟩⟩
  apply (degIn_mono G (hTR.trans hRX) x).trans
  exact le_of_not_gt fun h ↦ (mem_sdiff.mp (hTR hx)).2 (mem_filter.mpr ⟨hRX (hTR hx), h⟩)

/-- Elementary regularization stated entirely in terms of finite physical
vertex sets. There are no order lower bounds, rounding conditions, or
assumptions on the bipartiteness of the ambient graph. -/
theorem regular_set (A : Finset V) {β C : ℝ} (hβ : 0 < β) (h₁ : β ≤ 1) (hC : 0 < C)
    (he : 8*C*(A.card : ℝ)^(1+β) < mass G A A) :
    ∃ T ⊆ A, ∃ d : ℝ, T.Nonempty ∧ C*(T.card : ℝ)^β ≤ d ∧
      ∀ x ∈ T, d ≤ degIn G T x ∧ degIn G T x ≤ (8*scale β)*d := by
  have hA : A.Nonempty := by
    by_contra! hem
    rw [hem] at he
    simp only [mass, sum_empty, card_empty, Nat.cast_zero] at he
    exact (not_lt_of_ge (mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _))) he
  let score (Z : Finset V) := mass G Z Z / (Z.card : ℝ)^(1+β)
  obtain ⟨X,hXA,hmax⟩ := A.powerset.exists_max_image score A.powerset_nonempty
  let ρ := score X
  have hdense : 8*C < ρ :=
    ((lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast card_pos.mpr hA) _)).mpr he).trans_le
      (hmax A (mem_powerset.mpr Subset.rfl))
  have hρ : 0 < ρ := lt_trans (by positivity) hdense
  have hX : X.Nonempty := by
    by_contra! hem
    simp [ρ,score,hem,mass] at hρ
  have hm : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hX
  have heq : mass G X X = (ρ*(X.card : ℝ)^β)*X.card := by
    calc _ = ρ*(X.card : ℝ)^(1+β) := (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm _).ne').symm
         _ = _ := by rw [add_comm 1 β, Real.rpow_add_one hm.ne']; ring
  have bound (Z : Finset V) (hZ : Z ⊆ X) : mass G Z Z ≤ ρ*(Z.card : ℝ)^(1+β) := by
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · simp only [mass, sum_empty]; exact mul_nonneg hρ.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast card_pos.mpr hne) _)).mp
        (hmax Z (mem_powerset.mpr (hZ.trans (mem_powerset.mp hXA))))
  obtain ⟨T,hTX,ht,hdeg⟩ := core_of_max G hβ h₁ hρ hX heq bound
  refine ⟨T,hTX.trans (mem_powerset.mp hXA),ρ*(X.card : ℝ)^β/8,ht,?_,?_⟩
  · have hsize : (T.card : ℝ) ≤ X.card := by exact_mod_cast card_le_card hTX
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hsize hβ.le
    linarith only [mul_le_mul_of_nonneg_left hpow hC.le,
      mul_le_mul_of_nonneg_right hdense.le (Real.rpow_nonneg hm.le β)]
  · intro x hx
    exact ⟨(hdeg x hx).1, (hdeg x hx).2.trans_eq (by ring)⟩

end
end E571Work.Dual.Reg
