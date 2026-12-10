import FormalConjecturesUtil

/-! # Obstructions from three connected closure arms in a dense open plane coloring -/

noncomputable section
namespace Junction28
open Filter Set Topology
private def abscissa (r s : ℝ) : ℝ := (r ^ 2 + s ^ 2 - 1) / (2 * r)
private def unrotated (b : Bool) (r s : ℝ) : ℂ :=
  let k := abscissa r s
  let h := Real.sqrt (s ^ 2 - k ^ 2)
  ⟨k, if b then h else -h⟩
def partner (b : Bool) (r s : ℝ) (u : Circle) : ℂ := unrotated b r s * (u : ℂ)
private lemma height_sq_pos {r s : ℝ} (hd : |r - s| < 1) (ht : 1 < r + s) :
    0 < s ^ 2 - (abscissa r s) ^ 2 := by
  have hr : 0 < r := by linarith [(abs_lt.mp hd).1]
  have den : 0 < 2 * r := by positivity
  have h₁ : (r - s) ^ 2 < 1 := by
    simpa only [sq_abs, one_pow] using (sq_lt_sq₀ (abs_nonneg _) zero_le_one).2 hd
  have h₂ : 1 < (r + s) ^ 2 := by
    simpa only [one_pow] using (sq_lt_sq₀ zero_le_one (zero_lt_one.trans ht).le).2 ht
  have hk₁ : -s < abscissa r s := (lt_div_iff₀ den).2 (by nlinarith only [h₂])
  have hk₂ : abscissa r s < s := (div_lt_iff₀ den).2 (by nlinarith only [h₁])
  have hp : 0 < s + abscissa r s := by linarith only [hk₁]
  nlinarith only [mul_pos (sub_pos.mpr hk₂) hp]
theorem partner_good_of_triangle (b : Bool) (u : Circle) {r s : ℝ}
    (hd : |r - s| < 1) (ht : 1 < r + s) :
    ‖partner b r s u‖ = s ∧ dist ((r : ℂ) * (u : ℂ)) (partner b r s u) = 1 := by
  have hr : 0 < r := by linarith [(abs_lt.mp hd).1]
  have hs : 0 < s := by linarith [(abs_lt.mp hd).2]
  have hk : (2 * r) * abscissa r s = r ^ 2 + s ^ 2 - 1 := by
    unfold abscissa
    field_simp [hr.ne']
  have hi : (unrotated b r s).im ^ 2 = s ^ 2 - (abscissa r s) ^ 2 := by
    cases b <;> simpa [unrotated] using Real.sq_sqrt (height_sq_pos hd ht).le
  simp only [partner, dist_eq_norm, ← sub_mul, norm_mul, Circle.norm_coe, mul_one]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) hs.le).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change abscissa r s * abscissa r s + _ = _
    nlinarith only [hi]
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_mul_neg]
    change (r - abscissa r s) * (r - abscissa r s) + _ = _
    nlinarith only [hi, hk]
private lemma triangle_near_one {r s : ℝ} (hr₀ : 9 / 10 < r) (hr₁ : r < 11 / 10)
    (hs₀ : 9 / 10 < s) (hs₁ : s < 11 / 10) : |r - s| < 1 ∧ 1 < r + s := by
  rw [abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
theorem partner_good (b : Bool) (u : Circle) {r s : ℝ}
    (hr₀ : 9 / 10 < r) (hr₁ : r < 11 / 10) (hs₀ : 9 / 10 < s) (hs₁ : s < 11 / 10) :
    ‖partner b r s u‖ = s ∧ dist ((r : ℂ) * (u : ℂ)) (partner b r s u) = 1 := by
  obtain ⟨hd, ht⟩ := triangle_near_one hr₀ hr₁ hs₀ hs₁
  exact partner_good_of_triangle b u hd ht
theorem partner_ne_of_triangle (u : Circle) {r s : ℝ} (hd : |r - s| < 1) (ht : 1 < r + s) :
    partner true r s u ≠ partner false r s u := by
  intro he
  have he' : unrotated true r s = unrotated false r s := mul_right_cancel₀ u.coe_ne_zero he
  have him := congrArg Complex.im he'
  change Real.sqrt (s ^ 2 - (abscissa r s) ^ 2) = -Real.sqrt (s ^ 2 - (abscissa r s) ^ 2) at him
  linarith only [him, Real.sqrt_pos.mpr (height_sq_pos hd ht)]
theorem partner_ne_at_one (u : Circle) {r : ℝ} (hr₀ : 9 / 10 < r) (hr₁ : r < 11 / 10) :
    partner true r 1 u ≠ partner false r 1 u := by
  obtain ⟨hd, ht⟩ := triangle_near_one hr₀ hr₁ (s := 1) (by norm_num) (by norm_num)
  exact partner_ne_of_triangle u hd ht
private lemma unrotated_pos_base : unrotated true 1 1 = (Circle.exp (Real.pi / 3) : ℂ) := by
  apply Complex.ext
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
    norm_num [unrotated, abscissa]
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
    change Real.sqrt (1 ^ 2 - (abscissa 1 1) ^ 2) = _
    rw [show (1 : ℝ) ^ 2 - (abscissa 1 1) ^ 2 = 3 / 4 by norm_num [abscissa],
      Real.sqrt_div (by norm_num)]
    norm_num
theorem partner_pos_base (u : Circle) :
    partner true 1 1 u = ((Circle.exp (Real.pi / 3) * u : Circle) : ℂ) := by
  rw [partner, unrotated_pos_base, Circle.coe_mul]
theorem partner_neg_base (u : Circle) :
    partner false 1 1 u = (((Circle.exp (Real.pi / 3))⁻¹ * u : Circle) : ℂ) := by
  rw [Circle.coe_mul, Circle.coe_inv_eq_conj, ← unrotated_pos_base]
  rfl
theorem continuousAt_partner_all (b : Bool) {r s : ℝ} (u : Circle) (hr : r ≠ 0) :
    ContinuousAt (fun p : (ℝ × ℝ) × Circle ↦ partner b p.1.1 p.1.2 p.2) ((r, s), u) := by
  cases b <;> simp only [partner, unrotated, abscissa, Bool.false_eq_true, if_false, if_true,
    Complex.mk_eq_add_mul_I] <;> fun_prop (disch := simp [hr])
theorem continuousAt_partner (b : Bool) {r s : ℝ} (u : Circle) (hr : r ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ partner b p.1 p.2 u) (r, s) :=
  (continuousAt_partner_all b u hr).comp (f := fun q : ℝ × ℝ ↦ (q, u))
    (continuousAt_id.prodMk continuousAt_const)
theorem tendsto_partner_pos (u : Circle) :
    Tendsto (fun p : ℝ × ℝ ↦ partner true p.1 p.2 u) (𝓝 (1, 1))
      (𝓝 ((Circle.exp (Real.pi / 3) * u : Circle) : ℂ)) := by
  rw [← partner_pos_base]
  exact continuousAt_partner true u one_ne_zero
theorem tendsto_partner_neg (u : Circle) :
    Tendsto (fun p : ℝ × ℝ ↦ partner false p.1 p.2 u) (𝓝 (1, 1))
      (𝓝 (((Circle.exp (Real.pi / 3))⁻¹ * u : Circle) : ℂ)) := by
  rw [← partner_neg_base]
  exact continuousAt_partner false u one_ne_zero
theorem continuous_partner_s (b : Bool) (r : ℝ) (u : Circle) :
    Continuous (fun s : ℝ ↦ partner b r s u) := by
  cases b <;> simp only [partner, unrotated, abscissa, Bool.false_eq_true, if_false, if_true,
    Complex.mk_eq_add_mul_I] <;> fun_prop
theorem tendsto_partner_s_one (b : Bool) (r : ℝ) (u : Circle) :
    Tendsto (fun s : ℝ ↦ partner b r s u) (𝓝 1) (𝓝 (partner b r 1 u)) :=
  (continuous_partner_s b r u).tendsto 1
theorem eventually_partner_good (b : Bool) (u : Circle) {r : ℝ}
    (hr₀ : 9 / 10 < r) (hr₁ : r < 11 / 10) :
    ∀ᶠ s : ℝ in 𝓝 1, ‖partner b r s u‖ = s ∧ dist ((r : ℂ) * (u : ℂ)) (partner b r s u) = 1 := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (9 : ℝ) / 10 < 1) (by norm_num : (1 : ℝ) < 11 / 10)]
    with s hs
  exact partner_good b u hr₀ hr₁ hs.1 hs.2
end Junction28
end

namespace Junction28
open Set
def InsideGood (X : Fin 3 → Set ℂ) (q : Circle) : Prop :=
  ∀ i, ∃ x ∈ X i, 1 < dist x (q : ℂ)
def OutsideGood (X : Fin 3 → Set ℂ) (q : Circle) : Prop :=
  ∀ i, ∃ x ∈ X i, dist x (q : ℂ) < 1
private lemma isOpen_all_witnesses (X : Fin 3 → Set ℂ) (U : ℂ → Set Circle)
    (hU : ∀ x, IsOpen (U x)) : IsOpen {q | ∀ i, ∃ x ∈ X i, q ∈ U x} := by
  convert isOpen_iInter_of_finite (fun i : Fin 3 ↦
    isOpen_biUnion (s := X i) (f := U) fun x _ ↦ hU x) using 1
  ext q
  simp
theorem isOpen_insideGood (X : Fin 3 → Set ℂ) : IsOpen {q | InsideGood X q} :=
  isOpen_all_witnesses X (fun x ↦ {q | 1 < dist x (q : ℂ)}) fun _ ↦
    isOpen_lt continuous_const (continuous_const.dist continuous_subtype_val)
theorem isOpen_outsideGood (X : Fin 3 → Set ℂ) : IsOpen {q | OutsideGood X q} :=
  isOpen_all_witnesses X (fun x ↦ {q | dist x (q : ℂ) < 1}) fun _ ↦
    isOpen_lt (continuous_const.dist continuous_subtype_val) continuous_const
theorem unit_sphere_inter_finite_card_le_two {a b : ℂ} (hab : a ≠ b) :
    (Metric.sphere a 1 ∩ Metric.sphere b 1).Finite ∧
    (Metric.sphere a 1 ∩ Metric.sphere b 1).ncard ≤ 2 := by
  let s := Metric.sphere a 1 ∩ Metric.sphere b 1
  change s.Finite ∧ s.ncard ≤ 2
  apply encard_le_coe_iff_finite_ncard_le.mp
  rcases s.subsingleton_or_nontrivial with hs | ⟨x, hx, y, hy, hxy⟩
  · exact (encard_le_one_iff_subsingleton.mpr hs).trans (by norm_num)
  · have hsub : s ⊆ {x, y} := fun z hz ↦
      EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex
        hab hxy hx.1 hy.1 hz.1 hx.2 hy.2 hz.2
    exact (encard_mono hsub).trans_eq (encard_pair hxy)
def HasThreePoints {α : Type*} (s : Set α) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x ≠ y ∧ x ≠ z ∧ y ≠ z
theorem HasThreePoints.eq_center {s : Set ℂ} (hs : HasThreePoints s) {a b : ℂ}
    (ha : s ⊆ Metric.sphere a 1) (hb : s ⊆ Metric.sphere b 1) : a = b := by
  by_contra hab
  obtain ⟨hf, hcard⟩ := unit_sphere_inter_finite_card_le_two hab
  obtain ⟨x, hx, y, hy, z, hz, hne⟩ := hs
  exact hcard.not_gt ((two_lt_ncard hf).mpr ⟨x, ⟨ha hx, hb hx⟩, y, ⟨ha hy, hb hy⟩,
    z, ⟨ha hz, hb hz⟩, hne⟩)
private lemma cyclic_pair_of_not_good {X : Fin 3 → Set ℂ}
    {q : Circle}
    (hin : ¬ InsideGood X q) (hout : ¬ OutsideGood X q) :
    ∃ i, closure (X i) ∩ closure (X (i + 1)) ⊆ Metric.sphere (q : ℂ) 1 := by
  unfold InsideGood at hin
  unfold OutsideGood at hout
  push Not at hin hout
  obtain ⟨i, hi⟩ := hin
  obtain ⟨j, hj⟩ := hout
  have hci : closure (X i) ⊆ Metric.closedBall (q : ℂ) 1 :=
    closure_minimal (fun x hx ↦ hi x hx) Metric.isClosed_closedBall
  have hcj : closure (X j) ⊆ (Metric.ball (q : ℂ) 1)ᶜ :=
    closure_minimal (fun x hx ↦ not_lt.mpr (hj x hx)) Metric.isOpen_ball.isClosed_compl
  have hs : closure (X i) ∩ closure (X j) ⊆ Metric.sphere (q : ℂ) 1 :=
    fun _ hx ↦ le_antisymm (hci hx.1) (not_lt.mp (hcj hx.2))
  by_cases hij : i = j
  · subst j
    exact ⟨i, fun x hx ↦ hs ⟨hx.1, hx.1⟩⟩
  have edges : ∀ k l : Fin 3, k ≠ l → l = k + 1 ∨ k = l + 1 := by decide
  rcases edges i j hij with h | h
  · exact ⟨i, h ▸ hs⟩
  · exact ⟨j, by rwa [← h, inter_comm]⟩
theorem exists_exceptional_finset (X : Fin 3 → Set ℂ)
    (hthree : ∀ i j, i ≠ j → HasThreePoints (closure (X i) ∩ closure (X j))) :
    ∃ J : Finset Circle, J.card ≤ 3 ∧ ∀ q ∉ J, InsideGood X q ∨ OutsideGood X q := by
  classical
  let S (i : Fin 3) := closure (X i) ∩ closure (X (i + 1))
  let center (i : Fin 3) := Classical.epsilon (fun p : Circle ↦ S i ⊆ Metric.sphere (p : ℂ) 1)
  refine ⟨Finset.univ.image center, Finset.card_image_le.trans (by simp), ?_⟩
  intro q hq
  by_contra hn
  obtain ⟨i, hi⟩ := cyclic_pair_of_not_good (not_or.mp hn).1 (not_or.mp hn).2
  have hc : S i ⊆ Metric.sphere (center i : ℂ) 1 :=
    Classical.epsilon_spec (p := fun p : Circle ↦ S i ⊆ Metric.sphere (p : ℂ) 1) ⟨q, hi⟩
  have hne : ∀ k : Fin 3, k ≠ k + 1 := by decide
  have heq : center i = q := Circle.ext ((hthree i (i + 1) (hne i)).eq_center hc hi)
  exact hq (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩)
end Junction28

namespace Junction28
open Set
theorem collar_has_neighbor (P Q : Set ℂ) (pO : IsOpen P) (qO : IsOpen Q)
    (hq_in : ∀ z : ℂ, ‖z‖ < 1 → z ∈ Q) (hp_out : ∀ z : ℂ, 1 < ‖z‖ → z ∈ P)
    (J : Finset Circle) (hgood : ∀ q : Circle, q ∉ J → (q : ℂ) ∈ P ∨ (q : ℂ) ∈ Q) :
    ∃ D : Set ℂ, D.Finite ∧ ∀ z : ℂ, z ∉ D → 9 / 10 < ‖z‖ → ‖z‖ < 11 / 10 →
      ∃ y, y ∈ P ∧ y ∈ Q ∧ dist z y = 1 := by
  classical
  let D : Set ℂ := ⋃ ab ∈ J.offDiag,
    Metric.sphere (ab.1 : ℂ) 1 ∩ Metric.sphere (ab.2 : ℂ) 1
  refine ⟨D, ?_, ?_⟩
  · apply J.offDiag.finite_toSet.biUnion
    intro ab hab
    exact (unit_sphere_inter_finite_card_le_two
      (Circle.coe_injective.ne (Finset.mem_offDiag.mp hab).2.2)).1
  intro z hz hr₀ hr₁
  let r := ‖z‖
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  let u : Circle := ⟨NormedSpace.normalize z,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz0)⟩
  have hru : (r : ℂ) * (u : ℂ) = z := NormedSpace.norm_smul_normalize z
  have hbase (b : Bool) : ‖partner b r 1 u‖ = 1 ∧ dist z (partner b r 1 u) = 1 := by
    simpa only [hru] using partner_good b u (r := r) (s := 1) hr₀ hr₁ (by norm_num) (by norm_num)
  let q (b : Bool) : Circle := ⟨partner b r 1 u, mem_sphere_zero_iff_norm.mpr (hbase b).1⟩
  have hne : q true ≠ q false := fun he ↦
    partner_ne_at_one u hr₀ hr₁ (congrArg (fun x : Circle ↦ (x : ℂ)) he)
  obtain ⟨b, hb⟩ : ∃ b : Bool, q b ∉ J := by
    by_cases ht : q true ∈ J
    · refine ⟨false, fun hf ↦ hz ?_⟩
      exact mem_iUnion₂.mpr ⟨(q true, q false), Finset.mem_offDiag.mpr ⟨ht, hf, hne⟩,
        (hbase true).2, (hbase false).2⟩
    · exact ⟨true, ht⟩
  have ht := tendsto_partner_s_one b r u
  have hg := eventually_partner_good b u (r := r) hr₀ hr₁
  rcases hgood (q b) hb with hP | hQ
  · obtain ⟨s, hs, hyP, hnorm, hdist⟩ := ((ht.eventually (pO.eventually_mem hP)).and hg).exists_lt
    exact ⟨partner b r s u, hyP, hq_in _ (hnorm.trans_lt hs), hru ▸ hdist⟩
  · obtain ⟨s, hs, hyQ, hnorm, hdist⟩ := ((ht.eventually (qO.eventually_mem hQ)).and hg).exists_gt
    exact ⟨partner b r s u, hp_out _ (hs.trans_eq hnorm.symm), hyQ, hru ▸ hdist⟩
end Junction28

namespace Junction28
open Set
private lemma rotate_closure (r : Circle) {U V : Set Circle} (hU : IsOpen U)
    (hdense : Dense (U ∪ V)) (havoid : ∀ q ∈ U, r * q ∉ U) :
    MapsTo (r * ·) (closure U) (closure V) := by
  have hd := hdense.preimage (isOpenMap_mul_left r)
  have hm : MapsTo (r * ·) (U ∩ (r * ·) ⁻¹' (U ∪ V)) V := fun q hq ↦
    (hq.2 : r * q ∈ U ∨ r * q ∈ V).resolve_left (havoid q hq.1)
  exact (hm.closure (continuous_const_mul r)).mono_left
    (closure_minimal (hd.open_subset_closure_inter hU) isClosed_closure)
private lemma primitive_sixth : IsPrimitiveRoot (Circle.exp (Real.pi / 3)) 6 := by
  apply (IsPrimitiveRoot.map_iff_of_injective (f := Circle.coeHom) Circle.coe_injective).mp
  change IsPrimitiveRoot (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) 6
  convert Complex.isPrimitiveRoot_exp 6 (by decide) using 2
  push_cast
  ring
theorem no_jump_cover (J : Finset Circle) (hJ : J.card < 6) (A B : Set Circle)
    (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B)
    (hc : ∀ q : Circle, q ∉ J → q ∈ A ∨ q ∈ B)
    (ha : ∀ q ∈ A, (Circle.exp (Real.pi / 3)) * q ∉ A)
    (hb : ∀ q ∈ B, (Circle.exp (Real.pi / 3)) * q ∉ B) : False := by
  let : Nontrivial Circle := ⟨⟨_, _, Circle.exp_pi_ne_one⟩⟩
  let r := Circle.exp (Real.pi / 3)
  have hcover : Dense (A ∪ B) :=
    (dense_univ.sdiff_finset J).mono fun q hq ↦ hc q hq.2
  have hAB := rotate_closure r hA hcover ha
  have hBA := rotate_closure r hB (by rwa [union_comm]) hb
  have huniv : closure A ∪ closure B = univ := by rw [← closure_union, hcover.closure_eq]
  have hne : (closure A).Nonempty ∧ (closure B).Nonempty := by
    rcases union_nonempty.mp hcover.nonempty with h | h
    · exact ⟨h.closure, hAB.nonempty h.closure⟩
    · exact ⟨hBA.nonempty h.closure, h.closure⟩
  obtain ⟨p, _, hp⟩ := isPreconnected_closed_iff.mp isPreconnected_univ
    (closure A) (closure B) isClosed_closure isClosed_closure huniv.ge
    (by simpa only [univ_inter] using hne.1) (by simpa only [univ_inter] using hne.2)
  let D := closure A ∩ closure B
  have hDJ : D ⊆ J := by
    intro q hq
    by_contra hqJ
    rcases hc q hqJ with h | h
    · exact (hd.closure_right hA).notMem_of_mem_left h hq.2
    · exact (hd.closure_left hB).notMem_of_mem_left hq.1 h
  have hrot : MapsTo (r * ·) D D := fun _ hq ↦ ⟨hBA hq.2, hAB hq.1⟩
  have horbit (n : ℕ) : r ^ n * p ∈ D := by
    induction n with
    | zero => simpa only [pow_zero, one_mul] using hp
    | succ n ih => simpa only [pow_succ', mul_assoc] using hrot ih
  apply hJ.not_ge
  exact Finset.le_card_of_inj_on_range (fun n ↦ r ^ n * p) (fun n _ ↦ hDJ (horbit n))
    fun _ hi _ hj heq ↦ primitive_sixth.pow_inj hi hj (mul_right_cancel heq)
end Junction28

namespace Junction28
open Filter Set Topology
private def hueGerm (S : Set ℝ) (W : Set ℂ) : Set Circle :=
  (fun q : Circle ↦ (q : ℂ)) ⁻¹' interior {z : ℂ | ‖z‖ ∈ S → z ∈ W}
private lemma mem_hueGerm {S : Set ℝ} {W : Set ℂ} {q : Circle} :
    q ∈ hueGerm S W ↔ ∀ᶠ z : ℂ in 𝓝 (q : ℂ), ‖z‖ ∈ S → z ∈ W :=
  mem_interior_iff_mem_nhds
private lemma isOpen_hueGerm (S : Set ℝ) (W : Set ℂ) : IsOpen (hueGerm S W) :=
  isOpen_interior.preimage continuous_subtype_val
private lemma tendsto_norm_at_circle (q : Circle) :
    Tendsto (norm : ℂ → ℝ) (𝓝 (q : ℂ)) (𝓝 1) := by
  simpa only [Circle.norm_coe] using continuous_norm.tendsto (q : ℂ)
private lemma tendsto_normalize_at_circle (q : Circle) :
    Tendsto (NormedSpace.normalize : ℂ → ℂ) (𝓝 (q : ℂ)) (𝓝 (q : ℂ)) := by
  have h : ContinuousAt (NormedSpace.normalize : ℂ → ℂ) (q : ℂ) :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr q.coe_ne_zero)).smul continuousAt_id
  simpa only [NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe q)] using h.tendsto
private lemma split_hueGerm {S : Set ℝ} (hS : Convex ℝ S) [NeBot (𝓝[S] 1)]
    {U V : Set ℂ} (uO : IsOpen U) (vO : IsOpen V) (hdis : Disjoint U V)
    {q : Circle} (hg : q ∈ hueGerm S (U ∪ V)) : q ∈ hueGerm S U ∨ q ∈ hueGerm S V := by
  have hf : Tendsto (fun p : ℝ × ℂ ↦ p.1 • p.2) (𝓝 (1, (q : ℂ))) (𝓝 (q : ℂ)) := by
    simpa only [one_smul] using
      (continuous_smul : Continuous (fun p : ℝ × ℂ ↦ p.1 • p.2)).tendsto (1, (q : ℂ))
  obtain ⟨R, hR, N, hN, hRN⟩ := mem_nhds_prod_iff.mp (hf.eventually (mem_hueGerm.mp hg))
  obtain ⟨ε, hε, hεR⟩ := Metric.mem_nhds_iff.mp (inter_mem hR (Ioi_mem_nhds zero_lt_one))
  let I := Metric.ball (1 : ℝ) ε ∩ S
  have hI : IsPreconnected I := ((convex_ball 1 ε).inter hS).isPreconnected
  have hI_mem : I ∈ 𝓝[S] 1 :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 1 hε)) self_mem_nhdsWithin
  obtain ⟨r₀, hr₀⟩ := Filter.nonempty_of_mem hI_mem
  let ray (u : ℂ) := (fun r : ℝ ↦ r • u) '' I
  have single (u : ℂ) (hu : u ∈ N) (hu1 : ‖u‖ = 1) : ray u ⊆ U ∨ ray u ⊆ V := by
    have hconn : IsPreconnected (ray u) :=
      hI.image _ (continuous_id.smul continuous_const).continuousOn
    apply hconn.subset_or_subset uO vO hdis
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨hrR, hrpos⟩ := hεR hr.1
    apply hRN (show (r, u) ∈ R ×ˢ N from ⟨hrR, hu⟩)
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < r from hrpos), hu1, mul_one]
      using hr.2
  have spread {W W' : Set ℂ} (hW : IsOpen W) (hd : Disjoint W W')
      (hsingle : ∀ u ∈ N, ‖u‖ = 1 → ray u ⊆ W ∨ ray u ⊆ W')
      (hbase : r₀ • (q : ℂ) ∈ W) : q ∈ hueGerm S W := by
    have hfixed : (fun u : ℂ ↦ r₀ • u) ⁻¹' W ∈ 𝓝 (q : ℂ) :=
      (hW.preimage (continuous_id.const_smul r₀)).mem_nhds hbase
    have hn := tendsto_normalize_at_circle q
    apply mem_hueGerm.mpr
    filter_upwards [hn hN, hn hfixed, eventually_ne_nhds q.coe_ne_zero,
      tendsto_norm_at_circle q (Metric.ball_mem_nhds 1 hε)] with z hzN hzW hz0 hzε hzS
    have hall : ray (NormedSpace.normalize z) ⊆ W :=
      (hsingle _ hzN (NormedSpace.norm_normalize hz0)).resolve_right fun h' ↦
        hd.notMem_of_mem_left hzW (h' ⟨r₀, hr₀, rfl⟩)
    exact hall ⟨‖z‖, ⟨hzε, hzS⟩, NormedSpace.norm_smul_normalize z⟩
  have hsite : r₀ • (q : ℂ) ∈ ray q := ⟨r₀, hr₀, rfl⟩
  rcases single q (mem_of_mem_nhds hN) (Circle.norm_coe q) with h | h
  · exact Or.inl (spread uO hdis single (h hsite))
  · exact Or.inr (spread vO hdis.symm (fun u hu h1 ↦ (single u hu h1).symm) (h hsite))
private lemma avoid_finite_radii {D : Set ℂ} (dF : D.Finite) (q : Circle) :
    ∀ᶠ z : ℂ in 𝓝 (q : ℂ), ‖z‖ ≠ 1 → z ∉ D := by
  let E := (norm '' D) \ ({1} : Set ℝ)
  have hE : E.Finite := (dF.image norm).sdiff
  have h1 : (1 : ℝ) ∈ Eᶜ := by simp [E]
  filter_upwards [tendsto_norm_at_circle q (hE.isClosed.isOpen_compl.mem_nhds h1)]
    with z hz hne hzD
  exact hz ⟨⟨z, hzD, rfl⟩, hne⟩
private def collarHue (P Q W : Set ℂ) : Set Circle :=
  ((fun q : Circle ↦ (q : ℂ)) ⁻¹' P ∩ hueGerm (Iio 1) W) ∪
  ((fun q : Circle ↦ (q : ℂ)) ⁻¹' Q ∩ hueGerm (Ioi 1) W)
private lemma isOpen_collarHue {P Q : Set ℂ} (pO : IsOpen P) (qO : IsOpen Q) (W : Set ℂ) :
    IsOpen (collarHue P Q W) :=
  ((pO.preimage continuous_subtype_val).inter (isOpen_hueGerm _ _)).union
    ((qO.preimage continuous_subtype_val).inter (isOpen_hueGerm _ _))
private lemma annulus_nhds : Ioo ((9 : ℝ) / 10) (11 / 10) ∈ 𝓝 (1 : ℝ) :=
  Ioo_mem_nhds (by norm_num) (by norm_num)
private lemma collarHue_cover {P Q U V : Set ℂ} (pO : IsOpen P) (qO : IsOpen Q)
    (uO : IsOpen U) (vO : IsOpen V) (hdis : Disjoint U V)
    (hq_in : ∀ z : ℂ, ‖z‖ < 1 → z ∈ Q) (hp_out : ∀ z : ℂ, 1 < ‖z‖ → z ∈ P)
    {q : Circle} (hq : (q : ℂ) ∈ P ∨ (q : ℂ) ∈ Q)
    (hnear : ∀ᶠ z : ℂ in 𝓝 (q : ℂ), ‖z‖ ≠ 1 → z ∈ P → z ∈ Q → z ∈ U ∪ V) :
    q ∈ collarHue P Q U ∨ q ∈ collarHue P Q V := by
  rcases hq with hp | hq
  · have hg : q ∈ hueGerm (Iio 1) (U ∪ V) := by
      apply mem_hueGerm.mpr
      filter_upwards [hnear, pO.mem_nhds hp] with z hz hzp hlt
      exact hz (ne_of_lt hlt) hzp (hq_in z hlt)
    exact (split_hueGerm (convex_Iio _) uO vO hdis hg).imp
      (fun h ↦ Or.inl ⟨hp, h⟩) (fun h ↦ Or.inl ⟨hp, h⟩)
  · have hg : q ∈ hueGerm (Ioi 1) (U ∪ V) := by
      apply mem_hueGerm.mpr
      filter_upwards [hnear, qO.mem_nhds hq] with z hz hzq hgt
      exact hz (ne_of_gt hgt) (hp_out z hgt) hzq
    exact (split_hueGerm (convex_Ioi _) uO vO hdis hg).imp
      (fun h ↦ Or.inr ⟨hq, h⟩) (fun h ↦ Or.inr ⟨hq, h⟩)
private lemma radial_mem {S : Set ℝ} {W : Set ℂ} {q : Circle} (hg : q ∈ hueGerm S W) :
    ∀ᶠ r : ℝ in 𝓝[S] 1, (r : ℂ) * (q : ℂ) ∈ W := by
  have ht : Tendsto (fun r : ℝ ↦ (r : ℂ) * (q : ℂ)) (𝓝 (1 : ℝ)) (𝓝 (q : ℂ)) := by
    simpa using (Complex.continuous_ofReal.mul_const (q : ℂ)).tendsto 1
  have hpos : ∀ᶠ r : ℝ in 𝓝[S] 1, 0 < r := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [(ht.mono_left nhdsWithin_le_nhds).eventually (mem_hueGerm.mp hg),
    self_mem_nhdsWithin, hpos] with r hr hrS hr0
  apply hr
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, Circle.norm_coe,
    mul_one] using hrS
private lemma same_side_false {S : Set ℝ} [NeBot (𝓝[S] 1)] {U V : Set ℂ} (hd : Disjoint U V)
    {q : Circle} (hU : q ∈ hueGerm S U) (hV : q ∈ hueGerm S V) : False := by
  obtain ⟨r, hrU, hrV⟩ := ((radial_mem hU).and (radial_mem hV)).exists
  exact hd.notMem_of_mem_left hrU hrV
private lemma hueGerm_of_mem {S : Set ℝ} {W : Set ℂ} (hW : IsOpen W) {q : Circle}
    (hq : (q : ℂ) ∈ W) : q ∈ hueGerm S W :=
  mem_hueGerm.mpr ((hW.eventually_mem hq).mono fun _ hz _ ↦ hz)
private lemma collarHue_disjoint {P Q U V D : Set ℂ} (pO : IsOpen P) (qO : IsOpen Q)
    (uO : IsOpen U) (vO : IsOpen V) (dF : D.Finite) (hdis : Disjoint U V)
    (hboundary : ∀ p : Circle, (p : ℂ) ∉ D → (p : ℂ) ∈ P → (p : ℂ) ∈ Q → (p : ℂ) ∈ U ∪ V) :
    Disjoint (collarHue P Q U) (collarHue P Q V) := by
  let : Nontrivial Circle := ⟨⟨_, _, Circle.exp_pi_ne_one⟩⟩
  have hD : ((fun p : Circle ↦ (p : ℂ)) ⁻¹' D).Finite := dF.preimage Circle.coe_injective.injOn
  apply Set.disjoint_left.mpr
  intro q hU hV
  obtain ⟨p, hpD, hpU, hpV⟩ := (dense_univ.sdiff_finite hD).exists_mem_open
    ((isOpen_collarHue pO qO U).inter (isOpen_collarHue pO qO V)) ⟨q, hU, hV⟩
  have mixed {S T : Set ℝ} [NeBot (𝓝[S] 1)] [NeBot (𝓝[T] 1)]
      (hp : (p : ℂ) ∈ P) (hq : (p : ℂ) ∈ Q) (hu : p ∈ hueGerm S U) (hv : p ∈ hueGerm T V) :
      False := by
    rcases hboundary p hpD.2 hp hq with h | h
    · exact same_side_false hdis (hueGerm_of_mem uO h) hv
    · exact same_side_false hdis hu (hueGerm_of_mem vO h)
  rcases hpU with ⟨hp, hu⟩ | ⟨hq, hu⟩ <;> rcases hpV with ⟨hp', hv⟩ | ⟨hq', hv⟩
  · exact same_side_false hdis hu hv
  · exact mixed hp hq' hu hv
  · exact mixed hp' hq hu hv
  · exact same_side_false hdis hu hv
private lemma rotated_germs_false {S T : Set ℝ} [NeBot (𝓝[S] 1)] [NeBot (𝓝[T] 1)]
    {W : Set ℂ} (hW : ∀ x ∈ W, ∀ y ∈ W, dist x y ≠ 1) {q : Circle}
    (h₁ : q ∈ hueGerm S W) (h₂ : Circle.exp (Real.pi / 3) * q ∈ hueGerm T W) : False := by
  obtain ⟨R, hR, L, hL, hRL⟩ := mem_nhds_prod_iff.mp
    ((tendsto_partner_pos q).eventually (mem_hueGerm.mp h₂))
  have hrN : R ∩ Ioo (9 / 10) (11 / 10) ∈ 𝓝[S] 1 :=
    mem_nhdsWithin_of_mem_nhds (inter_mem hR annulus_nhds)
  have hsN : L ∩ Ioo (9 / 10) (11 / 10) ∈ 𝓝[T] 1 :=
    mem_nhdsWithin_of_mem_nhds (inter_mem hL annulus_nhds)
  obtain ⟨r, hrW, hrR, hrlo, hrhi⟩ := Filter.nonempty_of_mem (inter_mem (radial_mem h₁) hrN)
  obtain ⟨s, hsT, hsL, hslo, hshi⟩ := Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin hsN)
  obtain ⟨hsnorm, hedge⟩ := partner_good true q hrlo hrhi hslo hshi
  have hsite := @hRL (r, s) ⟨hrR, hsL⟩
  have hy : partner true r s q ∈ W := hsite (hsnorm.symm ▸ hsT)
  exact hW ((r : ℂ) * (q : ℂ)) hrW (partner true r s q) hy hedge
private lemma collarHue_no_rotate {P Q W : Set ℂ} (hW : ∀ x ∈ W, ∀ y ∈ W, dist x y ≠ 1)
    (q : Circle) (hq : q ∈ collarHue P Q W) : Circle.exp (Real.pi / 3) * q ∉ collarHue P Q W := by
  intro hrot
  rcases hq with h | h <;> rcases hrot with h' | h' <;>
    exact rotated_germs_false hW h.2 h'.2
theorem no_collar (P Q U V D : Set ℂ) (pO : IsOpen P) (qO : IsOpen Q)
    (uO : IsOpen U) (vO : IsOpen V) (dF : D.Finite) (hdis : Disjoint U V)
    (hq_in : ∀ z : ℂ, ‖z‖ < 1 → z ∈ Q) (hp_out : ∀ z : ℂ, 1 < ‖z‖ → z ∈ P)
    (hc : ∀ z : ℂ, z ∉ D → 9 / 10 < ‖z‖ → ‖z‖ < 11 / 10 → z ∈ P → z ∈ Q → z ∈ U ∨ z ∈ V)
    (J : Finset Circle) (hJ : J.card < 6)
    (hgood : ∀ q : Circle, q ∉ J → (q : ℂ) ∈ P ∨ (q : ℂ) ∈ Q)
    (hu : ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1) (hv : ∀ x ∈ V, ∀ y ∈ V, dist x y ≠ 1) : False := by
  apply no_jump_cover J hJ (collarHue P Q U) (collarHue P Q V)
    (isOpen_collarHue pO qO U) (isOpen_collarHue pO qO V) ?_ ?_
    (collarHue_no_rotate hu) (collarHue_no_rotate hv)
  · apply collarHue_disjoint pO qO uO vO dF hdis
    intro p hpD hp hq
    exact hc p hpD (by norm_num [Circle.norm_coe]) (by norm_num [Circle.norm_coe]) hp hq
  · intro q hq
    apply collarHue_cover pO qO uO vO hdis hq_in hp_out (hgood q hq)
    filter_upwards [avoid_finite_radii dF q, tendsto_norm_at_circle q annulus_nhds]
      with z hzD hzA hne hp hq'
    exact hc z (hzD hne) hzA.1 hzA.2 hp hq'
end Junction28

noncomputable section
namespace LocalThree28
open Set Filter Topology
private def arc (t : ℝ) : ℂ := ⟨t / 2, Real.sqrt (1 - (t / 2)^2)⟩
private lemma arc_zero : arc 0 = Complex.I := by
  apply Complex.ext <;> norm_num [arc]
private lemma continuous_arc : Continuous arc := by
  change Continuous (fun t : ℝ ↦ Complex.mk _ _)
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop
private lemma arc_norms {t : ℝ} (h₀ : 0 ≤ t) (h₂ : t ≤ 2) :
    ‖arc t‖ = 1 ∧ ‖arc t - (t : ℂ)‖ = 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 - (t / 2)^2 by
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₂)])
  constructor <;> apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <;>
    rw [Complex.sq_norm] <;>
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, arc] <;> nlinarith
private def bridge (p q : ℂ) : ℂ :=
  p + (q - p) / (‖q - p‖ : ℂ) * arc ‖q - p‖
private lemma bridge_edges (p q : ℂ) (h₀ : 0 < ‖q - p‖) (h₂ : ‖q - p‖ ≤ 2) :
    dist (bridge p q) p = 1 ∧ dist (bridge p q) q = 1 := by
  let t := ‖q - p‖
  let v := (q - p) / (t : ℂ)
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast h₀.ne'
  have hv : ‖v‖ = 1 := by
    rw [show v = (q - p) / (t : ℂ) from rfl, norm_div, Complex.norm_of_nonneg h₀.le]
    exact div_self h₀.ne'
  have hvt : v * (t : ℂ) = q - p := div_mul_cancel₀ _ hn
  have hp : bridge p q - p = v * arc t := add_sub_cancel_left _ _
  have hq : bridge p q - q = v * (arc t - (t : ℂ)) := by rw [mul_sub, hvt, ← hp]; ring
  rw [dist_eq_norm, dist_eq_norm, hp, hq, norm_mul, norm_mul, hv, one_mul, one_mul]
  exact arc_norms h₀.le h₂
private lemma flexible {U : Set ℂ} (ho : IsOpen U) {x w : ℂ} (hx : x ∈ U) (hw : w ∈ U)
    (hunit : dist w x = 1) :
    ∃ q ∈ U, ∀ᶠ y in 𝓝 x, ∃ m ∈ U, dist m y = 1 ∧ dist m q = 1 := by
  let v := (w - x) * (-Complex.I)
  have hv : ‖v‖ = 1 := by simp [v, ← dist_eq_norm, hunit]
  have hbase : x + v * arc 0 = w := by
    rw [arc_zero, show v = (w - x) * (-Complex.I) from rfl, mul_assoc, neg_mul,
      Complex.I_mul_I, neg_neg, mul_one]; abel
  have cq : Continuous (fun t : ℝ ↦ x + (t : ℂ) * v) := by fun_prop
  have cm : Continuous (fun t : ℝ ↦ x + v * arc t) :=
    continuous_const.add (continuous_const.mul continuous_arc)
  have nearQ : ∀ᶠ t : ℝ in 𝓝 0, x + (t : ℂ) * v ∈ U :=
    (cq.tendsto 0).eventually (ho.mem_nhds (by simpa using hx))
  have nearM : ∀ᶠ t : ℝ in 𝓝 0, x + v * arc t ∈ U :=
    (cm.tendsto 0).eventually (ho.mem_nhds (by simpa only [hbase] using hw))
  have good : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 2 ∧ x + (t : ℂ) * v ∈ U ∧ x + v * arc t ∈ U := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 2)),
      nearQ.filter_mono nhdsWithin_le_nhds, nearM.filter_mono nhdsWithin_le_nhds] with t ht h₂ hq hm
    exact ⟨ht, h₂, hq, hm⟩
  obtain ⟨t, ht, ht₂, hq, hm⟩ := good.exists
  let q := x + (t : ℂ) * v
  have hsub : q - x = (t : ℂ) * v := add_sub_cancel_left _ _
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hnorm : ‖q - x‖ = t := by rw [hsub, norm_mul, hv, mul_one, Complex.norm_of_nonneg ht.le]
  have hbridge : bridge x q ∈ U := by
    rwa [bridge, hnorm, hsub, mul_div_cancel_left₀ _ ht']
  have hne : (‖q - x‖ : ℂ) ≠ 0 := by rwa [hnorm]
  have cn : ContinuousAt (fun y : ℂ ↦ ‖q - y‖) x := by fun_prop
  have cb : ContinuousAt (fun y ↦ bridge y q) x :=
    continuousAt_id.add (((continuousAt_const.sub continuousAt_id).div
      (Complex.continuous_ofReal.continuousAt.comp cn) hne).mul
        (continuous_arc.continuousAt.comp cn))
  have nearD := cn.preimage_mem_nhds (Ioo_mem_nhds (hnorm.symm ▸ ht) (hnorm.symm ▸ ht₂))
  refine ⟨q, hq, ?_⟩
  filter_upwards [cb.preimage_mem_nhds (ho.mem_nhds hbridge), nearD] with y hmy hd
  exact ⟨bridge y q, hmy, bridge_edges y q hd.1 hd.2.le⟩
theorem locally_eq_of_neighbor {α : Type*} (c : ℂ → α) {U : Set ℂ} (ho : IsOpen U)
    (proper : ∀ x ∈ U, ∀ y ∈ U, dist x y = 1 → c x ≠ c y)
    {a b : α} (two : ∀ x ∈ U, c x = a ∨ c x = b)
    {x w : ℂ} (hx : x ∈ U) (hw : w ∈ U) (hunit : dist w x = 1) :
    ∀ᶠ t in 𝓝 x, c t = c x := by
  obtain ⟨q, hq, hf⟩ := flexible ho hx hw hunit
  have eq_of_mid {t : ℂ} (ht : t ∈ U) {m : ℂ} (hm : m ∈ U)
      (h₁ : dist m t = 1) (h₂ : dist m q = 1) : c t = c q := by
    have hne₁ := proper m hm _ ht h₁
    have hne₂ := proper m hm _ hq h₂
    rcases two m hm with h | h <;> rcases two q hq with h' | h' <;>
      rcases two _ ht with h'' | h'' <;> simp_all
  obtain ⟨m, hm, hmp, hmq⟩ := hf.self_of_nhds
  have h := eq_of_mid hx hm hmp hmq
  filter_upwards [hf, ho.mem_nhds hx] with t ht htU
  obtain ⟨m', hm', hmt, hmq'⟩ := ht
  exact (eq_of_mid htU hm' hmt hmq').trans h.symm
end LocalThree28
end

namespace Junction28
open Set
private theorem exists_good_shift {Y O : Set ℂ} (hy : IsOpen Y) (ho : IsOpen O)
    (hd : Dense O) (s : Finset Y) : ∃ t : ℂ, ∀ x ∈ s, (x : ℂ) + t ∈ Y ∩ O := by
  let T (A : Set ℂ) (x : Y) : Set ℂ := (fun t : ℂ ↦ (x : ℂ) + t) ⁻¹' A
  have hO : Dense (⋂ x ∈ (s : Set Y), T O x) := by
    rw [← sInter_image]
    apply (s.finite_toSet.image (T O)).dense_sInter
    · exact forall_mem_image.mpr fun x _ ↦ ho.preimage (continuous_const_add (x : ℂ))
    · exact forall_mem_image.mpr fun x _ ↦ hd.preimage (isOpenMap_add_left (x : ℂ))
  have hY : IsOpen (⋂ x ∈ s, T Y x) :=
    isOpen_biInter_finset fun x _ ↦ hy.preimage (continuous_const_add (x : ℂ))
  have h0 : (0 : ℂ) ∈ ⋂ x ∈ s, T Y x := mem_iInter₂.mpr fun x _ ↦ by
    simpa only [T, mem_preimage, add_zero] using x.property
  obtain ⟨t, htY, htO⟩ := hO.inter_open_nonempty _ hY ⟨0, h0⟩
  exact ⟨t, fun x hx ↦ ⟨mem_iInter₂.mp htY x hx, mem_iInter₂.mp htO x hx⟩⟩
theorem exists_color_of_dense_open {k : ℕ} [Nonempty (Fin k)] {Y O : Set ℂ}
    (hy : IsOpen Y) (ho : IsOpen O) (hd : Dense O) (f : ℂ → Fin k)
    (hf : ∀ x ∈ Y ∩ O, ∀ y ∈ Y ∩ O, dist x y = 1 → f x ≠ f y) :
    ∃ g : ℂ → Fin k, ∀ x ∈ Y, ∀ y ∈ Y, dist x y = 1 → g x ≠ g y := by
  classical
  choose t ht using exists_good_shift hy ho hd
  obtain ⟨c, hc⟩ := Finset.rado_selection (β := fun _ : Y ↦ Fin k)
    (fun s x ↦ f ((x : ℂ) + t s))
  have proper (a b : Y) (hab : dist (a : ℂ) b = 1) : c a ≠ c b := by
    obtain ⟨s, hsub, hagree⟩ := hc {a, b}
    have ha : a ∈ ({a, b} : Finset Y) := by simp
    have hb : b ∈ ({a, b} : Finset Y) := by simp
    rw [hagree a ha, hagree b hb]
    exact hf _ (ht s a (hsub ha)) _ (ht s b (hsub hb)) ((dist_add_right _ _ _).trans hab)
  refine ⟨fun x ↦ if hx : x ∈ Y then c ⟨x, hx⟩ else Classical.ofNonempty, ?_⟩
  intro x hx y hy' hxy
  simpa only [dif_pos hx, dif_pos hy'] using proper ⟨x, hx⟩ ⟨y, hy'⟩ hxy
end Junction28

namespace Junction28
open Set Topology
private theorem eq_univ_of_open_totallyDisconnected
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [PreconnectedSpace X] {U : Set X} (ho : IsOpen U) (ht : IsTotallyDisconnected U)
    (hn : U.Nonempty) : U = univ := by
  have : LocallyCompactSpace U := ho.locallyCompactSpace
  have : TotallyDisconnectedSpace U := totallyDisconnectedSpace_subtype_iff.mpr ht
  obtain ⟨x, hx⟩ := hn
  let u : U := ⟨x, hx⟩
  obtain ⟨K, hK, huK⟩ := exists_compact_mem_nhds u
  obtain ⟨V, hV : IsClopen V, huV, hVK⟩ :=
    loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp huK
  have hcomp : IsCompact V := hK.of_isClosed_subset hV.isClosed hVK
  have hclopen : IsClopen (Subtype.val '' V) :=
    ⟨(hcomp.image continuous_subtype_val).isClosed, ho.isOpenMap_subtype_val V hV.isOpen⟩
  exact eq_univ_of_subset (Subtype.coe_image_subset U V)
    (hclopen.eq_univ ⟨x, u, huV, rfl⟩)
theorem isTotallyDisconnected_iUnion_of_isClosed
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Countable ι]
    (F : ι → Set X) (hf : ∀ i, IsClosed (F i)) (ht : ∀ i, IsTotallyDisconnected (F i))
    (hU : IsClosed (⋃ i, F i)) : IsTotallyDisconnected (⋃ i, F i) := by
  intro C hCU hC x hx y hy
  have hcov : closure C ⊆ ⋃ i, F i := closure_minimal hCU hU
  have : LocallyCompactSpace (closure C) := isClosed_closure.locallyCompactSpace
  have : PreconnectedSpace (closure C) := isPreconnected_iff_preconnectedSpace.mp hC.closure
  have : Nonempty (closure C) := ⟨⟨x, subset_closure hx⟩⟩
  let D (i : ι) : Set (closure C) := Subtype.val ⁻¹' F i
  have hD : ⋃ i, D i = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov z.property)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed
    (f := D) (fun j ↦ (hf j).preimage continuous_subtype_val) hD
  have hchart : IsTotallyDisconnected (interior (D i)) := by
    apply IsEmbedding.subtypeVal.isTotallyDisconnected
    intro t ht' hp
    exact ht i t (ht'.trans (image_subset_iff.mpr interior_subset)) hp
  have hfull : D i = univ := eq_univ_of_subset interior_subset
    (eq_univ_of_open_totallyDisconnected isOpen_interior hchart hi)
  have hCi : C ⊆ F i := fun z hz ↦ eq_univ_iff_forall.mp hfull ⟨z, subset_closure hz⟩
  exact ht i C hCi hC hx hy
theorem isTotallyDisconnected_iUnion {ι : Type*} [Finite ι] (F : ι → Set ℂ)
    (hf : ∀ i, IsClosed (F i)) (ht : ∀ i, IsTotallyDisconnected (F i)) :
    IsTotallyDisconnected (⋃ i, F i) :=
  isTotallyDisconnected_iUnion_of_isClosed F hf ht (isClosed_iUnion_of_finite hf)
def tripleLocus (K : Fin 5 → Set ℂ) : Set ℂ :=
  {p | ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p ∈ K i ∧ p ∈ K j ∧ p ∈ K k}
private abbrev TripleIndex :=
  {t : Fin 5 × Fin 5 × Fin 5 // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
private abbrev triplePiece (K : Fin 5 → Set ℂ) (t : TripleIndex) : Set ℂ :=
  K t.1.1 ∩ K t.1.2.1 ∩ K t.1.2.2
private theorem tripleLocus_eq_iUnion (K : Fin 5 → Set ℂ) :
    tripleLocus K = ⋃ t, triplePiece K t := by
  ext p
  constructor
  · rintro ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩
    exact mem_iUnion.mpr ⟨⟨(i, j, k), hij, hik, hjk⟩, ⟨hi, hj⟩, hk⟩
  · intro hp
    obtain ⟨⟨⟨i, j, k⟩, hij, hik, hjk⟩, ⟨hi, hj⟩, hk⟩ := mem_iUnion.mp hp
    exact ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩
private theorem isClosed_triplePiece {K : Fin 5 → Set ℂ} (hf : ∀ i, IsClosed (K i))
    (t : TripleIndex) : IsClosed (triplePiece K t) :=
  ((hf _).inter (hf _)).inter (hf _)
theorem isClosed_tripleLocus (K : Fin 5 → Set ℂ) (hf : ∀ i, IsClosed (K i)) :
    IsClosed (tripleLocus K) := by
  rw [tripleLocus_eq_iUnion]
  exact isClosed_iUnion_of_finite (isClosed_triplePiece hf)
theorem isTotallyDisconnected_tripleLocus (K : Fin 5 → Set ℂ) (hf : ∀ i, IsClosed (K i))
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → IsTotallyDisconnected (K i ∩ K j ∩ K k)) :
    IsTotallyDisconnected (tripleLocus K) := by
  rw [tripleLocus_eq_iUnion]
  exact isTotallyDisconnected_iUnion _ (isClosed_triplePiece hf)
    (fun t ↦ ht _ _ _ t.2.1 t.2.2.1 t.2.2.2)
end Junction28

noncomputable section
namespace Junction28
open Set Filter Topology
theorem not_unit_to_closure {S : Set ℂ} (hS : IsOpen S)
    (hi : ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1) {z x : ℂ} (hz : z ∈ S) (hx : x ∈ closure S) :
    dist x z ≠ 1 := by
  intro hu
  let f (t : ℂ) := t + (z-x)
  have hfx : f x = z := by dsimp [f]; abel
  obtain ⟨t,hf,ht⟩ := mem_closure_iff.mp hx (f ⁻¹' S) (hS.preimage (continuous_add_const _))
    (show f x ∈ S from hfx.symm ▸ hz)
  exact hi t ht (f t) hf (by rw [dist_eq_norm, show t - f t = x-z by dsimp [f]; abel, ← dist_eq_norm]; exact hu)
private theorem openWitness28 (X : Fin 3 → Set ℂ) (S : ℂ → Set ℂ)
    (ho : ∀ x, IsOpen (S x)) : IsOpen {q | ∀ i, ∃ x ∈ X i, q ∈ S x} := by
  convert isOpen_iInter_of_finite (fun i : Fin 3 ↦
    isOpen_biUnion (s := X i) (f := S) fun x _ ↦ ho x) using 1
  ext q; simp
theorem no_centered_closed_trijunction (O : Fin 5 → Set ℂ) (hpO : ∀ i, IsOpen (O i))
    (hden : Dense (⋃ i, O i)) (ind : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    (X : Fin 3 → Set ℂ) (hconn : ∀ i, IsPreconnected (X i)) (hc0 : ∀ i, 0 ∈ closure (X i))
    (hthree : ∀ i j, i ≠ j → HasThreePoints (closure (X i) ∩ closure (X j)))
    (tag : Fin 3 ↪ Fin 5) (hcol : ∀ i, X i ⊆ closure (O (tag i))) : False := by
  classical
  let P := {q : ℂ | ∀ i, ∃ x ∈ X i, 1 < dist x q}
  let Q := {q : ℂ | ∀ i, ∃ x ∈ X i, dist x q < 1}
  have pO : IsOpen P := openWitness28 X (fun x ↦ {q | 1 < dist x q}) fun _ ↦
    isOpen_lt continuous_const (continuous_const.dist continuous_id)
  have qO : IsOpen Q := openWitness28 X (fun x ↦ {q | dist x q < 1}) fun _ ↦
    isOpen_lt (continuous_const.dist continuous_id) continuous_const
  have hq_in (z : ℂ) (hz : ‖z‖ < 1) : z ∈ Q := by
    intro i
    obtain ⟨x,hx,hX⟩ := mem_closure_iff.mp (hc0 i) {x | dist x z < 1}
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const) (by simpa using hz)
    exact ⟨x,hX,hx⟩
  have hp_out (z : ℂ) (hz : 1 < ‖z‖) : z ∈ P := by
    intro i
    obtain ⟨x,hx,hX⟩ := mem_closure_iff.mp (hc0 i) {x | 1 < dist x z}
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)) (by simpa using hz)
    exact ⟨x,hX,hx⟩
  obtain ⟨J,hJ,hgood⟩ := exists_exceptional_finset X hthree
  obtain ⟨D,dF,nei⟩ := collar_has_neighbor P Q pO qO hq_in hp_out J hgood
  let S := (Finset.univ.map tag)ᶜ
  have scard : S.card = 2 := by rw [show S = (Finset.univ.map tag)ᶜ by rfl, Finset.card_compl, Finset.card_map]; decide
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp scard
  have two {z : ℂ} (hz : z ∈ (P ∩ Q) ∩ ⋃ i, O i) : z ∈ O a ∨ z ∈ O b := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz.2
    have hkS : k ∈ S := by
      apply Finset.mem_compl.mpr
      intro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
      obtain ⟨x,hx,hxl⟩ := hz.1.2 i
      obtain ⟨y,hy,hyl⟩ := hz.1.1 i
      obtain ⟨t,ht,hzt⟩ := (hconn i).intermediate_value hx hy (f := fun t ↦ dist t z)
        (continuous_id.dist continuous_const).continuousOn (show 1 ∈ Icc (dist x z) (dist y z) from
          ⟨hxl.le,hyl.le⟩)
      exact not_unit_to_closure (hpO _) (ind _) hk (hcol i ht) hzt
    have : k = a ∨ k = b := by simpa [he] using hkS
    rcases this with rfl | rfl <;> simp [hk]
  let f : ℂ → Fin 2 := fun z ↦ if z ∈ O a then 0 else 1
  have hf : ∀ x ∈ (P ∩ Q) ∩ ⋃ i, O i, ∀ y ∈ (P ∩ Q) ∩ ⋃ i, O i, dist x y = 1 → f x ≠ f y := by
    intro x hx y hy hxy hhe
    dsimp only [f] at hhe
    split_ifs at hhe with hx' hy' hy'
    · exact ind a x hx' y hy' hxy
    · exact (by decide : (0:Fin 2) ≠ 1) hhe
    · exact (by decide : (1:Fin 2) ≠ 0) hhe
    · exact ind b x ((two hx).resolve_left hx') y ((two hy).resolve_left hy') hxy
  obtain ⟨g,hg⟩ := exists_color_of_dense_open (pO.inter qO) (isOpen_iUnion hpO) hden f hf
  let U := (P ∩ Q) ∩ interior {x | g x = 0}
  let V := (P ∩ Q) ∩ interior {x | g x = 1}
  have hU {x} (hx : x ∈ U) : g x = 0 := interior_subset (s := {x | g x = 0}) hx.2
  have hV {x} (hx : x ∈ V) : g x = 1 := interior_subset (s := {x | g x = 1}) hx.2
  apply no_collar P Q U V D pO qO ((pO.inter qO).inter isOpen_interior)
    ((pO.inter qO).inter isOpen_interior) dF
    (disjoint_left.mpr fun x hx hy ↦ (by decide : (0:Fin 2) ≠ 1) ((hU hx).symm.trans (hV hy)))
    hq_in hp_out ?_ J (by omega) hgood
    (fun x hx y hy h ↦ hg x hx.1 y hy.1 h ((hU hx).trans (hU hy).symm))
    (fun x hx y hy h ↦ hg x hx.1 y hy.1 h ((hV hx).trans (hV hy).symm))
  intro z hzD hr₀ hr₁ hzP hzQ
  obtain ⟨w,hwP,hwQ,hd⟩ := nei z hzD hr₀ hr₁
  have two2 (t : ℂ) : g t = 0 ∨ g t = 1 := by omega
  have hevt := LocalThree28.locally_eq_of_neighbor g (pO.inter qO) hg
    (fun z _ ↦ two2 z) (x := z) (w := w) ⟨hzP,hzQ⟩ ⟨hwP,hwQ⟩ ((dist_comm w z).trans hd)
  rcases two2 z with hz | hz
  · exact Or.inl ⟨⟨hzP,hzQ⟩,mem_interior_iff_mem_nhds.mpr (hz ▸ hevt)⟩
  · exact Or.inr ⟨⟨hzP,hzQ⟩,mem_interior_iff_mem_nhds.mpr (hz ▸ hevt)⟩
theorem no_closed_trijunction (O : Fin 5 → Set ℂ) (hpO : ∀ i, IsOpen (O i))
    (hden : Dense (⋃ i, O i)) (ind : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    (X : Fin 3 → Set ℂ) (hconn : ∀ i, IsPreconnected (X i)) {p : ℂ} (hp : ∀ i, p ∈ closure (X i))
    (hthree : ∀ i j, i ≠ j → HasThreePoints (closure (X i) ∩ closure (X j)))
    (tag : Fin 3 ↪ Fin 5) (hcol : ∀ i, X i ⊆ closure (O (tag i))) : False := by
  let T := Homeomorph.addRight p
  have ht : T 0 = p := zero_add _
  apply no_centered_closed_trijunction (fun i ↦ T ⁻¹' O i)
    (fun i ↦ (hpO i).preimage T.continuous) (by rw [←preimage_iUnion]; exact hden.preimage T.isOpenMap)
    (fun i x hx y hy h ↦ ind i (T x) hx (T y) hy (by simpa [T] using h))
    (fun i ↦ T ⁻¹' X i) (fun i ↦ T.isPreconnected_preimage.mpr (hconn i))
    (fun i ↦ (T.preimage_closure _).le (show T 0 ∈ closure (X i) by simpa only [ht] using hp i)) ?_ tag
    (fun i x hx ↦ (T.preimage_closure _).le (hcol i hx))
  intro i j hne
  obtain ⟨x,hx,y,hy,z,hz,hn⟩ := hthree i j hne
  have inc {s : Set ℂ} {v : ℂ} (hv : v ∈ closure s) : T.symm v ∈ closure (T ⁻¹' s) :=
    (T.preimage_closure _).le (by change T (T.symm v) ∈ closure s; simpa using hv)
  exact ⟨T.symm x,⟨inc hx.1,inc hx.2⟩,T.symm y,⟨inc hy.1,inc hy.2⟩,T.symm z,⟨inc hz.1,inc hz.2⟩,
    T.symm.injective.ne hn.1,T.symm.injective.ne hn.2.1,T.symm.injective.ne hn.2.2⟩
end Junction28
end

namespace Junction28
open Set
theorem three_of_preconnected {S : Set ℂ} (hconn : IsPreconnected S) (h : S.Nontrivial) : HasThreePoints S := by
  obtain ⟨a,ha,b,hb,hab⟩ := h
  have hd : 0 < dist a b := dist_pos.mpr hab
  obtain ⟨z,hz,he⟩ := hconn.intermediate_value ha hb (f := fun x ↦ dist a x)
    (continuous_const.dist continuous_id).continuousOn (show dist a b / 2 ∈ Icc (dist a a) (dist a b) from
      ⟨by simpa using half_pos hd |>.le, by linarith⟩)
  refine ⟨a,ha,b,hb,z,hz,hab,?_,?_⟩
  · rintro rfl
    simp at he
    linarith
  · rintro rfl
    linarith
private theorem hasThree_mono {α : Type*} {s t : Set α} (hs : HasThreePoints s) (hst : s ⊆ t) :
    HasThreePoints t := by
  obtain ⟨x,hx,y,hy,z,hz,h⟩ := hs
  exact ⟨x,hst hx,y,hst hy,z,hst hz,h⟩
theorem no_three_pair_arms (O : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (ind : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    (tag : Fin 3 ↪ Fin 5) {p : ℂ} (F : Fin 3 → Set ℂ)
    (hf : ∀ i, IsPreconnected (F i)) (hn : ∀ i, (F i).Nontrivial) (hp : ∀ i, p ∈ F i)
    (hm : ∀ i, F i ⊆ closure (O (tag i)) ∩ closure (O (tag (i + 1)))) : False := by
  let X (i : Fin 3) := F i ∪ F (i - 1)
  have hL (i : Fin 3) : F i ⊆ X i := subset_union_left
  have hR (i : Fin 3) : F i ⊆ X (i+1) := by
    dsimp only [X]; rw [add_sub_cancel_right]; exact subset_union_right
  apply no_closed_trijunction O hO hd ind X (fun i ↦ (hf i).union p (hp i) (hp (i-1)) (hf _))
    (fun i ↦ subset_closure (hL i (hp i))) ?_ tag ?_
  · intro i j hij
    have edges : ∀ k l : Fin 3, k ≠ l → l = k+1 ∨ k = l+1 := by decide
    rcases edges i j hij with rfl | rfl
    · exact hasThree_mono (three_of_preconnected (hf i) (hn i))
        (fun x hx ↦ ⟨subset_closure (hL _ hx),subset_closure (hR _ hx)⟩)
    · exact hasThree_mono (three_of_preconnected (hf j) (hn j))
        (fun x hx ↦ ⟨subset_closure (hR _ hx),subset_closure (hL _ hx)⟩)
  · intro i x hx
    rcases hx with h | h
    · exact (hm i h).1
    · simpa using (hm _ h).2
private def tag3 (i j k : Fin 5) (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k) : Fin 3 ↪ Fin 5 where
  toFun := ![i,j,k]
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [h,h',h'', Ne.symm h, Ne.symm h', Ne.symm h'']
theorem triple_totallyDisconnected (O : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (ind : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    {i j k : Fin 5} (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k) :
    IsTotallyDisconnected (closure (O i) ∩ closure (O j) ∩ closure (O k)) := by
  intro t ht hc x hx y hy
  by_contra hxy
  let tag := tag3 i j k h h' h''
  have hs : t.Nontrivial := ⟨x,hx,y,hy,hxy⟩
  apply no_closed_trijunction O hO hd ind (fun _ ↦ t) (fun _ ↦ hc) (fun _ ↦ subset_closure hx)
    (fun _ _ _ ↦ hasThree_mono (three_of_preconnected hc hs) (fun z hz ↦ ⟨subset_closure hz, subset_closure hz⟩)) tag
  intro l z hz
  have hh := ht hz
  fin_cases l
  · exact hh.1.1
  · exact hh.1.2
  · exact hh.2
theorem closed_TD_highMultiplicity (O : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (ind : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) :
    IsClosed (tripleLocus (fun i ↦ closure (O i))) ∧ IsTotallyDisconnected (tripleLocus (fun i ↦ closure (O i))) :=
  ⟨isClosed_tripleLocus _ (fun _ ↦ isClosed_closure), isTotallyDisconnected_tripleLocus _ (fun _ ↦ isClosed_closure)
    (fun _ _ _ h h' h'' ↦ triple_totallyDisconnected O hO hd ind h h' h'')⟩
end Junction28

#print axioms Junction28.no_three_pair_arms
#print axioms Junction28.closed_TD_highMultiplicity
