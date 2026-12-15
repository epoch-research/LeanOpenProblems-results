import Submission.Stage
import Submission.ParamCount

/-! # Removing the cut and finding substantial inner sums

One L² input, in either endpoint, is enough: the single-coordinate fiber
bound and the average gcd give a second moment over the full domain.
- A sparse set of parameters therefore contributes negligibly by Cauchy–Schwarz.
- Substantial raw sums occur densely, even after avoiding thin strips about
  the axes and diagonals and coefficients with large gcd.
-/
noncomputable section
open Filter Finset
namespace E773
namespace HotAux

/-! ## The full second moment -/

private theorem fiber_sq {v : Fn} {n : ℕ} (hv : Supported n v) (s : Finset ZZ)
    (P : ZZ → ℤ) {b : ℝ} (h : ∀ x, ((s.filter fun a => P a = x).card : ℝ) ≤ b) :
    ∑ a ∈ s, ‖v (P a)‖ ^ 2 ≤ b * ∑ x ∈ bs n, ‖v x‖ ^ 2 := by
  calc
    _ = ∑ a ∈ s with P a ∈ bs n, ‖v (P a)‖ ^ 2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro a ha hna
      rw [hv _ (fun e => hna (mem_filter.mpr ⟨ha,e⟩)), norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ ≤ _ := by
      rw [← sum_fiberwise_eq_sum_filter _ _ P, Finset.mul_sum]
      refine sum_le_sum fun x _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (h x) (sq_nonneg _))
      rw [← nsmul_eq_mul, ← sum_const]
      exact le_of_eq (sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2])

private def Fibers (P : ZZ → ZZ → ℤ) : Prop :=
  ∀ {r : ℕ} {p : ZZ}, 1 ≤ r → p ∈ shell r → ∀ T : ℕ, ∀ x : ℤ,
    (((box T).filter fun a => P p a = x).card : ℝ) ≤ 1 + 2 * (T:ℝ) * p.1.gcd p.2 / r

variable [Scale]
variable {W : Weights} {f g h v : Fam}

private theorem fiber_bound {i : ℕ} (hr : 0 < R i) (hm : 0 < M i)
    {p : ZZ} (hp : p ∈ shell (R i)) :
    1 + 2 * (extent i : ℝ) * p.1.gcd p.2 / R i ≤ 41 * M i * (p.1.gcd p.2 : ℝ) := by
  have hg : 1 ≤ p.1.gcd p.2 := by
    apply Nat.pos_of_ne_zero
    intro he
    obtain ⟨hc,hd⟩ := Int.gcd_eq_zero_iff.mp he
    have := (mem_shell.mp hp).1
    simp [hc,hd,hr.ne'] at this
  have hone : (1 : ℝ) ≤ M i * (p.1.gcd p.2 : ℝ) := by
    exact_mod_cast Nat.mul_pos hm hg
  have he : 2 * (extent i : ℝ) * p.1.gcd p.2 / R i = 40 * ((M i : ℝ) * p.1.gcd p.2) := by
    rw [extent, spanR, Nat.cast_mul, Nat.cast_mul, div_eq_iff (by positivity : (R i:ℝ) ≠ 0)]
    push_cast
    ring
  rw [he, mul_assoc (41:ℝ)]
  linarith only [hone]

private def weighted (W : Weights) (f g h v : Fam) (i : ℕ) (p a : ZZ) : ℂ :=
  (W i p : ℂ) * term4 (f i) (g i) (h i) (v i) p a

private def energy (W : Weights) (f g h v : Fam) : H := val fun i =>
  ∑ p ∈ shell (R i), ∑ a ∈ box (extent i), ‖weighted W f g h v i p a‖ ^ 2

private theorem energy_bound {u : Fam} {P : ZZ → ZZ → ℤ} (hu : Ltwo u) (hP : Fibers P)
    {b : ℕ → ℝ} (hb : Mild (val b)) (hdom : ∀ᶠ i in U, ∀ p ∈ shell (R i), ∀ a,
      ‖weighted W f g h v i p a‖ ≤ b i * ‖u i (P p a)‖) :
    energy W f g h v ≪ₛ nH ^ 2 := by
  let G := val fun i => ∑ p ∈ shell (R i), (p.1.gcd p.2 : ℝ)
  calc
    _ ≪ₛ (val b ^ 2 * 41 * sqH u) * (nH * (mH * G)) := by
      apply SLe.of_le (val_nonneg fun i => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      to_ev
      filter_upwards [R_pos, M_pos, N_pos, hu.1, hdom] with i hr hm hn hsu hd
      simp only [Finset.mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hf := fiber_sq hsu (box (extent i)) (P p) fun x =>
        (hP hr hp _ x).trans (fiber_bound hr hm hp)
      rw [Minimize.sum_sq_eq _ (Nat.cast_ne_zero.mpr hn.ne')] at hf
      calc
        _ ≤ (b i)^2 * ∑ a ∈ box (extent i), ‖u i (P p a)‖^2 := by
          rw [Finset.mul_sum]
          exact sum_le_sum fun a _ => by
            rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hd p hp a) _
        _ ≤ _ := (mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans (le_of_eq (by ring))
    _ ≪ₛ nH * (mH * qH) := ((shell_gcd.mul_left mH).mul_left nH).smul
      (((hb.pow 2).mul (mild_num 41)).mul hu.2)
    _ = nH ^ 2 := by rw [mul_comm mH qH, ← nH_mul, sq]

/-- The two cases use the indicated fiber estimate directly, without a symmetry of `W`. -/
private theorem endpoint_energy (hw : BddW W) (hg : Bdd g) (hh : Bdd h)
    (hend : (Bdd f ∧ Ltwo v) ∨ (Ltwo f ∧ Bdd v)) : energy W f g h v ≪ₛ nH ^ 2 := by
  obtain ⟨w,hw,hw'⟩ := hw
  obtain ⟨b,hb,hb'⟩ := hg.2
  obtain ⟨c,hc,hc'⟩ := hh.2
  rcases hend with ⟨hf,hv⟩|⟨hf,hv⟩
  · obtain ⟨a,ha,ha'⟩ := hf.2
    refine energy_bound hv (P := P4) (fun hr hp => fiber_P4_le hr hp)
      (b := fun i => w i * (a i * b i * c i)) (hw.mul ((ha.mul hb).mul hc)) ?_
    filter_upwards [hw',ha',hb',hc'] with i hwi hai hbi hci
    intro p hp z
    have hwp := hwi p hp
    have hw0 := (abs_nonneg _).trans hwp
    have ha0 := hai.nonneg
    have hb0 := hbi.nonneg
    have hc0 := hci.nonneg
    simp only [weighted, term4, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_assoc (w i)]
    gcongr <;> first | exact hai _ | exact hbi _ | exact hci _
  · obtain ⟨d,hd,hd'⟩ := hv.2
    refine energy_bound hf (P := P1) (fun hr hp => fiber_P1_le hr hp)
      (b := fun i => w i * (b i * c i * d i)) (hw.mul ((hb.mul hc).mul hd)) ?_
    filter_upwards [hw',hb',hc',hd'] with i hwi hbi hci hdi
    intro p hp z
    have hwp := hwi p hp
    have hw0 := (abs_nonneg _).trans hwp
    have hb0 := hbi.nonneg
    have hc0 := hci.nonneg
    have hd0 := hdi.nonneg
    simp only [weighted, term4, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ w i * (‖f i (P1 p z)‖ * b i * c i * d i) := by
        gcongr <;> first | exact hbi _ | exact hci _ | exact hdi _
      _ = _ := by ring

/-! ## Restriction to arbitrary subdomains -/

omit [Scale] in
private theorem cs {α : Type*} (s : Finset α) (c : α → ℂ) :
    ‖∑ a ∈ s, c a‖ ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖c a‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun a => ‖c a‖)

omit [Scale] in
private theorem domain_cs {r T : ℕ} {s : Finset ZZ} {A : ZZ → Finset ZZ}
    (hs : s ⊆ shell r) (ha : ∀ p, A p ⊆ box T) (c : ZZ → ZZ → ℂ) :
    ‖∑ p ∈ s, ∑ a ∈ A p, c p a‖ ^ 2 ≤
      ((∑ p ∈ s, (A p).card : ℕ) : ℝ) * ∑ p ∈ shell r, ∑ a ∈ box T, ‖c p a‖ ^ 2 := by
  have hc := cs (s.sigma (α := fun _ => ZZ) A) fun z => c z.1 z.2
  simp only [sum_sigma, card_sigma] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine le_trans (sum_le_sum fun p _ =>
    sum_le_sum_of_subset_of_nonneg (ha p) fun _ _ _ => sq_nonneg _) ?_
  exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _

private def restrictForm (W : Weights) (f g h v : Fam) (S : ℕ → Finset ZZ)
    (A : ℕ → ZZ → Finset ZZ) (i : ℕ) : ℂ :=
  ((N i:ℂ)^2)⁻¹ * ∑ p ∈ S i, (W i p:ℂ) *
    ∑ a ∈ A i p, term4 (f i) (g i) (h i) (v i) p a

private theorem restrict_cs (he : energy W f g h v ≪ₛ nH ^ 2)
    {S : ℕ → Finset ZZ} {A : ℕ → ZZ → Finset ZZ}
    (hs : ∀ i, S i ⊆ shell (R i)) (ha : ∀ i p, A i p ⊆ box (extent i)) :
    vc (restrictForm W f g h v S A) ^ 2 ≪ₛ
      (vn fun i => ∑ p ∈ S i, (A i p).card) / nH ^ 2 := by
  let x := vn fun i => ∑ p ∈ S i, (A i p).card
  have hb := (he.mul_left x).div_right ((nH ^ 2)^2)
  rw [show x * nH ^ 2 / (nH ^ 2)^2 = x / nH ^ 2 from by
    rw [sq (nH ^ 2), mul_div_mul_right _ _ (pow_ne_zero _ nH_pos.ne')]] at hb
  refine (SLe.of_le (sq_nonneg _) ?_).trans hb
  to_ev
  refine .of_forall fun i => ?_
  simp only [restrictForm, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  rw [mul_pow, inv_pow, div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [Finset.mul_sum, weighted] using domain_cs (hs i) (ha i) (weighted W f g h v i)

private theorem span_mul (i : ℕ) : R i * spanR i = N i := by
  rw [spanR, ← mul_assoc, ← sq, N_eq, Q]

private theorem span_sq : qH * vn spanR ^ 2 = nH ^ 2 := by
  rw [qH_eq, ← mul_pow, ← vn_mul, show (fun i => R i * spanR i) = N from funext span_mul]

private theorem cut_count {i : ℕ} (hr : 0 < R i) (hm : 0 < M i) :
    (∑ p ∈ shell (R i), ((box (extent i)).filter fun a => ¬ Clean p a).card) * R i ≤
      67200 * N i ^ 2 := by
  have hs : R i ≤ spanR i := Nat.le_mul_of_pos_right _ hm
  have ht : extent i + 1 ≤ 21 * spanR i := by unfold extent; omega
  calc
    _ ≤ 128 * (R i * (21*spanR i)^2 + (2*R i)^2 * (21*spanR i)) * R i := by
      refine Nat.mul_le_mul_right _ ((card_not_clean_le _ _).trans ?_)
      gcongr; omega
    _ = 128 * (R i * (21*spanR i)^2 + R i * R i * 84 * spanR i) * R i := by ring
    _ ≤ 128 * (R i * (21*spanR i)^2 + R i * spanR i * 84 * spanR i) * R i := by gcongr
    _ = _ := by rw [← span_mul i]; ring

/-- The discarded parameter set has density `O(1/R)` in the full box. -/
private theorem cut_tiny (he : energy W f g h v ≪ₛ nH ^ 2) :
    Tiny (vc (fun i => L W f g h v i - LF W f g h v i)) := by
  let S i := shell (R i)
  let A i p := (box (extent i)).filter fun a => ¬ Clean p a
  have hc := restrict_cs he (S := S) (A := A) (fun _ => Subset.rfl) (fun _ _ => filter_subset _ _)
  have heq (i : ℕ) : L W f g h v i + restrictForm W f g h v S A i = LF W f g h v i := by
    rw [L, form4, restrictForm, LF, full4, ← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_add]
    exact congrArg _ (sum_filter_add_sum_filter_not _ (Clean p) _)
  have hn : vc (fun i => L W f g h v i - LF W f g h v i) = vc (restrictForm W f g h v S A) := by
    to_ev
    exact .of_forall fun i => by rw [← heq i, sub_add_cancel_left, norm_neg]
  rw [hn]
  apply Tiny.of_pow (n := 2)
  apply hc.tiny
  apply tiny_of_rH
  apply SLe.intro (mild_num 67200) (mul_nonneg (div_nonneg (vn_nonneg _) (sq_nonneg _)) rH_pos.le)
  rw [mul_one, div_mul_eq_mul_div, div_le_iff₀ (pow_pos nH_pos _)]
  to_ev
  filter_upwards [R_pos, M_pos] with i hr hm
  exact_mod_cast cut_count hr hm

/-! ## Large raw sums -/

private theorem box_size : sz (fun i => box (extent i)) ≪ₛ vn spanR ^ 2 := by
  apply SLe.intro (mild_num 1681) (sz_nonneg _)
  to_ev
  filter_upwards [R_pos, M_pos] with i hr hm
  have hs : 0 < spanR i := Nat.mul_pos hr hm
  have hl : (box (extent i)).card ≤ 1681 * spanR i ^ 2 := by
    rw [card_box, extent, show 1681 * spanR i ^ 2 = (41*spanR i)^2 by ring]
    gcongr; omega
  exact_mod_cast hl

private theorem shell_size {S : ℕ → Finset ZZ} (hs : ∀ i, S i ⊆ shell (R i)) : sz S ≪ₛ qH := by
  apply SLe.intro (mild_num 25) (sz_nonneg _)
  to_ev
  filter_upwards [R_pos] with i hr
  have hl : (S i).card ≤ 25 * Q i := by
    refine (card_le_card ((hs i).trans (shell_subset_box _))).trans ?_
    rw [card_box, Q, show 25 * R i ^ 2 = (5 * R i)^2 by ring]
    gcongr; omega
  exact_mod_cast hl

private def innerSum (f g h v : Fam) (i : ℕ) (p : ZZ) :=
  raw (extent i) p (f i) (g i) (h i) (v i)

private def rows (W : Weights) (f g h v : Fam) (S : ℕ → Finset ZZ) (i : ℕ) : ℂ :=
  ((N i:ℂ)^2)⁻¹ * ∑ p ∈ S i, (W i p:ℂ) * innerSum f g h v i p

private theorem rows_cs (he : energy W f g h v ≪ₛ nH ^ 2)
    {S : ℕ → Finset ZZ} (hs : ∀ i, S i ⊆ shell (R i)) :
    vc (rows W f g h v S) ^ 2 ≪ₛ sz S / qH := by
  have hc := restrict_cs he hs (A := fun i _ => box (extent i)) (fun _ _ => Subset.rfl)
  have hsize : (vn fun i => ∑ _p ∈ S i, (box (extent i)).card) ≪ₛ sz S * vn spanR ^ 2 := by
    simp only [sum_const, smul_eq_mul, vn_mul]
    exact box_size.mul_left (sz S)
  have ht := hc.trans (hsize.div_right (nH ^ 2))
  have hpos : 0 < vn spanR := vlt.mpr <| (R_pos.and M_pos).mono fun _ h =>
    Nat.cast_pos.mpr (Nat.mul_pos h.1 h.2)
  rw [← span_sq, mul_div_mul_right _ _ (pow_ne_zero _ hpos.ne')] at ht
  exact ht

private theorem tiny_of_big_mul {b x : H} (hb : ¬Mild b) (h : Mild (b*x)) : Tiny x := by
  have hb' : b ≠ 0 := by rintro rfl; exact hb mild_zero
  have ht := (Tiny.of_big hb).mul h
  rwa [inv_mul_cancel_left₀ hb'] at ht

/-- Sums below the `1/k` threshold contribute negligibly for any nonmoderate `k`. -/
private theorem rows_small (hw : BddW W) {k : ℕ → ℕ} (hk : ¬Mild (vn k))
    {S : ℕ → Finset ZZ} (hs : ∀ i, S i ⊆ shell (R i))
    (hlo : ∀ i, ∀ p ∈ S i, k i * ‖innerSum f g h v i p‖ ≤ (spanR i:ℝ)^2) :
    Tiny (vc (rows W f g h v S)) := by
  obtain ⟨w,hw,hwe⟩ := hw
  apply tiny_of_big_mul hk
  suffices hb : vn k * vc (rows W f g h v S) * nH ^ 2 ≪ₛ nH ^ 2 by
    simpa only [mul_div_cancel_right₀ _ (pow_ne_zero _ nH_pos.ne')] using hb.mild_div
  calc
    _ ≪ₛ sz S * vn spanR ^ 2 := by
      apply SLe.intro hw.abs (mul_nonneg (mul_nonneg (vn_nonneg _) (vc_nonneg _)) (sq_nonneg _))
      to_ev
      filter_upwards [hwe,N_pos] with i hwi hn
      rw [rows, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_assoc,
        mul_comm _ ((N i:ℝ)^2), mul_inv_cancel_left₀ (by positivity : (N i:ℝ)^2 ≠ 0)]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
      rw [Finset.mul_sum, mul_left_comm |w i|, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun p hp => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
      exact mul_le_mul ((hwi p (hs i hp)).trans (le_abs_self _)) (hlo i p hp)
        (by positivity) (abs_nonneg _)
    _ ≪ₛ qH * vn spanR ^ 2 := (shell_size hs).mul_right _
    _ = nH ^ 2 := span_sq

private def largeRows (f g h v : Fam) (i k : ℕ) : Finset ZZ :=
  (shell (R i)).filter fun p => (spanR i:ℝ)^2 ≤ k * ‖innerSum f g h v i p‖

private theorem large_dense (hw : BddW W) (he : energy W f g h v ≪ₛ nH ^ 2)
    (hl : ¬Tiny (vc (LF W f g h v))) {k : ℕ → ℕ} (hk : ¬Mild (vn k)) :
    ¬Tiny (sz (fun i => largeRows f g h v i (k i)) / qH) := by
  let S i := largeRows f g h v i (k i)
  let B i := shell (R i) \ S i
  have hs (i) : S i ⊆ shell (R i) := filter_subset _ _
  have hb (i) : B i ⊆ shell (R i) := sdiff_subset
  have hlo (i) (p) (hp : p ∈ B i) : k i * ‖innerSum f g h v i p‖ ≤ (spanR i:ℝ)^2 := by
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    exact le_of_not_ge fun h => hn (mem_filter.mpr ⟨hp,h⟩)
  intro hthin
  have ht := ((rows_cs he hs).tiny hthin).of_pow
  have hsmall := rows_small hw hk hb hlo
  apply hl
  apply (hsmall.add ht).mono (vc_nonneg _)
  to_ev
  refine .of_forall fun i => ?_
  have heq : LF W f g h v i = rows W f g h v B i + rows W f g h v S i := by
    rw [rows, rows, ← mul_add, sum_sdiff (hs i)]
    rfl
  rw [heq]
  exact norm_add_le _ _

/-! ## Geometry of the good coefficients -/

section Strips
omit [Scale]

/-- Cover the four thin strips by images of a single rectangle. -/
private def strips (r k : ℕ) : Finset ZZ :=
  let B := bs (2*r) ×ˢ bs (r/k)
  (B ∪ B.image Prod.swap) ∪
    (B.image (fun z => (z.1,z.1-z.2)) ∪ B.image (fun z => (z.1,z.2-z.1)))

private def exceptions (r k : ℕ) : Finset ZZ :=
  strips r k ∪ ((shell r).filter fun p => k < p.1.gcd p.2)

private theorem strips_bound {r k : ℕ} (hr : 0 < r) (hkr : k ≤ r) :
    k * (strips r k).card ≤ 60 * r ^ 2 := by
  let B := bs (2*r) ×ˢ bs (r/k)
  have hc : (strips r k).card ≤ 4 * B.card := by
    have h₁ : (B ∪ B.image Prod.swap).card ≤ B.card + B.card :=
      (card_union_le _ _).trans (add_le_add le_rfl card_image_le)
    have h₂ (f g : ZZ → ZZ) : (B.image f ∪ B.image g).card ≤ B.card + B.card :=
      (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    exact (card_union_le _ _).trans ((add_le_add h₁ (h₂ _ _)).trans (by omega))
  have hw : (2*(r/k)+1)*k ≤ 3*r := by
    rw [add_mul, one_mul, mul_assoc]
    have := Nat.div_mul_le_self r k
    omega
  refine (Nat.mul_le_mul_left k hc).trans ?_
  unfold B
  rw [card_product, card_bs, card_bs]
  calc
    _ = 4*(2*(2*r)+1)*((2*(r/k)+1)*k) := by ring
    _ ≤ 4*(5*r)*(3*r) := by gcongr; omega
    _ = _ := by ring

private theorem exceptions_bound {r k : ℕ} (hr : 0 < r) (hkr : k ≤ r) :
    k * (exceptions r k).card ≤ 60 * r ^ 2 + ∑ p ∈ shell r, p.1.gcd p.2 := by
  let G := (shell r).filter fun p => k < p.1.gcd p.2
  refine (Nat.mul_le_mul_left k (card_union_le (strips r k) G)).trans ?_
  rw [mul_add]
  refine add_le_add (strips_bound hr hkr) ?_
  calc
    k * G.card = ∑ _p ∈ G, k := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ G, p.1.gcd p.2 := sum_le_sum fun p hp => (mem_filter.mp hp).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

private theorem outside_prod {r k : ℕ} (hk : 0 < k) {x y : ℤ}
    (hx : x ∉ bs (r/k)) (hy : y ∉ bs (r/k)) :
    (r:ℤ)^2 ≤ ((k^2 : ℕ) : ℤ) * |x*y| := by
  have h {t : ℤ} (ht : t ∉ bs (r/k)) : (r:ℤ) ≤ k * |t| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_mul, Int.ofNat_le, mul_comm]
    exact le_of_not_ge fun e => ht (mem_bs.mpr ((Nat.le_div_iff_mul_le hk).mpr e))
  rw [sq, Int.natCast_pow, sq, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul (h hx) (h hy) (by positivity) (by positivity)

private theorem good_outside {r k : ℕ} (hk : 0 < k) {p : ZZ} (hp : p ∈ shell r)
    (hne : p ∉ exceptions r k) : Good r (k^2) p := by
  obtain ⟨hc,hd⟩ := mem_box.mp (shell_subset_box _ hp)
  have hg : p.1.gcd p.2 ≤ k := le_of_not_gt fun e =>
    hne (mem_union.mpr (.inr (mem_filter.mpr ⟨hp,e⟩)))
  have hs : p ∉ strips r k := fun e => hne (mem_union.mpr (.inl e))
  simp only [strips, mem_union] at hs
  have hc' : p.1 ∉ bs (r/k) := fun e => hs (.inl (.inr
    (mem_image.mpr ⟨(p.2,p.1), mem_product.mpr ⟨hd,e⟩, rfl⟩)))
  have hd' : p.2 ∉ bs (r/k) := fun e => hs (.inl (.inl (mem_product.mpr ⟨hc,e⟩)))
  have hm : p.1-p.2 ∉ bs (r/k) := fun e => hs (.inr (.inl
    (mem_image.mpr ⟨(p.1,p.1-p.2), mem_product.mpr ⟨hc,e⟩, Prod.ext rfl (sub_sub_cancel _ _)⟩)))
  have ha : p.1+p.2 ∉ bs (r/k) := fun e => hs (.inr (.inr
    (mem_image.mpr ⟨(p.1,p.1+p.2), mem_product.mpr ⟨hc,e⟩, Prod.ext rfl (add_sub_cancel_left _ _)⟩)))
  refine ⟨hp,hg.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _),?_,?_⟩
  · rw [pyV, sq_sub_sq]; exact outside_prod hk ha hm
  · rw [pyW, mul_assoc, abs_mul]
    exact (outside_prod hk hc' hd').trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (abs_nonneg _) (by norm_num)) (by positivity))

end Strips

private theorem exc_tiny {k : ℕ → ℕ} (hk : ¬ Mild (vn k)) (hkr : ∀ᶠ i in U, k i ≤ R i) :
    Tiny (sz (fun i => exceptions (R i) (k i)) / qH) := by
  apply tiny_of_big_mul hk
  rw [← mul_div_assoc]
  apply SLe.mild_div
  refine (SLe.of_le (mul_nonneg (vn_nonneg _) (sz_nonneg _)) ?_).trans
    (((SLe.refl qH).smul (mild_num 60)).add shell_gcd)
  to_ev
  filter_upwards [R_pos,hkr] with i hr hki
  rw [Q]
  exact_mod_cast exceptions_bound hr hki

private theorem sdiff_dense {A B : ℕ → Finset ZZ} (ha : ¬Tiny (sz A / qH))
    (hb : Tiny (sz B / qH)) : ¬Tiny (sz (fun i => A i \ B i) / qH) := by
  intro ht
  apply ha
  apply (ht.add hb).mono (div_nonneg (sz_nonneg _) qH_pos.le)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ qH_pos.le
  to_ev
  exact .of_forall fun i => by exact_mod_cast card_le_card_sdiff_add_card (s := A i) (t := B i)

/-! ## Choosing a moderate cutoff -/

/-- If all nonmoderate cutoffs up to `R` work, bound the failing cutoffs
uniformly by a moderate sequence, and then take its successor. -/
private theorem mild_cutoff {P : ℕ → ℕ → Prop}
    (h : ∀ k : ℕ → ℕ, ¬Mild (vn k) → (∀ᶠ i in U, k i ≤ R i) → ∀ᶠ i in U, P i (k i)) :
    ∃ k : ℕ → ℕ, Mild (vn k) ∧ ∀ᶠ i in U, 0 < k i ∧ P i (k i) := by
  obtain ⟨b,hb,hb'⟩ : ∃ b : ℕ → ℕ, Mild (vn b) ∧
      ∀ᶠ i in U, ∀ n : ℕ, ∃ t ≤ b i, (n ≤ R i → ¬P i n → n ≤ t) := by
    apply uniform_forall
    intro n
    by_cases hn : Mild (vn n)
    · exact ⟨n,hn,.of_forall fun _ _ _ => le_rfl⟩
    refine ⟨fun _ => 0, mild_const (↑(0:ℕ)), ev_imp.mpr ?_⟩
    intro hnr
    exact (h n hn hnr).mono fun _ hi hn' => (hn' hi).elim
  have hlt : ∀ᶠ i in U, b i < R i := by simpa using vlt.mp hb.lt_rH
  refine ⟨fun i => b i + 1, ?_, ?_⟩
  · rw [vn_add]; exact hb.add (mild_const (↑(1:ℕ)))
  filter_upwards [hb',hlt] with i hi hl
  obtain ⟨t,ht,hq⟩ := hi (b i + 1)
  exact ⟨Nat.succ_pos _, by_contra fun hn => (Nat.not_succ_le_self _) ((hq hl hn).trans ht)⟩

private theorem extract (hw : BddW W) (he : energy W f g h v ≪ₛ nH ^ 2)
    (hl : ¬Tiny (vc (L W f g h v))) : Hot f g h v := by
  have hlf : ¬Tiny (vc (LF W f g h v)) := by
    intro ht
    apply hl
    apply ((cut_tiny he).add ht).mono (vc_nonneg _)
    to_ev
    exact .of_forall fun _ => norm_le_norm_sub_add _ _
  let S i k := largeRows f g h v i k \ exceptions (R i) k
  obtain ⟨k,hk,hd⟩ : ∃ k : ℕ → ℕ, Mild (vn k) ∧ ∀ᶠ i in U, 0 < k i ∧
      (Q i : ℝ) ≤ k i * ((S i (k i)).card : ℝ) := by
    apply mild_cutoff (P := fun i t => (Q i : ℝ) ≤ t * ((S i t).card : ℝ))
    intro k hk hkr
    have hs := sdiff_dense (large_dense hw he hlf hk) (exc_tiny hk hkr)
    obtain ⟨b,hb,hq⟩ := SLe.of_not_tiny_div hs
    rw [abs_of_pos qH_pos, abs_of_nonneg (sz_nonneg _)] at hq
    have hbk := (le_abs_self b).trans (hb.lt_of_big hk).le
    rw [abs_of_nonneg (vn_nonneg _)] at hbk
    exact vle.mp (hq.trans (mul_le_mul_of_nonneg_right hbk (sz_nonneg _)))
  refine ⟨fun i => S i (k i), fun i => k i ^ 2, by rw [vn_pow]; exact hk.pow 2,
    SLe.intro hk qH_pos.le (vle.mpr (hd.mono fun _ hi => hi.2)), ?_⟩
  filter_upwards [hd] with i hi
  intro p hp
  obtain ⟨hrow,hn⟩ := mem_sdiff.mp hp
  obtain ⟨hs,hlarge⟩ := mem_filter.mp hrow
  exact ⟨good_outside hi.1 hs hn, hlarge.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_self_pow (by decide : 2 ≠ 0) _)) (norm_nonneg _))⟩

end HotAux

variable [Scale] {W : Weights} {f g h v : Fam}

/-- The cut can be removed with tiny error, with an L² input in the last slot. -/
theorem L_to_full (hw : BddW W) (hf : Bdd f) (hg : Bdd g) (hh : Bdd h) (hv : Ltwo v) :
    Tiny (vc (fun i => L W f g h v i - LF W f g h v i)) :=
  HotAux.cut_tiny (HotAux.endpoint_energy hw hg hh (.inl ⟨hf,hv⟩))

/-- A substantial form has substantial raw sums at densely many good coefficients. -/
theorem L_to_hot (hw : BddW W) (hf : Bdd f) (hg : Bdd g) (hh : Bdd h) (hv : Ltwo v)
    (hl : ¬Tiny (vc (L W f g h v))) : Hot f g h v :=
  HotAux.extract hw (HotAux.endpoint_energy hw hg hh (.inl ⟨hf,hv⟩)) hl

/-- The first-slot version uses `fiber_P1_le` and requires no weight symmetry. -/
theorem L_to_hot_first (hw : BddW W) (hv : Ltwo v) (hf : Bdd f) (hg : Bdd g) (hh : Bdd h)
    (hl : ¬Tiny (vc (L W v f g h))) : Hot v f g h :=
  HotAux.extract hw (HotAux.endpoint_energy hw hf hg (.inr ⟨hv,hh⟩)) hl

end E773
