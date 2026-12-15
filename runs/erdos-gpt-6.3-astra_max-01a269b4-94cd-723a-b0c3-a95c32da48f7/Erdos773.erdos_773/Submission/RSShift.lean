import Submission.RSMajor

/-! # Extracting a progression from a large weighted quadratic sum

Average translates by multiples of the period of the envelope. The box boundary
and the variation of the envelope are both small on this scale. -/
noncomputable section
namespace E773.GM
open Filter Finset

private lemma scaled_sum_le {α : Type*} {s : Finset α} {f : α → ℂ} {c E : ℝ}
    (hc : 0 ≤ c) (h : ∀ a ∈ s, c * ‖f a‖ ≤ E) :
    c * ‖∑ a ∈ s, f a‖ ≤ s.card * E := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le s f) hc).trans ?_
  rw [mul_sum]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

private lemma box_size {T : ℕ} (hT : 0 < T) : ((box T).card : ℝ) ≤ 9 * (T:ℝ)^2 := by
  have h : (box T).card ≤ 9*T^2 := by
    rw [card_box, show 9*T^2 = (3*T)^2 by ring]
    exact Nat.pow_le_pow_left (by omega) _
  exact_mod_cast h

/-- Compare the two translates with the same slightly larger box. -/
private lemma translate_box {T L : ℕ} (hT : 0 < T) (hL : L ≤ T) {d : ZZ} (hd : d ∈ box L)
    {K : ℝ} {f : Field2} (hf : ∀ a, ‖f a‖ ≤ K) :
    ‖(∑ a ∈ box T, f a) - ∑ a ∈ box T, f (a+d)‖ ≤ 32 * (T:ℝ) * L * K := by
  have hk := (norm_nonneg _).trans (hf 0)
  have band (s : Finset ZZ) (hs : s ⊆ box (T+L)) (hs' : s.card = (box T).card) :
      ‖(∑ a ∈ box (T+L), f a) - ∑ a ∈ s, f a‖ ≤ 16 * (T:ℝ) * L * K := by
    have hb : (box (T+L) \ s).card ≤ 16*T*L := by
      rw [card_sdiff_of_subset hs, hs', card_box, card_box, Nat.sub_le_iff_le_add]
      nlinarith [Nat.mul_le_mul_right L hL, Nat.mul_le_mul_right L (show 1 ≤ T from hT)]
    rw [← sum_sdiff_eq_sub hs]
    calc
      _ ≤ ∑ _a ∈ box (T+L) \ s, K := norm_sum_le_of_le _ fun a _ => hf a
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hk
  have h₁ : box T ⊆ box (T+L) := fun _ ha =>
    mem_box_max.mpr ((mem_box_max.mp ha).trans (Nat.le_add_right _ _))
  have h₂ : (box T).image (fun a => a+d) ⊆ box (T+L) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨ha₁,ha₂⟩ := max_le_iff.mp (mem_box_max.mp ha)
    obtain ⟨hd₁,hd₂⟩ := max_le_iff.mp (mem_box_max.mp hd)
    exact mem_box_max.mpr <| max_le
      ((Int.natAbs_add_le a.1 d.1).trans (Nat.add_le_add ha₁ hd₁))
      ((Int.natAbs_add_le a.2 d.2).trans (Nat.add_le_add ha₂ hd₂))
  have he := band _ h₂ (card_image_of_injective _ (add_left_injective d))
  rw [sum_image (add_left_injective d).injOn] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ a ∈ box (T+L), f a) _).trans ?_
  rw [norm_sub_rev (∑ a ∈ box T, f a)]
  linarith only [band _ h₁ rfl, he]

private def offset (m : ℕ) (t : ℤ) (v : ZZ) : ZZ := ((m:ℤ)*t*v.1, (m:ℤ)*t*v.2)

private lemma offset_mem {J : ℕ} {t : ℤ} {v : ZZ} (ht : t ∈ Ico (0:ℤ) J) (hv : v ∈ box 1)
    (m : ℕ) : offset m t v ∈ box (m*J) := by
  have ht' : t.natAbs ≤ J := by rw [mem_Ico] at ht; omega
  have coord {x : ℤ} (hx : x.natAbs ≤ 1) : ((m:ℤ)*t*x).natAbs ≤ m*J := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht') hx).trans_eq (mul_one _)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (mem_box_max.mp hv)
  exact mem_box_max.mpr (max_le (coord h₁) (coord h₂))

private lemma eval_offset (P : Quad) (a v : ZZ) (m : ℕ) (t : ℤ) :
    P.eval (a + offset m t v) = P.eval a + P.line a v m t := by
  simp only [Quad.eval, Quad.line, Quad.lead, Quad.deriv, offset, Prod.fst_add, Prod.snd_add,
    Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

private def frozen (T m : ℕ) (P : Quad) (w : Field2) (v : ZZ) (t : ℤ) : ℂ :=
  ∑ a ∈ box T, e (P.eval a) * w a * e (P.line a v m t)

/-- One translate, with an error scaled by `c` to allow absorption into the main sum. -/
private lemma shift_error {T J r n m b : ℕ} {P : Quad} {w : Field2} {K c : ℝ}
    {v : ZZ} (hv : v ∈ box 1) (hw : Slow r n b m K w)
    (hn : 0 < n) (hT : 0 < T) (hc : 0 ≤ c) (hL : m*J ≤ T)
    (hs : c * K * ((m*J:ℕ):ℝ) ≤ T) (hu : c * K * (r:ℝ)^b * ((m*J:ℕ):ℝ) ≤ n)
    {t : ℤ} (ht : t ∈ Ico (0:ℤ) J) :
    c * ‖quadSum T P w - frozen T m P w v t‖ ≤ 50 * (T:ℝ)^2 := by
  let d := offset m t v
  let L := m*J
  let S := ∑ a ∈ box T, e (P.eval (a+d)) * w (a+d)
  have hd : d ∈ box L := offset_mem ht hv m
  have hk := (norm_nonneg _).trans (hw.1 0)
  have hbound : c * ‖quadSum T P w - S‖ ≤ 32 * (T:ℝ)^2 := by
    calc
      _ ≤ c * (32 * (T:ℝ) * L * K) := mul_le_mul_of_nonneg_left
        (translate_box hT hL hd (f := fun a => e (P.eval a) * w a)
          (fun a => by simpa using hw.1 a)) hc
      _ = 32 * T * (c * K * (L:ℝ)) := by ring
      _ ≤ 32 * T * (T:ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have hdist (a : ZZ) : ‖emb (a+d) - emb a‖ ≤ 2 * (L:ℝ) := by
    rw [show emb (a+d) - emb a = emb d by simp [emb]; ring]
    refine (norm_emb_bounds d).2.trans ?_
    have h := mem_box_max.mp hd
    exact_mod_cast show d.1.natAbs + d.2.natAbs ≤ 2*L by omega
  have hfreeze : c * ‖S - frozen T m P w v t‖ ≤ (box T).card * (2:ℝ) := by
    unfold S frozen
    rw [← sum_sub_distrib]
    apply scaled_sum_le hc
    intro a _
    have hmod : GU.ofInt m (a+d) = GU.ofInt m a := by simp [GU.ofInt, d, offset]
    rw [eval_offset, e_add, mul_right_comm (e (P.eval a)) (w a), ← mul_sub,
      norm_mul, norm_mul, norm_e, norm_e, one_mul, one_mul]
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
    calc
      _ = c * (‖w (a+d) - w a‖ * n) := mul_assoc _ _ _
      _ ≤ c * (K * (r:ℝ)^b * (2 * L)) := mul_le_mul_of_nonneg_left
        ((hw.2 _ _ hmod).trans (mul_le_mul_of_nonneg_left (hdist a) (by positivity))) hc
      _ = 2 * (c * K * (r:ℝ)^b * L) := by ring
      _ ≤ 2 * (n:ℝ) := mul_le_mul_of_nonneg_left hu (by norm_num)
  have htri := norm_sub_le_norm_sub_add_norm_sub (quadSum T P w) S (frozen T m P w v t)
  linarith only [mul_le_mul_of_nonneg_left htri hc, hbound, hfreeze, box_size hT]

/-- Summing the translates separates off a progression at each base point. -/
private lemma large_line {T J r n m B : ℕ} {P : Quad} {w : Field2} {K k : ℝ} {v a : ZZ}
    (hv : v ∈ box 1) (hw : Slow r n (B-10) m K w) (hB : 10 ≤ B) (hr : 0 < r)
    (hn : 0 < n) (hJ : r^B * J = n) (hT : n ≤ r*T) (hm : m ≤ r)
    (hk : 0 ≤ k) (hs : 100 * k * K * m ≤ r) (hbig : (T:ℝ)^2 ≤ k * ‖quadSum T P w‖)
    (hmax : ∀ y ∈ box T, ‖lineSum J m P y v‖ ≤ ‖lineSum J m P a v‖) :
    (J:ℝ) ≤ 18 * k * K * ‖lineSum J m P a v‖ := by
  have hT' : 0 < T := Nat.pos_of_mul_pos_left (hn.trans_le hT)
  have hK := (norm_nonneg _).trans (hw.1 0)
  have hJT : r*J ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hr
    calc
      _ = r^2 * J := by ring
      _ ≤ r^B * J := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr (by omega))
      _ = n := hJ
      _ ≤ _ := hT
  have hL := (Nat.mul_le_mul_right J hm).trans hJT
  have hs₁ : 100 * k * K * ((m*J:ℕ):ℝ) ≤ T := by
    rw [Nat.cast_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg J)).trans (by exact_mod_cast hJT)
  have hs₂ : 100 * k * K * (r:ℝ)^(B-10) * ((m*J:ℕ):ℝ) ≤ n := by
    calc
      _ = (100 * k * K * m) * (r:ℝ)^(B-10) * J := by push_cast; ring
      _ ≤ (r:ℝ) * (r:ℝ)^(B-10) * J := by gcongr
      _ ≤ _ := by
        have h : r * r^(B-10) * J ≤ n := by
          rw [← hJ, ← pow_succ']
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr (by omega))
        exact_mod_cast h
  let F := frozen T m P w v
  let I := Ico (0:ℤ) J
  have hI : I.card = J := by simp [I]
  have herr : 100 * k * ‖(J:ℂ) * quadSum T P w - ∑ t ∈ I, F t‖ ≤ J * (50 * (T:ℝ)^2) := by
    have heq : (J:ℂ) * quadSum T P w = ∑ _t ∈ I, quadSum T P w := by
      rw [sum_const, nsmul_eq_mul, hI]
    rw [heq, ← sum_sub_distrib]
    have hc : 0 ≤ 100 * k := by positivity
    simpa only [hI] using scaled_sum_le (s := I) (f := fun t => quadSum T P w - F t) hc
      (fun _ ht => shift_error hv hw hn hT' hc hL hs₁ hs₂ ht)
  have hmain : ‖∑ t ∈ I, F t‖ ≤ 9 * (T:ℝ)^2 * (K * ‖lineSum J m P a v‖) := by
    unfold F frozen
    rw [sum_comm]
    calc
      _ ≤ ∑ _y ∈ box T, K * ‖lineSum J m P a v‖ := by
        apply norm_sum_le_of_le
        intro y hy
        rw [← mul_sum, norm_mul, norm_mul, norm_e, one_mul]
        exact mul_le_mul (hw.1 y) (hmax y hy) (norm_nonneg _) hK
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (box_size hT') (by positivity)
  have htri := norm_le_norm_sub_add ((J:ℂ) * quadSum T P w) (∑ t ∈ I, F t)
  rw [norm_mul, Complex.norm_natCast] at htri
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (T:ℝ)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg J),
    mul_le_mul_of_nonneg_left htri hk, herr, mul_le_mul_of_nonneg_left hmain hk]

theorem shiftTest [Scale] : ShiftTest := by
  intro B hB hB' P hP v hv
  obtain ⟨T,m,K,w,hm,hK,hw,hs⟩ := hP
  obtain ⟨k,hk,hk₀,hbig⟩ := hs.bound
  obtain ⟨l,rfl⟩ : ∃ l, val l = k := Quot.exists_rep _
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (vc_nonneg _)] at hbig
  let J (i : ℕ) := R i ^ (2*D-B)
  have hJ (i : ℕ) : R i ^ B * J i = N i := by
    unfold J N Q
    rw [← pow_add, Nat.add_sub_of_le (show B ≤ 2*D by have := D_big; omega), pow_mul]
  have hne : ∀ᶠ i in U, (box (T i)).Nonempty :=
    .of_forall fun _ => ⟨(0,0), mem_box.mpr ⟨zero_mem_bs _, zero_mem_bs _⟩⟩
  obtain ⟨a,ha,hmax⟩ := ev_max hne (fun i y => ‖lineSum (J i) (m i) (P i) y v‖)
  refine ⟨a,m,J,hm,?_,SLe.intro (((mild_num 18).mul hk).mul hK) (vn_nonneg _) ?_⟩
  · filter_upwards [hw,ha] with i hi hai
    exact ⟨hi.1, hJ i, mem_box_max.mpr ((mem_box_max.mp hai).trans hi.2.2.1)⟩
  have hsmall := (((mild_num 100).mul hk).mul hK).mul hm
  to_ev
  filter_upwards [hw,R_pos,N_pos,vn_le.mp hm.lt_rH.le,vle.mp hk₀,vle.mp hsmall.lt_rH.le,
    vle.mp hbig,hmax] with i hi hr hn hmr hl hsm hbi hmi
  exact large_line hv hi.2.2.2 hB hr hn (hJ i) hi.2.1 hmr hl hsm hbi hmi

end E773.GM
