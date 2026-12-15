import Submission.Rect
import Submission.Local
import Submission.PoleError
import Submission.Slant
/-! Summing the off-diagonal kernels up to a moving endpoint. -/
noncomputable section
namespace E821.Frame
open Finset Real
variable {a : Frame} {N M R H c : ℕ}

lemma Small.abs {α : ℕ → ℝ} (ha : a.Small N α) : a.Small N (fun n => |α n|) :=
  fun n hn => by simpa using ha n hn
lemma Tail.abs {D : Finset ℕ} {f : ℕ → ℝ} (hf : a.Tail N c D f) : a.Tail N c D (fun d => |f d|) :=
  ⟨hf.good, hf.size, fun n hn => by simpa using hf.bound n hn⟩

lemma small_sum (a : Frame) (N : ℕ) (hn : N ≤ a.X) (α : ℕ → ℝ) (ha : a.Small N α) (j : ℕ) (hj : j ≤ 500) :
    ∑ n ∈ a.pool N, |α n|^j ≤ (a.K:ℝ)^j * (2*N*a.K) := by
  have h : 2*N ≤ a.X^8 := calc
    _ ≤ a.X*a.X := Nat.mul_le_mul (le_trans (by decide) (a.kbig.trans a.kx)) hn
    _ ≤ _ := by rw [← pow_two]; exact Nat.pow_le_pow_right a.xpos (by decide)
  have hs : a.pool N ⊆ Icc 1 (2*N) := fun n he => mem_Icc.mpr
    ⟨(a.pool_rough he).1,(mem_Ico.mp (a.pool_dy N he)).2.le⟩
  have ht := a.moments.sum _ h j hj
  rw [Nat.cast_mul, Nat.cast_ofNat] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
    (fun n _ _ => pow_nonneg (tau_nonneg n) _)).trans ht) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun n he => by rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ha n he) _

lemma strips_corr (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α)
    (D : Finset ℕ) (f : ℕ → ℝ) (hf : a.Tail N c D f) (h : ℕ) (hh : h ∈ Icc 1 H)
    (j : ℕ) (hj : j ∈ Icc 1 (4*c)) :
    Strips (a.pool N ×ˢ a.pool N) (c*N^2) (16*(c*N^2)) (fun t => j*t.1*t.2)
      (fun t u => discrepancy R h α (a.val D f) (a.base D f h) t.1 t.2 u)
      ((R:ℝ)*(c*N^2:ℝ)/a.K^80000) := by
  let p := pole a.Q h (a.capped D f) (a.capped D f)
  let Z := c*N^2
  refine local_strip s α _ h hh p j hj ?_
  intro x y hx hy he
  let T := ((Z:ℝ)/a.K^100000)
  have hr (d : ℕ) (hd : d ≤ 4) (hdy : y ≤ 2^d*Z) :
      Bil (a.pool N) (a.pool N) (diff α (a.val D f) p h x y) ((2:ℝ)^d*T) := by
    induction d generalizing x y with
    | zero =>
      rw [pow_zero,one_mul] at hdy
      have hz : x = y := by unfold Z at *; omega
      intro g g' _ _; simp [diff,hz]; unfold T; positivity
    | succ d ih =>
      have hl : Z ≤ 2^d*Z := Nat.le_mul_of_pos_left _ (by positivity)
      have hu : 2^d*Z ≤ 8*Z := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (by decide) (show d ≤ 3 by omega))
      rw [pow_succ',mul_assoc] at hdy
      have hm : (↑(2^d*Z:ℕ):ℝ)/a.K^100000 = 2^d*T := by simp only [T,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_assoc]
      rw [pow_succ',mul_assoc,two_mul]
      have hp0 : 0 ≤ 2^d*T := by unfold T; positivity
      by_cases h1 : y ≤ 2^d*Z
      · exact (ih x y hx hy he (by omega) h1).mono (le_add_of_nonneg_right hp0)
      by_cases h2 : 2^d*Z ≤ x
      · exact (corr_rect s α ha D f hf h hh _ _ _ hl hu h2 hy hdy).mono
          (hm.le.trans (le_add_of_nonneg_right hp0))
      have H1 := ih x (2^d*Z) hx (le_of_not_ge h2) ((le_of_not_ge h1).trans he) (by omega) le_rfl
      have H2 := (corr_rect s α ha D f hf h hh _ _ _ hl hu le_rfl (le_of_not_ge h1) hdy).mono hm.le
      refine (H1.add H2).congr fun n _ k _ => ?_
      exact sum_Ico_consecutive _ (le_of_not_ge h2) (le_of_not_ge h1)
  refine (hr 4 (by decide) he).mono ?_
  unfold T Z
  push_cast
  have := s.cp; have := s.np; have := a.kr
  grow [a.k2]

lemma tie_bounds (R h n k : ℕ) : 0 ≤ tie R h n k ∧ tie R h n k ≤ 2*R := by
  unfold tie; split
  · rename_i hq
    have hh : h ≠ 0 := by rintro rfl; simp at hq; omega
    have hu : (n-k)/h < 2*R := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      rw [mul_comm]; omega)
    exact ⟨by positivity,by exact_mod_cast hu.le⟩
  · simp

lemma raw_abs (α : ℕ → ℝ) (D : Finset ℕ) (f : ℕ → ℝ) (h n k u : ℕ) :
    |raw α (a.val D f) h n k u| ≤ raw (fun n => |α n|) (a.val D (fun d => |f d|)) h n k u := by
  have he (n u : ℕ) : |rowTerm (a.val D f) n u| ≤ rowTerm (a.val D (fun d => |f d|)) n u := by
    unfold rowTerm
    split
    · rw [val, val, abs_mul,abs_of_nonneg (a.b.mark_nn ..)]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
        (sum_le_sum fun d hd => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)))
        (a.b.mark_nn ..)
      split <;> simp
    · simp
  simp only [raw,abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (he ..) (he ..) (abs_nonneg _)
    ((abs_nonneg _).trans (he ..))) (by positivity)

private def extra (a : Frame) (N R : ℕ) (α : ℕ → ℝ) (n k : ℕ) :=
  2*R * (|α n| * |α k| * (2*(a.K:ℝ)^12010 / (N:ℝ)^2))

private lemma diff_abs (s : a.Span N M R H c) (α : ℕ → ℝ) (D : Finset ℕ) (f : ℕ → ℝ)
    (hf : a.Tail N c D f) (h : ℕ) (hh : h ∈ Icc 1 H) (n k u : ℕ)
    (hn : n ∈ a.pool N) (hk : k ∈ a.pool N) :
    |discrepancy R h α (a.val D f) (a.base D f h) n k u| ≤
    discrepancy R h (fun n => |α n|) (a.val D (fun d => |f d|)) (a.base D (fun d => |f d|) h) n k u +
      a.extra N R α n k := by
  have hp := s.np
  have ht := tie_bounds R h n k
  have hnk : (N:ℝ)^2 ≤ (n:ℝ)*k := by
    rw [pow_two]; exact_mod_cast Nat.mul_le_mul (mem_Ico.mp (a.pool_dy _ hn)).1 (mem_Ico.mp (a.pool_dy _ hk)).1
  have h0 : (0:ℝ) ≤ n*(k:ℝ) := by positivity
  have hb := base_bound s D f hf h hh
  have hb' := (le_abs_self _).trans (base_bound s D _ hf.abs h hh)
  have he : |a.base D f h| / ((n:ℝ)*k) + a.base D (fun d => |f d|) h / ((n:ℝ)*k) ≤
      2*(a.K:ℝ)^12010 / (N:ℝ)^2 := by
    rw [← add_div]
    refine le_trans (div_le_div_of_nonneg_right (add_le_add hb hb') h0) ?_
    rw [← two_mul]; gcongr
  rw [discrepancy,discrepancy,extra,abs_mul,abs_of_nonneg ht.1]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2 (by positivity)))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ((abs_sub ..).trans ?_) ht.1
  rw [abs_mul,abs_mul,abs_div,abs_of_nonneg h0]
  linarith only [raw_abs (a:=a) α D f h n k u, mul_le_mul_of_nonneg_left he
    (show 0 ≤ |α n| * |α k| by positivity)]

private lemma extra_sum (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α) :
    (∑ t ∈ a.pool N ×ˢ a.pool N, a.extra N R α t.1 t.2) ≤ R*(a.K:ℝ)^12030 := by
  have hk := a.kr; have := s.rp; have := s.np
  have hs := small_sum a N s.nx α ha 1 (by decide)
  simp only [pow_one] at hs
  simp only [sum_product,extra,← mul_sum,← sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (by positivity) hs) (by positivity)) (by positivity)).trans ?_
  grow [a.k2]

lemma slope (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α)
    (D : Finset ℕ) (f : ℕ → ℝ) (hf : a.Tail N c D f) (h : ℕ) (hh : h ∈ Icc 1 H)
    (j : ℕ) (hj : j ∈ Icc 1 (4*c)) (hjc : c ≤ j) :
    |∑ n ∈ a.pool N, ∑ k ∈ a.pool N, ∑ u ∈ Ico (c*N^2) (j*n*k),
       discrepancy R h α (a.val D f) (a.base D f h) n k u| ≤ (R:ℝ)*c*N^2 / a.K^16000 := by
  let T := a.pool N ×ˢ a.pool N
  let Z := c*N^2
  let A := a.K^30000
  let B := Z/A+1
  have hk := a.kpos; have hk' := a.kr; have hr := s.rp; have hc := s.cp; have hn := s.np
  have ha0 : 0 < A := by unfold A; positivity
  have haz : A ≤ Z := by
    refine le_trans ?_ (s.bigR.trans (s.leN.trans ((Nat.le_pow (by decide : 0<2)).trans
      (Nat.le_mul_of_pos_left _ hc))))
    exact Nat.pow_le_pow_right hk (by decide)
  have hz : 0 < Z := ha0.trans_le haz
  have hB : (B:ℝ) ≤ 2*Z/(a.K:ℝ)^30000 := by
    rw [le_div_iff₀ (by positivity)]
    have : B*A ≤ 2*Z := by unfold B; rw [add_mul,one_mul]; have := Nat.div_mul_le_self Z A; omega
    unfold A at this
    exact_mod_cast this
  have hl : 16*Z < B*a.K^30002 := by
    have hb : Z < B*A := by unfold B; rw [mul_comm]; exact Nat.lt_mul_div_succ _ ha0
    calc
      16*Z = Z*16 := Nat.mul_comm _ _
      _ < (B*A)*16 := Nat.mul_lt_mul_of_pos_right hb (by decide)
      _ ≤ (B*A)*a.K^2 := Nat.mul_le_mul_left _
        ((show 16 ≤ a.K by exact le_trans (by decide) a.kbig).trans (Nat.le_pow (by decide)))
      _ = B*a.K^30002 := by unfold A; rw [mul_assoc B, ← pow_add]
  have hmem : ∀ t ∈ T, j*t.1*t.2 ∈ Icc Z (16*Z) := by
    rintro ⟨n,k⟩ h
    obtain ⟨hn,hk⟩ := mem_product.mp h
    obtain ⟨n1,n2⟩ := mem_Ico.mp (a.pool_dy _ hn)
    obtain ⟨k1,k2⟩ := mem_Ico.mp (a.pool_dy _ hk)
    refine mem_Icc.mpr ⟨?_,?_⟩
    · unfold Z; rw [pow_two,← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) n1) k1
    · exact (Nat.mul_le_mul (Nat.mul_le_mul (mem_Icc.mp hj).2 n2.le) k2.le).trans_eq (by unfold Z; ring)
  let E := (R:ℝ)*(c*N^2:ℝ)/a.K^80000
  have hs := strips_corr s α ha D f hf h hh j hj
  have hs' := strips_corr s _ ha.abs D _ hf.abs h hh j hj
  refine le_trans ?_ (show (a.K^30002:ℕ)*(2*E) + B*(R*(a.K:ℝ)^12030) ≤
      (R:ℝ)*c*N^2/a.K^16000 by
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB (by positivity)))
    unfold Z E
    push_cast
    let L := (R:ℝ)*c*N^2/a.K^16001
    refine le_trans (b:=L+L) ?_ ?_
    · apply add_le_add <;> unfold L <;> grow [a.k2]
    · rw [← two_mul]; unfold L; grow [a.k2])
  rw [← sum_product']
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (extra_sum s α ha) (by positivity)))
  refine slant T Z (16*Z) _ _ E (by unfold E; positivity) hmem hs
    (fun t => a.extra N R α t.1 t.2) (fun _ _ => by unfold extra; positivity) ?_ B _ (Nat.succ_pos _) hl
  intro x y m n h1 h2 h3
  have he := (le_abs_self _).trans (hs' x y m n h1 h2 h3)
  let W := T.filter fun t => j*t.1*t.2 ∈ Ico x y
  have hw : ((n-m:ℕ):ℝ) * ∑ i ∈ W, a.extra N R α i.1 i.2 =
      ∑ i ∈ W, ∑ _u ∈ Ico m n, a.extra N R α i.1 i.2 := by
    simp only [sum_const,nsmul_eq_mul,Nat.card_Ico,mul_sum]
  rw [hw]
  refine le_trans ?_ (add_le_add he le_rfl)
  simp only [W,T,← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun u _ => ?_
  have h := mem_product.mp (mem_filter.mp hi).1
  exact diff_abs s α D f hf _ hh _ _ u h.1 h.2
end E821.Frame
