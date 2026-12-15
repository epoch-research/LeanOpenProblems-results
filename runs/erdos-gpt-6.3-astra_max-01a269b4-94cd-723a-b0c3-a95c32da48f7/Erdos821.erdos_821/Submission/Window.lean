import Submission.Scale
import Submission.Lip

/-! Control of a sliding window by the mean square of the Mellin tests. -/
noncomputable section
namespace E821
open Finset Real

private def chunk (I : Finset ℕ) (f : ℕ → ℂ) (u v : ℕ) :=
  ∑ x ∈ I, if x ∈ Ico u v then f x else 0

private lemma chunk_le {I : Finset ℕ} {f : ℕ → ℂ} (hf : ∀ x ∈ I, ‖f x‖ ≤ 1)
    {u v t : ℕ} (ht : v - u ≤ t) : ‖chunk I f u v‖ ≤ (t:ℝ) := by
  rw [chunk, ← sum_filter]
  have sub : I.filter (· ∈ Ico u v) ⊆ Ico u v := fun _ hx => (mem_filter.mp hx).2
  calc
    _ ≤ ∑ _x ∈ I.filter (· ∈ Ico u v), (1:ℝ) :=
      norm_sum_le_of_le _ fun x hx => hf x (mem_filter.mp hx).1
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_le_card sub).trans (by rwa [Nat.card_Ico] : (Ico u v).card ≤ t)

private lemma window_le {I : Finset ℕ} {f : ℕ → ℂ} (hf : ∀ x ∈ I, ‖f x‖ ≤ 1)
    {K : ℕ} (hk : 0 < (K:ℝ)) (n : ℕ) : ‖window I K f n‖ ≤ 1 := by
  have e : window I K f n = (K:ℂ)⁻¹ * chunk I f (n-K) n := by
    simp only [window, chunk, mem_Ico, mem_Ioc, Nat.sub_le_iff_le_add, and_comm]
  rw [e, norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (chunk_le hf (by omega : n - (n-K) ≤ K))
    (by positivity)).trans (inv_mul_cancel₀ hk.ne').le

private lemma window_lip {I : Finset ℕ} {f : ℕ → ℂ} (hf : ∀ x ∈ I, ‖f x‖ ≤ 1)
    (K : ℕ) {B : ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hnB : n ≤ B) (hmB : m ≤ B) :
    ‖window I K f n - window I K f m‖ ≤ 2*B/K * |log n - log m| := by
  wlog h : m ≤ n generalizing n m
  · rw [norm_sub_rev, abs_sub_comm]
    exact this hm hn hmB hnB (by omega)
  have l := log_le_sub_one_of_pos (show 0 < (m:ℝ)/n by positivity)
  rw [log_div (by positivity) (by positivity), le_sub_iff_add_le, le_div_iff₀ (by positivity)] at l
  have hlog : ((n-m:ℕ):ℝ) ≤ B * |log n - log m| := by
    rw [Nat.cast_sub h]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hnB (abs_nonneg _))
    linarith only [l, mul_le_mul_of_nonneg_left (le_abs_self (log n - log m)) (Nat.cast_nonneg n)]
  -- Only the two end intervals change when the window moves.
  have e : window I K f n - window I K f m =
      (K:ℂ)⁻¹ * (chunk I f m n - chunk I f (m-K) (n-K)) := by
    simp only [window, chunk, ← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [mem_Ioc, mem_Ico]
    split_ifs <;> first | omega | simp
  rw [e, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (K:ℝ)⁻¹ * (B * |log n - log m| + B * |log n - log m|) := by
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
      · exact (chunk_le hf le_rfl).trans hlog
      · exact (chunk_le hf (by omega : n-K-(m-K) ≤ n-m)).trans hlog
    _ = _ := by ring

private def boxLinear (D S : Finset ℕ) (A : ℕ → ℂ) (H q b : ℕ) : (ℕ → ℂ) →ₗ[ℂ] ℂ where
  toFun := box D S A H q b
  map_add' := by
    intro v w
    simp only [box, bal, fill, Pi.add_apply, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    ring
  map_smul' := by
    intro c v
    simp only [box, bal, fill, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sub, mul_sum, sum_mul,
      mul_assoc, mul_comm, mul_left_comm]

private lemma bal_bound {a H q : ℕ} (ha : 0 < a) (hq : 1 ≤ q) (b : ℕ)
    {v : ℕ → ℂ} {E : ℝ} (he : 0 ≤ E) (hv : ∀ n ∈ dy (a*H), ‖v n‖ ≤ E) :
    ‖bal a H q b v‖ ≤ 2*H*E := by
  rw [bal, show 2*(H:ℝ)*E = H*E + H*E by ring]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have sub : slab H q b ⊆ dy H := filter_subset _ _
    calc
      _ ≤ ∑ _c ∈ slab H q b, E := by
        refine norm_sum_le_of_le _ fun c hc => hv _ ?_
        obtain ⟨cl,cu⟩ := mem_Ico.mp (sub hc)
        exact mem_Ico.mpr ⟨Nat.mul_le_mul_left _ cl,
          (Nat.mul_lt_mul_of_pos_left cu ha).trans_eq (by ring)⟩
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact (card_le_card sub).trans_eq (dy_card H)
  · rw [fill, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ hv) (by positivity)).trans ?_
    rw [sum_const, nsmul_eq_mul, dy_card, Nat.cast_mul, inv_mul_le_iff₀ (by positivity),
      mul_assoc, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq)

private lemma box_bound {P : ℝ} {J R H q : ℕ} {D S : Finset ℕ} {A : ℕ → ℂ}
    (hd : D ⊆ dy R) (hs : S ⊆ dy J) (ha : ∑ n ∈ D, ‖A n‖ ≤ P^2*R)
    (hq : 1 ≤ q) (b : ℕ) (v : ℕ → ℂ) (E : ℝ) (he : 0 ≤ E)
    (hv : ∀ n ∈ bigBox R J H, ‖v n‖ ≤ E) :
    ‖box D S A H q b v‖ ≤ P^2*R*J*(2*H*E) := by
  have hc : (S.card:ℝ) ≤ J := by exact_mod_cast (card_le_card hs).trans_eq (dy_card J)
  calc
    _ ≤ ∑ d ∈ D, ∑ _j ∈ S, ‖A d‖ * (2*H*E) := by
      refine norm_sum_le_of_le _ fun d hd' => norm_sum_le_of_le _ fun j hj' => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left (bal_bound (Nat.mul_pos (dy_pos (hd hd'))
        (dy_pos (hs hj'))) hq b he ?_) (norm_nonneg _)
      intro n hn
      obtain ⟨dl,du⟩ := mem_Ico.mp (hd hd')
      obtain ⟨jl,ju⟩ := mem_Ico.mp (hs hj')
      obtain ⟨nl,nu⟩ := mem_Ico.mp hn
      refine hv n (mem_Icc.mpr ⟨(Nat.mul_le_mul_right H (Nat.mul_le_mul dl jl)).trans nl,
        nu.le.trans ?_⟩)
      calc
        _ ≤ 2*(2*R*(2*J)*H) := by gcongr
        _ = _ := by ring
    _ = (∑ d ∈ D, ‖A d‖) * S.card * (2*H*E) := by
      simp only [sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]; ring
    _ ≤ _ := by gcongr

theorem box_window {P : ℝ} {J R H q s U : ℕ} (ok : BoxOK P J R H q s U)
    (D S : Finset ℕ) (hd : D ⊆ dy R) (hs : S ⊆ dy J) (A : ℕ → ℂ)
    (ha : ∑ n ∈ D, ‖A n‖ ≤ P^2*R) (b : ℕ)
    (ms : (∑ m ∈ modes (R*H), ‖box D S A H q b (mch P m)‖^2) ≤ ((R:ℝ)*J*H/P^120)^2)
    (I : Finset ℕ) (K : ℕ) (f : ℕ → ℂ) (hf : ∀ x ∈ I, ‖f x‖ ≤ 1)
    (hk : P^150 * J ≤ (K : ℝ)) : ‖box D S A H q b (window I K f)‖ ≤ (R:ℝ)*J*H/P^110 := by
  have hp : 0 < P := by linarith [ok.hp]
  have h2 : 2 ≤ P := by linarith [ok.hp]
  have hr : 0 < R := ok.hr
  have hj : 0 < J := ok.hj
  have hh : 0 < H := by have := ok.hh; omega
  have hk₀ : 0 < (K:ℝ) := lt_of_lt_of_le (by positivity) hk
  have ht : 2 ≤ R*H := ok.hh.trans (Nat.le_mul_of_pos_left _ hr)
  have hlog : log (R*H:ℕ) ≤ P := by
    have h : ((R*H:ℕ):ℝ) ≤ ((8*R*J*H:ℕ):ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right H (show R ≤ 8*R*J by nlinarith)
    linarith [log_le_log (by positivity) h, ok.hlog]
  let B := ((8*R*J*H:ℕ):ℝ)
  let L := 2*B/K
  have hpos (n : ℕ) (hn : n ∈ bigBox R J H) : 0 < n :=
    lt_of_lt_of_le (by positivity) (mem_Icc.mp hn).1
  have hub (n : ℕ) (hn : n ∈ bigBox R J H) : (n:ℝ) ≤ B := by
    unfold B; exact_mod_cast (mem_Icc.mp hn).2
  have hl : 0 ≤ L := by unfold L B; positivity
  obtain ⟨C,hC,hv⟩ := lip_approx P L (R*H) ht ok.hp hlog hl _ hpos
    (fun n hn => (mul_le_mul_of_nonneg_left (log_le_log (by exact_mod_cast hpos n hn)
      (hub n hn)) (by norm_num)).trans ok.hlog) _ (fun n _ => window_le hf hk₀ n)
    (fun n hn m hm => window_lip hf K (hpos n hn) (hpos m hm) (hub n hn) (hub m hm))
  let F := boxLinear D S A H q b
  let v := ∑ m ∈ modes (R*H), C m • mch P m
  have main : ‖F v‖ ≤ (R:ℝ)*J*H/P^111 := by
    unfold v
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    apply le_of_sq_le_sq _ (by positivity)
    refine (ccs _ C (fun m => F (mch P m))).trans ?_
    refine (mul_le_mul hC ms (by positivity) (by positivity)).trans ?_
    grow [h2]
  have err : ‖F (v - window I K f)‖ ≤ (R:ℝ)*J*H/P^111 := by
    refine (box_bound hd hs ha ok.hq b (v - window I K f) (L*P^4/(R*H:ℕ))
      (by positivity) ?_).trans ?_
    · intro n hn
      simpa only [v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hv n hn
    · unfold L B
      push_cast
      grow [h2, show 8 ≤ P by linarith [ok.hp], hk]
  rw [map_sub, norm_sub_rev] at err
  refine (norm_le_norm_sub_add (F (window I K f)) (F v)).trans ((add_le_add err main).trans ?_)
  rw [← two_mul]
  grow [h2]

end E821
