import Submission.RemoteMass6
import Submission.RollCore

/-! # Dyadic bound for the expected mass in one midremote pair of epochs -/

namespace Erdos66.Roll.RemoteMass
open Finset
variable (M : Model)

/-- Density denominator discarded in the head-count estimate because its digits lie above `z`. -/
def topDen (s z : ℕ) := ∏ c∈Ico z s, fac M s c

lemma splitDen (s z : ℕ) : M.den s = truncDen M s z * topDen M s z := by
  rcases le_total z s with h|h
  · rw [←truncDen_all M (t:=s) le_rfl]
    exact (prod_range_mul_prod_Ico (fac M s) h).symm
  · simp [topDen, Ico_eq_empty_of_le h, truncDen_all M h]

lemma topDen_sq {s z : ℕ} (hz : z ≤ s) : M.U z * (topDen M s z)^2 ≤ M.U s := by
  rw [←M.U_mul_prod_rad hz]
  refine Nat.mul_le_mul_left _ ?_
  rw [topDen,←prod_pow]
  refine prod_le_prod' fun c _ => Nat.pow_le_pow_left ?_ _
  unfold fac
  have h : M.p c ≤ M.b c * M.p c := Nat.le_mul_of_pos_left _ (M.b_pos c)
  split_ifs with he
  · exact h
  · exact (M.p_pos c).trans_le h

lemma exists_prefix {Y : ℕ} (h : M.seed ≤ Y) : ∃ z, M.U z ≤ Y ∧ Y < M.U (z+1) := by
  have H : ∃ i, Y < M.U i := ⟨Y+1,lt_of_lt_of_le (Nat.lt_succ_self _) (M.le_U _)⟩
  have hpos : 0 < Nat.find H := by
    by_contra! h0
    have h0' : Nat.find H = 0 := Nat.le_zero.mp h0
    have he := Nat.find_spec H
    rw [h0', M.U_zero] at he
    omega
  use Nat.find H-1
  refine ⟨Nat.le_of_not_gt (Nat.find_min H (show Nat.find H-1 < Nat.find H by omega)),?_⟩
  rw [Nat.sub_add_cancel hpos]; exact Nat.find_spec H

lemma anchor_size {t x : ℕ} (hx : M.N t ≤ x) : x ≤ 2*(x/M.U t*M.U t) := by
  have h₁ := (M.U_le_N t).trans hx
  have h₂ : 1 ≤ x / M.U t := (Nat.one_le_div_iff (M.U_pos _)).mpr h₁
  have hu : M.U t ≤ x/M.U t * M.U t := Nat.le_mul_of_pos_left _ h₂
  have := Nat.lt_mul_div_succ x (M.U_pos t)
  rw [Nat.mul_add, Nat.mul_one, mul_comm (M.U t)] at this
  omega

/-- By design, the square of the canonical rate times its anchor is at most a logarithm times the squared density denominator. -/
def RateBound (p : Key → ℝ) : Prop := (∀ K, 0 ≤ p K) ∧ ∀ K,
    (p K)^2 * (K.hi*M.U K.t:ℕ) ≤ (M.den K.t:ℝ)^2 * Real.log (K.hi*M.U K.t+1:ℝ)

lemma rate_envelope {p : Key→ℝ} (hp : RateBound M p) {t x X n : ℕ} (hx : M.N t ≤ x)
    (h₁ : X ≤ 2*x) (h₂:x≤n) (hX:0<X) :
    p (M.key t x) ≤ 2*(M.den t:ℝ)*Real.sqrt (Real.log (n+1:ℝ)) / Real.sqrt X := by
  have hanch := anchor_size M hx
  have hlo : (X:ℝ) ≤ 4*(↑(x/M.U t)*(M.U t:ℝ)) := by exact_mod_cast (by omega : X ≤ 4*(x/M.U t*M.U t))
  have hlog : Real.log ((x/M.U t:ℕ)*(M.U t:ℝ)+1) ≤ Real.log (n+1:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right ((Nat.div_mul_le_self ..).trans h₂) 1)
  have h₃ := hp.2 (M.key t x)
  simp only [Model.key,Nat.cast_mul] at h₃
  change p (M.key t x)^2 * ((x/M.U t:ℕ) * (M.U t:ℝ)) ≤ (M.den t:ℝ)^2 * Real.log ((x/M.U t:ℕ) * (M.U t:ℝ)+1) at h₃
  have hsq : p (M.key t x)^2*X ≤ 4*((M.den t:ℝ)^2*Real.log (n+1:ℝ)) := calc
    _ ≤ p (M.key t x)^2*(4*(↑(x/M.U t)*(M.U t:ℝ))) := mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
    _ ≤ _ := by nlinarith only [h₃, mul_le_mul_of_nonneg_left hlog (sq_nonneg (M.den t:ℝ))]
  have hL : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [le_div_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.mpr hX))]
  apply (sq_le_sq₀ (mul_nonneg (hp.1 _) (Real.sqrt_nonneg _)) (by positivity)).mp
  simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X),Real.sq_sqrt hL] using (by nlinarith only [hsq] :
    p (M.key t x)^2*X ≤ 2^2*(M.den t:ℝ)^2*Real.log (n+1:ℝ))

/-- The chart properties used on an ordered pair of epochs. `RootTwo` follows from
nonzero slopes and nonzero slope sum by `Model.card_rootFinset_le_two`. -/
structure SliceCharts (r s : ℕ) : Prop where
  nonzero_left : ∀ c∈M.wall r, ∀ i < M.k r, (M.slope c i : ZMod (M.p c)) ≠ 0
  nonzero_right : ∀ c∈M.wall s, ∀ j < M.k s, (M.slope c j : ZMod (M.p c)) ≠ 0
  two : ∀ c, c∈M.wall r → c∈M.wall s → ∀ i<M.k r, ∀ j<M.k s, RootTwo M c i j

def overhead (r s : ℕ) := (M.k r*M.k s)*8^(M.wall r).card

lemma mem_pairs_iff {n r s : ℕ} {keep : ℕ → ℕ → Prop} {e : ℕ×ℕ} :
    e ∈ M.pairs n r s keep ↔ e∈antidiagonal n ∧ M.N r≤e.1 ∧ e.1<M.N (r+1) ∧
      M.N s≤e.2 ∧ e.2<M.N (s+1) ∧ M.raw r e.1 ∧ M.raw s e.2 ∧ keep e.1 e.2 := by
  classical
  exact mem_filter

/-- Midremote expected mass in one dyadic bin. Testing a subcollection is allowed, provided
all its pairs are eligible. No periodicity of the keep-filter is needed. -/
theorem dyad_mass {p : Key→ℝ} {E : Finset (ℕ×ℕ)} {n r s X : ℕ} {δ : ℝ}
    (hp : RateBound M p) (hδ : 0 ≤ δ) (hc : SliceCharts M r s) (hX:0<X)
    (hE : E ⊆ M.pairs n r s (fun a _ => a<2*X))
    (hsmall : ∀ e∈E, X≤e.1 ∧ M.L s≤e.1 ∧ (e.1:ℝ)≤δ^2*(n:ℝ) ∧ n≤2*e.2)
    (hmesh : ∀ c∈M.wall s, (M.rad c:ℝ) ≤ δ^2 * (M.L s:ℝ)) :
    (∑ e∈E, p (M.key r e.1)*p (M.key s e.2)) ≤
      16*(overhead M r s:ℝ)*Real.log (n+1:ℝ)*δ := by
  classical
  have hL : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  rcases E.eq_empty_or_nonempty with h0 | h₀
  · subst E; simpa using (show (0:ℝ) ≤ 16*(overhead M r s:ℝ)*Real.log (n+1:ℝ)*δ by positivity)
  obtain ⟨e₀, he₀⟩ := h₀
  have hmem {e} (he:e∈E) := (mem_pairs_iff M).mp (hE he)
  obtain ⟨h₁,hlo,heδ,hnb⟩ := hsmall _ he₀
  have hNt := (hmem he₀).2.1
  have hNs := (hmem he₀).2.2.2.1
  have he₂ := (hmem he₀).2.2.2.2.2.2.2
  have heq := mem_antidiagonal.mp (hmem he₀).1
  have hn:0<n := by have := M.N_pos s; omega
  have hlseed : M.seed ≤ 2*X := (M.U_mono (Nat.zero_le r)).trans ((M.U_le_N r).trans (hNt.trans he₂.le))
  obtain ⟨z,hz,hz'⟩ := exists_prefix M hlseed
  have hrz : r≤z := Nat.lt_succ_iff.mp (M.U_strictMono.lt_iff_lt.mp ((M.U_le_N r).trans_lt (hNt.trans_lt (he₂.trans hz'))))
  have hcard : E.card*M.den r*truncDen M s z ≤ 4*X*overhead M r s := calc
    _ ≤ (M.pairs n r s (fun a _ => a<2*X)).card*M.den r*truncDen M s z := by gcongr
    _ ≤ _ := (count_pairs_normalized M (n:=n) hrz (fun _ _ h => h) hc.nonzero_left hc.nonzero_right (fun c _ => hc.two c)).trans (by
      unfold overhead; nlinarith only [Nat.mul_le_mul_left ((M.k r*M.k s)*8^(M.wall r).card) hz])
  have hscale : (topDen M s z:ℝ)^2*X ≤ δ^2*(n:ℝ) := by
    by_cases hsz : s ≤ z
    · simp only [topDen,Ico_eq_empty_of_le hsz,prod_empty,Nat.cast_one,one_pow,one_mul]
      exact (Nat.cast_le.mpr h₁).trans heδ
    · have hzs : z<s := Nat.lt_of_not_ge hsz
      have hlz := Nat.lt_succ_iff.mp (M.U_strictMono.lt_iff_lt.mp (hlo.trans_lt (he₂.trans hz')))
      have hm := hmesh z (mem_Ico.mpr ⟨hlz,hzs⟩)
      have htop := topDen_sq M hzs.le
      have hXu : X ≤ M.U z*M.rad z := by change _ ≤ M.U (z+1); omega
      have hNn : M.U s * M.L s ≤ n := hNs.trans (by omega)
      calc
        _ ≤ (M.U s:ℝ) * M.rad z := by exact_mod_cast (calc
          (topDen M s z)^2*X ≤ (topDen M s z)^2*(M.U z * M.rad z) := Nat.mul_le_mul_left _ hXu
          _ = (M.U z*(topDen M s z)^2)*M.rad z := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ htop)
        _ ≤ (M.U s:ℝ)*(δ^2*(M.L s:ℝ)) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
        _ ≤ _ := by rw [mul_left_comm]; gcongr; exact_mod_cast hNn
  have hsq : (topDen M s z:ℝ)*Real.sqrt X ≤ δ*Real.sqrt n := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  have hC : (E.card:ℝ)*M.den r*M.den s ≤ (4*(X:ℝ)*overhead M r s)*topDen M s z := by
    exact_mod_cast (calc
      E.card * M.den r * M.den s = (E.card*M.den r*truncDen M s z)*topDen M s z := by rw [splitDen M s z]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hcard)
  let T := Real.log (n+1:ℝ)
  have hqX : 0 < Real.sqrt (X:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hX)
  have hqn : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hk (e) (he:e∈E) : p (M.key r e.1)*p (M.key s e.2) ≤ ((M.den r:ℝ)*M.den s)*(4*T/(Real.sqrt X*Real.sqrt n)) := by
    have hx := hsmall e he; have h := hmem he; have heq' := mem_antidiagonal.mp h.1
    have ha := rate_envelope M hp h.2.1 (by omega : X ≤ 2*e.1) (by omega : e.1≤n) hX
    have hb := rate_envelope M hp h.2.2.2.1 hx.2.2.2 (by omega : e.2≤n) hn
    refine (mul_le_mul ha hb (hp.1 _) (by positivity)).trans_eq ?_
    field_simp
    dsimp [T]; rw [Real.sq_sqrt hL]; ring
  calc
    _ ≤ (E.card:ℝ)*(((M.den r:ℝ)*M.den s)*(4*T/(Real.sqrt X*Real.sqrt n))) := by simpa using sum_le_card_nsmul E _ _ hk
    _ = ((E.card:ℝ)*M.den r*M.den s)*(4*T/(Real.sqrt X*Real.sqrt n)) := by ring
    _ ≤ ((4*(X:ℝ)*overhead M r s)*topDen M s z)*(4*T/(Real.sqrt X*Real.sqrt n)) := by gcongr
    _ = 16*(overhead M r s:ℝ)*T*((topDen M s z:ℝ)*Real.sqrt X/Real.sqrt n) := by
      field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)]; ring
    _ ≤ _ := by gcongr; exact (div_le_iff₀ hqn).mpr hsq

/-- Total mean bound for a fixed pair of epochs. The logarithmic number of dyadic bins
costs a factor in this deterministic bound, not a factor in the number of probability tests. -/
theorem epoch_mass {p : Key→ℝ} {E : Finset (ℕ×ℕ)} {keep : ℕ→ℕ→Prop} {n r s : ℕ} {δ : ℝ}
    (hp : RateBound M p) (hδ : 0 ≤ δ) (hc : SliceCharts M r s) (hE : E ⊆ M.pairs n r s keep)
    (hsmall : ∀ e∈E, M.L s≤e.1 ∧ (e.1:ℝ)≤δ^2*(n:ℝ) ∧ n≤2*e.2)
    (hmesh : ∀ c∈M.wall s, (M.rad c:ℝ) ≤ δ^2 * (M.L s:ℝ)) :
    (∑ e∈E, p (M.key r e.1)*p (M.key s e.2)) ≤
      (Nat.log 2 n+1:ℝ) * (16*(overhead M r s:ℝ)*Real.log (n+1:ℝ)*δ) := by
  classical
  let f := fun e : ℕ×ℕ => Nat.log 2 e.1
  let S := range (Nat.log 2 n+1)
  have hf (e) (he:e∈E) : f e∈S := by
    have h := mem_antidiagonal.mp ((mem_pairs_iff M).mp (hE he)).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (by omega : e.1≤n)))
  rw [←sum_fiberwise_of_maps_to hf]
  have hg (j) (_:j∈S) : (∑ e∈E with f e=j, p (M.key r e.1)*p (M.key s e.2)) ≤
      16*(overhead M r s:ℝ)*Real.log (n+1:ℝ)*δ := by
    apply dyad_mass M (X:=2^j) hp hδ hc (pow_pos (by decide) _) _ _ hmesh
    · intro e he
      have he₀ := mem_filter.mp he
      have hh := (mem_pairs_iff M).mp (hE he₀.1)
      apply (mem_pairs_iff M).mpr
      refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1,?_⟩
      rw [←he₀.2,mul_comm,←pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
    · intro e he
      have he₀ := mem_filter.mp he
      have hh := hsmall e he₀.1
      rw [←he₀.2]
      exact ⟨Nat.pow_log_le_self _ (ne_of_gt ((M.L_pos s).trans_le hh.1)),hh⟩
  simpa [S] using (sum_le_card_nsmul S _ _ hg)

end Erdos66.Roll.RemoteMass
