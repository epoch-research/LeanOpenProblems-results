import Submission.Proof.BVMeanWrapper30
import Submission.Proof.ProgFourier30

/-! Multiplicative hyperbola cutoff by finite Fourier completion on an exact integer log grid. -/
namespace BVHyper30
open Finset BVChars30 BVVaughan30 BVMeanWrapper30
open scoped BigOperators

noncomputable def digit (Y n : ℕ) : ℕ := ⌊(8*((Y:ℝ)+1))*Real.log n⌋₊
noncomputable def cut (Y t : ℕ) := digit Y (t+1) - 2

private theorem digit_mono (Y : ℕ) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : digit Y m ≤ digit Y n := by
  unfold digit; apply Nat.floor_mono; gcongr

private theorem digit_add (Y : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    digit Y m + digit Y n ≤ digit Y (m*n) ∧ digit Y (m*n) ≤ digit Y m + digit Y n + 1 := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let C : ℝ := 8*((Y:ℝ)+1)
  have hz (x:ℝ) (hx:1≤x) : 0 ≤ C*Real.log x := mul_nonneg (by dsimp [C]; positivity) (Real.log_nonneg hx)
  have e : C*Real.log ((m*n:ℕ):ℝ) = C*Real.log m + C*Real.log n := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity),mul_add]
  change ⌊C*Real.log m⌋₊+⌊C*Real.log n⌋₊ ≤ ⌊C*Real.log ((m*n:ℕ):ℝ)⌋₊ ∧ _
  unfold digit; change _ ∧ ⌊C*Real.log ((m*n:ℕ):ℝ)⌋₊ ≤ ⌊C*Real.log m⌋₊+⌊C*Real.log n⌋₊+1
  rw [e]
  constructor
  · apply (Nat.le_floor_iff (add_nonneg (hz _ hm') (hz _ hn'))).2
    push_cast; exact add_le_add (Nat.floor_le (hz _ hm')) (Nat.floor_le (hz _ hn'))
  · apply Nat.le_of_lt_succ
    apply (Nat.floor_lt (add_nonneg (hz _ hm') (hz _ hn'))).2
    push_cast
    linarith only [Nat.lt_floor_add_one (C*Real.log m),Nat.lt_floor_add_one (C*Real.log n)]

private theorem digit_gap {Y n : ℕ} (hn : 0 < n) (hY : n≤Y) : digit Y n + 4 ≤ digit Y (n+1) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hY' : (n:ℝ) ≤ Y := by exact_mod_cast hY
  have h0 : 0 < (n:ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos h0 (by positivity : 0 < (n:ℝ)+1))
  rw [Real.log_div h0.ne' (by positivity)] at h
  have hd : 1 / ((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1)- Real.log n := by
    have e : (n:ℝ)/(n+1) - 1 = -(1/(n+1)) := by field_simp; ring
    rw [e] at h; linarith
  have hg : 8 ≤ (8*((Y:ℝ)+1)) * (Real.log ((n:ℝ)+1)-Real.log n) := by
    have e : (8:ℝ) = (8*((n:ℝ)+1)) * (1/(n+1)) := by field_simp
    calc
      (8:ℝ) = _ := e
      _ ≤ _ := by gcongr
  unfold digit
  apply (Nat.le_floor_iff (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1≤n+1 by omega))))).2
  push_cast
  linarith only [Nat.floor_le (mul_nonneg (by positivity) (Real.log_nonneg hn') :
    0 ≤ (8*((Y:ℝ)+1))*Real.log n),hg]

private theorem prod_lt_cut {Y m n t : ℕ} (hm:0 < m) (hn:0 < n) (ht:t≤Y) :
    digit Y m + digit Y n < cut Y t ↔ m*n≤t := by
  have e := digit_add Y hm hn
  by_cases h : m*n≤t
  · have ht0 := (Nat.mul_pos hm hn).trans_le h
    have := digit_gap ht0 ht
    have := digit_mono Y (Nat.mul_pos hm hn) h
    unfold cut; omega
  · have : digit Y (t+1) ≤ digit Y (m*n) := digit_mono Y (by omega) (by omega)
    unfold cut; omega

private theorem digit_bdd (Y : ℕ) {n : ℕ} (hn:n≤Y+1) : digit Y n ≤ 8*(Y+1)^2 := by
  by_cases h0 : n=0
  · simp [h0, digit]
  · have hpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have h := Real.log_le_sub_one_of_pos hpos
    have hh : (n:ℝ) ≤ Y+1 := by exact_mod_cast hn
    unfold digit; apply Nat.floor_le_of_le
    push_cast; calc
      _ ≤ 8*((Y:ℝ)+1)*((Y:ℝ)+1) := by gcongr; linarith
      _ = _ := by ring


section cyclic
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

private noncomputable def win (N:ℕ) (h:F) := ProgFourier30.coeff N (0:F) 1 h / (p:ℂ)
private noncomputable def env (h:F) : ℝ := if h=0 then 1 else ((h.val:ℝ)⁻¹ + ((-h).val:ℝ)⁻¹)

private lemma norm_win (N:ℕ) (hN:N≤p) (h:F) : ‖win N h‖ ≤ env h := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out (p := p.Prime)).pos
  unfold win env; rw [norm_div,Complex.norm_natCast]
  by_cases h0 : h=0
  · subst h; simp only [if_true, ProgFourier30.coeff_zero, Complex.norm_natCast]
    exact (div_le_one hp).2 (by exact_mod_cast hN)
  · simp only [h0, if_false]
    have ha := ProgFourier30.norm_coeff_le N (0:F) (t:=1) one_ne_zero h0
    have hn : (-h).val = p - h.val := by simp [ZMod.neg_val, h0]
    rw [mul_one, ZMod.valMinAbs_natAbs_eq_min, ← hn, Nat.cast_min] at ha
    have he : (p:ℝ) / (2 * ((h.val:ℝ) ⊓ ((-h).val:ℝ))) / p =
        (min (h.val:ℝ) ((-h).val:ℝ))⁻¹ / 2 := by field_simp
    calc
      _ ≤ ((p:ℝ)/(2 * min (h.val:ℝ) ((-h).val:ℝ))) / p := by gcongr
      _ = _ := he
      _ ≤ _ := by rcases le_total (h.val:ℝ) ((-h).val:ℝ) with v|v
                  · rw [min_eq_left v]; linarith [show 0 ≤ ((-h).val:ℝ)⁻¹ by positivity,
                      show 0 ≤ (h.val:ℝ)⁻¹ by positivity]
                  · rw [min_eq_right v]; linarith [show 0 ≤ ((-h).val:ℝ)⁻¹ by positivity,
                      show 0 ≤ (h.val:ℝ)⁻¹ by positivity]

private lemma sum_env_le : (∑ h:F, env h) ≤ 3 + 2*Real.log p := by
  have hpos : (0:ℝ) ≤ (p:ℝ) := by positivity
  have hs : (∑ h:F, ((h.val:ℝ))⁻¹) ≤ (harmonic p:ℝ) := by
    let e : F ↪ ℕ := ⟨ZMod.val, ZMod.val_injective p⟩
    have him : univ.map e ⊆ insert 0 (Icc 1 p) := by
      intro n hn; obtain ⟨m,_,rfl⟩ := mem_map.mp hn
      rcases Nat.eq_zero_or_pos m.val with h|h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_Icc.mpr ⟨h,m.val_lt.le⟩)
    calc
      _ = ∑ n ∈ univ.map e, (n:ℝ)⁻¹ := (sum_map univ e (fun n ↦ (n:ℝ)⁻¹)).symm
      _ ≤ ∑ n ∈ insert 0 (Icc 1 p), (n:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg him fun _ _ _ ↦ by positivity
      _ = _ := by simp [harmonic_eq_sum_Icc]
  have hs' : (∑ h:F, ((-h).val:ℝ)⁻¹) ≤ (harmonic p:ℝ) := by
    refine Eq.trans_le ?_ hs
    exact Fintype.sum_equiv (Equiv.neg F) _ _ (fun x ↦ rfl)
  calc
    _ ≤ ∑ h:F, ((if h=0 then 1 else 0) + (h.val:ℝ)⁻¹ + ((-h).val:ℝ)⁻¹) := by
      apply sum_le_sum; intro h _; by_cases hz : h=0 <;> simp [env,hz]
    _ = 1 + (∑ h:F, (h.val:ℝ)⁻¹) + ∑ h:F, ((-h).val:ℝ)⁻¹ := by simp [sum_add_distrib]
    _ ≤ _ := by linarith [harmonic_le_one_add_log p]

private lemma win_id {N v:ℕ} (hN:N≤p) (hv:v < p) :
    (∑ h : F, win N h * ZMod.stdAddChar (h*(v:F))) = if v<N then 1 else 0 := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  unfold win ProgFourier30.coeff
  simp only [mul_one,zero_add,div_mul_eq_mul_div,sum_mul, ← sum_div, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  have h1 (i:ℕ) (hi : i∈range N) : (∑ h:F, ZMod.stdAddChar (-(h * (i:F)) + h * (v:F))) =
      if i=v then (p:ℂ) else 0 := by
    simp only [show ∀h:F, -(h*(i:F))+h*(v:F)=h*((v:F)-i) from fun h ↦ by ring,
      AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card, Nat.cast_ite, Nat.cast_zero]
    have hi' : i<p := (mem_range.mp hi).trans_le hN
    have ee : ((v:F)-(i:F)=0) ↔ i=v := by
      rw [sub_eq_zero]; constructor
      · intro e; simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hv] using congrArg ZMod.val e.symm
      · intro e; rw [e]
    simp only [ee]
  rw [sum_congr rfl h1,sum_ite_eq']; simp only [mem_range]; split_ifs <;> simp [hp]
end cyclic

private noncomputable def phase {p : ℕ} [Fact p.Prime] (Y :ℕ) (h:ZMod p) (n:ℕ) : ℂ :=
  ZMod.stdAddChar (h * (digit Y n : ZMod p))
private lemma phase_norm {p:ℕ} [Fact p.Prime] (Y h n) : ‖phase (p:=p) Y h n‖=1 := by
  simp only [phase, ZMod.stdAddChar_apply, Circle.norm_coe]
private lemma law {p Y:ℕ} [Fact p.Prime] (hp : 16*(Y+1)^2 < p) {m n t : ℕ}
    (hm : 0 < m) (hm' : m≤Y) (hn : 0 < n) (hn' : n≤Y) (ht : t≤Y) :
    (∑ h : ZMod p, win (cut Y t) h * phase Y h m * phase Y h n) = if m*n≤t then 1 else 0 := by
  have hv : digit Y m + digit Y n < p := by
    have h1 := digit_bdd Y (show m≤Y+1 by omega); have h2 := digit_bdd Y (show n≤Y+1 by omega); omega
  have hN : cut Y t ≤ p := by unfold cut; have := digit_bdd Y (n:=t+1) (by omega); omega
  have e := win_id (p:=p) hN hv
  simpa only [Nat.cast_add,mul_add,AddChar.map_add_eq_mul,←mul_assoc,phase,prod_lt_cut hm hn ht] using e

private noncomputable def oneSide {p Q : ℕ} [Fact p.Prime] (Y U i : ℕ) (c : ℕ → ℂ)
    (h : ZMod p) (r : Row Q) := ∑ n ∈ dyad U Y i, (phase Y h n * c n) * eval r n

private lemma oneSide_sq {p Q:ℕ} [Fact p.Prime] (Y U i:ℕ) (c:ℕ→ℂ) (h:ZMod p) :
    (∑ r:Row Q, ‖oneSide Y U i c h r‖^2) ≤ ((2:ℝ)^i+(Q:ℝ)^4) * ∑ n ∈ dyad U Y i, ‖c n‖^2 := by
  simp only [oneSide,dyad_eq_Ioc]
  have H := large_squares_Ioc Q (max U (2^i-1)) (min Y (2^(i+1)-1)) (fun n ↦ phase Y h n * c n)
  simp only [norm_mul,phase_norm,one_mul] at H
  refine H.trans ?_
  suffices hh : (min Y (2^(i+1)-1) - max U (2^i-1) : ℕ) ≤ 2^i by
    have he : ((min Y (2^(i+1)-1) - max U (2^i-1) : ℕ):ℝ) ≤ (2:ℝ)^i := by exact_mod_cast hh
    gcongr
  rw [pow_succ]; have := Nat.two_pow_pos i; omega

private lemma block_eq {p Q Y:ℕ} [Fact p.Prime] (hp:16*(Y+1)^2 < p) (r:Row Q)
    (U i j t : ℕ) (ht:t≤Y) :
    typeIIBlock r.2.val U t Y i j = ∑ h:ZMod p, win (cut Y t) h *
      oneSide Y U i (a U) h r * oneSide Y U j (b U) h r := by
  classical
  unfold typeIIBlock oneSide
  simp only [sum_mul, mul_sum]
  -- group by the two positions before summing the frequency
  conv_rhs => arg 2; ext h; rw [sum_comm]
  rw [sum_comm (s:=univ (α := ZMod p))]
  apply sum_congr rfl; intro m hm
  rw [sum_comm (s:=univ (α := ZMod p))]
  apply sum_congr rfl; intro n hn
  have hm' := mem_Ioc.mp (mem_filter.mp hm).1
  have hn' := mem_Ioc.mp (mem_filter.mp hn).1
  let z := (a U m * eval r m) * (b U n * eval r n)
  have hz (h:ZMod p) : win (cut Y t) h * (phase Y h m * a U m * eval r m) *
      (phase Y h n * b U n * eval r n) = (win (cut Y t) h * phase Y h m * phase Y h n) * z := by dsimp [z]; ring
  simp only [hz,←sum_mul,law hp (Nat.zero_lt_of_lt hm'.1) hm'.2 (Nat.zero_lt_of_lt hn'.1) hn'.2 ht]
  split_ifs <;> simp [z,eval]

/-- A rowwise independent hyperbola endpoint costs only one logarithm. -/
theorem energyDyadBound {Q Y:ℕ} (t:Row Q→ℕ) (ht : ∀r, t r≤Y) : EnergyDyadBound 100 Q Y t := by
  classical
  obtain ⟨p,pp,hP,hP'⟩ := Nat.bertrand (16*(Y+1)^2) (by positivity)
  let : Fact p.Prime := ⟨pp⟩
  intro i j _ _ _
  let U := cutoff Q
  let A (h:ZMod p) (r : Row Q) := oneSide Y U i (a U) h r
  let B (h:ZMod p) (r : Row Q) := oneSide Y U j (b U) h r
  let D := √((2:ℝ)^i+(Q:ℝ)^4) * √((2:ℝ)^j+(Q:ℝ)^4) *
        √(∑ m ∈ dyad U Y i, ‖a U m‖^2) * √(∑ n ∈ dyad U Y j, ‖b U n‖^2)
  have hn (r:Row Q) : cut Y (t r) ≤ p := by
    unfold cut; have := digit_bdd Y (n:=t r+1) (by grind); omega
  have l2 (h:ZMod p) : (∑ r:Row Q, ‖A h r‖*‖B h r‖) ≤ D := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have H := oneSide_sq (Q:=Q) Y U i (a U) h; have H' := oneSide_sq (Q:=Q) Y U j (b U) h
    calc
      _ ≤ √((((2:ℝ)^i+(Q:ℝ)^4) * ∑ m ∈ dyad U Y i, ‖a U m‖^2)) *
          √((((2:ℝ)^j+(Q:ℝ)^4) * ∑ n ∈ dyad U Y j, ‖b U n‖^2)) := by gcongr
      _ = D := by simp only [Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)^i+(Q:ℝ)^4),
           Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)^j+(Q:ℝ)^4),D]; ring
  have he (h:ZMod p) : 0 ≤ env h := by unfold env; split_ifs <;> positivity
  have hlog : Real.log p ≤ 5 + 2* Real.log ((Y:ℝ)+2) := by
    have hz : (p:ℝ) ≤ 32*((Y:ℝ)+2)^2 := by
      have h1 : (p:ℝ) ≤ 2*(16*((Y:ℝ)+1)^2) := by exact_mod_cast hP'
      nlinarith [Nat.cast_nonneg (α:=ℝ) Y]
    calc
      _ ≤ Real.log (32*((Y:ℝ)+2)^2) := Real.log_le_log (by exact_mod_cast pp.pos) hz
      _ = 5*Real.log 2 + 2*Real.log ((Y:ℝ)+2) := by
        rw [show (32:ℝ)=(2:ℝ)^5 by norm_num,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]; norm_num
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have he' : (∑ h:ZMod p,env h) ≤ (100:ℝ)*logWeight Y := by
    have h0 := sum_env_le (p:=p); dsimp [logWeight]; have := Real.log_nonneg (show (1:ℝ)≤(Y:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) Y])
    linarith
  calc
    (∑ r:Row Q, ‖typeIIBlock r.2.val U (t r) Y i j‖) ≤
        ∑ r:Row Q, ∑ h:ZMod p, env h*(‖A h r‖*‖B h r‖) := by
      apply sum_le_sum; intro r _; rw [block_eq hP r U i j (t r) (ht r)]
      refine (norm_sum_le ..).trans (sum_le_sum fun h _ ↦ ?_)
      simp only [norm_mul,A,B,←mul_assoc]; gcongr; exact norm_win _ (hn r) _
    _ = ∑ h:ZMod p, env h*(∑ r:Row Q, ‖A h r‖*‖B h r‖) := by simp only [mul_sum]; rw [sum_comm]
    _ ≤ (∑ h:ZMod p,env h)*D := by rw [sum_mul]; exact sum_le_sum (fun h _ ↦ mul_le_mul_of_nonneg_left (l2 h) (he h))
    _ ≤ (((100:ℝ)*logWeight Y)*D) := by gcongr
    _ = _ := by dsimp [D,U]; ring

/-- High-conductor mean value with the maximum taken independently for each character. -/
theorem high_mean {D Y H : ℕ} (hD : 2 ≤ D) (hsize : D^13 ≤ Y) (hH : 1 ≤ H) :
    (∑ q ∈ Ioc H D, (∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive}, psiMax χ.val Y) / (q:ℝ)) ≤
       1628 * logWeight Y ^ 7 * Y / H := by
  obtain ⟨t, ht, hmax⟩ := exists_psiMax_endpoints D Y
  calc
    _ = ∑ r ∈ univ.filter (fun r : Row D ↦ H < level r), psiMax r.2.val Y/(level r:ℝ) := by
      simp_rw [sum_div]
      exact (sum_rows_eq_sum_levels D H (fun q χ ↦ psiMax χ.val Y / (q:ℝ))).symm
    _ ≤ _ := by
      have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
      have e := sum_psi_div_level_le hD hsize ht (dyadBound_of_energy (energyDyadBound t ht)) hh
      norm_num only [Nat.reduceMul, Nat.cast_ofNat, Nat.cast_lt, Nat.cast_mul,
        Nat.reduceAdd, reduceCtorEq] at e
      simpa only [hmax] using e

end BVHyper30
