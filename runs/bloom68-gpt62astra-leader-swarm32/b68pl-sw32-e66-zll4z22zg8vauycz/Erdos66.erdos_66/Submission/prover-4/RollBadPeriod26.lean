import Submission.RollBadGrid26

/-! Bad near pairs in one full ordinary (buffered) period. -/
namespace Erdos66.Roll.BadMean26
open Finset Erdos66.Buffered10.Tape

variable (M : Model)

/-- Physical bad count, with an actual target and the natural companion used for
complete or partial periods in the near-pair mean. -/
noncomputable def badCycle (P n t s : ℕ) : ℕ := by
  classical
  exact ((range P).filter fun a => let b := (n%P+P-a%P)%P
    M.raw t a ∧ M.raw s b ∧ M.bad n t s a b).card

/-- Same period with a fixed table of exceptional labels. -/
theorem badCycle_eq_cycPair {P n t s K : ℕ} (hkP : K ∣ P) (h1 : K ∣ M.k t) (h2 : K ∣ M.k s) :
    (badCycle M P n t s : ℤ) = cycPair P (M.rawWeight t s (fun i j => (i,j)∈labelSet M n t s K)) n := by
  classical
  simp only [badCycle, cycPair, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_congr rfl; intro a ha
  have ha' := mem_range.mp ha
  have he : (n%P+P-a%P) = P-a+n%P := by rw [Nat.mod_eq_of_lt ha']; omega
  rw [he]; unfold Model.rawWeight
  have hmod : a+(P-a+n%P)%P ≡ n [MOD P] := by
    have h := (Nat.ModEq.refl a (n:=P)).add (Nat.mod_modEq (P-a+n%P) P)
    rw [show a+(P-a+n%P)=P+n%P by omega] at h
    exact h.trans (Nat.add_modEq_left.trans (Nat.mod_modEq n P))
  simp only [mem_labelSet_iff_bad_of_modEq M (hmod.of_dvd hkP) h1 h2]

def badFactor (t s B : ℕ) := 16 * (M.wall t ∩ M.wall s).card * B * 2^(M.wall t ∩ M.wall s).card

private theorem uP {u d : ℕ} : M.U u * (∏ c ∈ Ico u (u+d), (M.p c)^2) *
    (∏ c ∈ Ico u (u+d), (M.b c)^2) = M.U (u+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,prod_Ico_succ_top (by omega),prod_Ico_succ_top (by omega),Model.U,Model.rad,←ih]; ring

private theorem uPos (u : ℕ) : 0 < M.U u := by
  induction u with
  | zero => exact M.seed_pos
  | succ u ih => exact Nat.mul_pos ih (pow_pos (Nat.mul_pos (M.b_pos _) (M.prime_p _).pos) _)

/-- Integer upper bound on the full ordinary cycle, keeping the buffered gain
at the natural (not pure grid) scale. Uniform in target `n`. -/
theorem badCycle_nat {u d n t s K B : ℕ} (hK : 0 < K)
    (hut : u ≤ M.left t) (htu : t ≤ u+d) (hkt : M.k t ∣ M.U u)
    (hus : u ≤ M.left s) (hsu : s ≤ u+d) (hks : M.k s ∣ M.U u)
    (h1 : K ∣ M.k t) (h2 : K ∣ M.k s) (h₁ : M.k t ≤ 2*K) (h₂ : M.k s ≤ 2*K)
    (hc : CollisionBound M t s B) (ho : SlopeOK M t s) :
    badCycle M (M.U (u+d)) n t s * M.k t * M.den t * M.den s ≤
      badFactor M t s B * M.U u * (∏ c ∈ Ico u (u+d), M.p c^2) *
        ∏ c ∈ Ico u (u+d), (M.b c+1)^2 := by
  classical
  let F (i j : ℕ) := (i,j) ∈ labelSet M n t s K
  let J (a b : WallGrid M u d) := M.gridWeight u d t s F a b
  let K₀ : ℤ := (M.k t : ℤ) * M.den t * M.den s
  let A : ℤ := (badFactor M t s B * M.U u * (∏ c ∈ Ico u (u+d), M.p c^2) : ℕ)
  let G : ℤ := ∏ i ∈ range d, ((M.b (u+i):ℤ)+1)^2
  have hden (v : ℕ) : 0 < M.den v := prod_pos fun c _ => (M.prime_p c).pos
  have hk0 : 0 < K₀ := by dsimp [K₀]; positivity [M.k_pos t, hden t, hden s]
  have hu (z : WallGrid M u d) : ∑ a : WallGrid M u d, J a (z-a) ≤ A / K₀ := by
    apply (Int.le_ediv_iff_mul_le hk0).mpr
    dsimp only [J,F,A,K₀]; simp only [←mul_assoc]
    apply gridWeight_norm M hK h₁ h₂ hc hkt ho
    · exact Ico_subset_Ico hut htu
    · exact Ico_subset_Ico hus hsu
  have hl (z : WallGrid M u d) : 0 ≤ ∑ a : WallGrid M u d, J a (z-a) := by
    apply sum_nonneg; intro a _; unfold J Model.gridWeight; split <;> decide
  have hb := (M.gridRaw_to_cyclic hut htu hkt hus hsu hks 0 (A/K₀) hl hu n).2
  have hg : 0 ≤ G := by dsimp [G]; positivity
  have hb' : cycPair (M.U (u+d)) (M.rawWeight t s F) n * K₀ ≤ A * G := calc
    _ ≤ G*(A/K₀)*K₀ := mul_le_mul_of_nonneg_right hb hk0.le
    _ = (A/K₀*K₀)*G := by ring
    _ ≤ A*G := mul_le_mul_of_nonneg_right (Int.ediv_mul_le _ hk0.ne') hg
  have hkP : K ∣ M.U (u+d) := (h1.trans hkt).trans <| by rw [←uP M]; apply dvd_mul_of_dvd_left; apply dvd_mul_right
  change cycPair _ (M.rawWeight t s (fun i j => (i,j)∈labelSet M n t s K)) n * _ ≤ _ at hb'
  rw [←badCycle_eq_cycPair M hkP h1 h2] at hb'
  have hG : G = ((∏ c ∈ Ico u (u+d), (M.b c+1)^2 : ℕ) : ℤ) := by
    simp [G, prod_Ico_eq_prod_range]
  simp only [hG,K₀,←mul_assoc] at hb'
  dsimp only [A] at hb'; exact_mod_cast hb'

/-- Relative exceptional density in the true buffered period, normalized by both
graph densities. Neither independence of carry states nor uniformity inside
individual label pairs is assumed. -/
theorem badCycle_density {u d n t s K B : ℕ} (hK : 0 < K)
    (hut : u ≤ M.left t) (htu : t ≤ u+d) (hkt : M.k t ∣ M.U u)
    (hus : u ≤ M.left s) (hsu : s ≤ u+d) (hks : M.k s ∣ M.U u)
    (h1 : K ∣ M.k t) (h2 : K ∣ M.k s) (h₁ : M.k t ≤ 2*K) (h₂ : M.k s ≤ 2*K)
    (hc : CollisionBound M t s B) (ho : SlopeOK M t s) :
    (badCycle M (M.U (u+d)) n t s : ℝ) * M.den t * M.den s / M.U (u+d) ≤
      (badFactor M t s B : ℝ) / M.k t * ∏ c ∈ Ico u (u+d), (1+1/(M.b c:ℝ))^2 := by
  have h := badCycle_nat M (n:=n) hK hut htu hkt hus hsu hks h1 h2 h₁ h₂ hc ho
  have H : (badCycle M (M.U (u+d)) n t s:ℝ) * M.k t * M.den t * M.den s ≤
      (badFactor M t s B:ℝ) * M.U u * (∏ c ∈ Ico u (u+d), (M.p c:ℝ)^2) *
        ∏ c ∈ Ico u (u+d), ((M.b c:ℝ)+1)^2 := by exact_mod_cast h
  have hp : (M.U u:ℝ) * (∏ c ∈ Ico u (u+d), (M.p c:ℝ)^2) *
      (∏ c ∈ Ico u (u+d), (M.b c:ℝ)^2) = (M.U (u+d):ℝ) := by exact_mod_cast uP M
  have hc (c : ℕ) : ((M.b c:ℝ)+1)^2 = (M.b c:ℝ)^2 * (1+1/(M.b c:ℝ))^2 := by
    have hne : (M.b c:ℝ) ≠ 0 := by exact_mod_cast (M.b_pos c).ne'
    field_simp
  have hP : (0:ℝ) < M.U (u+d) := by exact_mod_cast uPos M (u+d)
  have hk : (0:ℝ) < M.k t := by exact_mod_cast M.k_pos t
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hP hk]
  rw [Finset.prod_congr rfl (fun c _ => hc c),Finset.prod_mul_distrib] at H
  calc
    _ = (badCycle M (M.U (u+d)) n t s:ℝ) * M.k t * M.den t * M.den s := by ring
    _ ≤ _ := H
    _ = _ := by rw [←hp]; ring

end Erdos66.Roll.BadMean26
#print axioms Erdos66.Roll.BadMean26.badCycle_density
