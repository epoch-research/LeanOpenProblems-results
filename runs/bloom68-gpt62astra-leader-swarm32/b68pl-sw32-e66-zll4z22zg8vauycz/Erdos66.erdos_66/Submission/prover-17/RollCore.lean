import Submission.Base

/-! # Basic prefix arithmetic and epoch inversion for the rolling model -/

namespace Erdos66.Roll.Model

open Finset Filter

variable (M : Model)

lemma p_pos (c : ℕ) : 0 < M.p c := (M.prime_p c).pos
lemma bp_two_le (c : ℕ) : 2 ≤ M.b c * M.p c :=
  calc
    2 ≤ M.p c := (M.prime_p c).two_le
    _ ≤ M.b c * M.p c := Nat.le_mul_of_pos_left _ (M.b_pos c)
lemma rad_four_le (c : ℕ) : 4 ≤ M.rad c := by
  exact Nat.pow_le_pow_left (M.bp_two_le c) 2
lemma rad_pos (c : ℕ) : 0 < M.rad c := (by decide : 0 < 4).trans_le (M.rad_four_le c)
lemma U_zero : M.U 0 = M.seed := rfl
lemma U_succ (t : ℕ) : M.U (t+1) = M.U t * M.rad t := rfl
lemma U_pos (t : ℕ) : 0 < M.U t := by
  induction t with
  | zero => exact M.seed_pos
  | succ t ih => exact Nat.mul_pos ih (M.rad_pos t)
lemma U_ne_zero (t : ℕ) : M.U t ≠ 0 := (M.U_pos t).ne'
lemma L_pos (t : ℕ) : 0 < M.L t := M.U_pos _
lemma L_ne_zero (t : ℕ) : M.L t ≠ 0 := (M.L_pos t).ne'
lemma N_pos (t : ℕ) : 0 < M.N t := Nat.mul_pos (M.U_pos _) (M.L_pos _)
lemma U_strictMono : StrictMono M.U := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [M.U_succ]
  simpa using Nat.mul_lt_mul_of_pos_left (show 1 < M.rad t by have := M.rad_four_le t; omega) (M.U_pos t)
lemma U_mono : Monotone M.U := M.U_strictMono.monotone
lemma tendsto_U : Tendsto M.U atTop atTop := M.U_strictMono.tendsto_atTop
lemma le_U (t : ℕ) : t ≤ M.U t := M.U_strictMono.id_le t
lemma U_le_N (t : ℕ) : M.U t ≤ M.N t := Nat.le_mul_of_pos_right _ (M.L_pos t)
lemma le_N (t : ℕ) : t ≤ M.N t := (M.le_U t).trans (M.U_le_N t)
lemma L_le_U (t : ℕ) : M.L t ≤ M.U t := M.U_mono (M.left_le t)
lemma L_mono (hl : Monotone M.left) : Monotone M.L := M.U_mono.comp hl
lemma N_strictMono (hl : Monotone M.left) : StrictMono M.N :=
  M.U_strictMono.mul_monotone (M.L_mono hl) (fun _ ↦ Nat.zero_le _) M.L_pos
lemma N_mono (hl : Monotone M.left) : Monotone M.N := (M.N_strictMono hl).monotone
lemma tendsto_N : Tendsto M.N atTop atTop := tendsto_atTop.2 fun m ↦
  (eventually_ge_atTop m).mono fun t ht ↦ ht.trans (M.le_N t)
lemma N_div_U (t : ℕ) : M.N t / M.U t = M.L t := Nat.mul_div_right _ (M.U_pos _)
lemma N_div_L (t : ℕ) : M.N t / M.L t = M.U t := Nat.mul_div_left _ (M.L_pos _)
lemma U_mul_prod_rad {i j : ℕ} (h : i ≤ j) : M.U i * (∏ c ∈ Ico i j, M.rad c) = M.U j := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih => rw [prod_Ico_succ_top h, ← mul_assoc, ih, M.U_succ]
lemma U_dvd_U {i j : ℕ} (h : i ≤ j) : M.U i ∣ M.U j := ⟨_, (M.U_mul_prod_rad h).symm⟩
lemma U_div_U {i j : ℕ} (h : i ≤ j) : M.U j / M.U i = ∏ c ∈ Ico i j, M.rad c := by
  rw [← M.U_mul_prod_rad h, Nat.mul_div_right _ (M.U_pos i)]
lemma L_dvd_U (t : ℕ) : M.L t ∣ M.U t := M.U_dvd_U (M.left_le _)
lemma L_dvd_L (hl : Monotone M.left) {i j : ℕ} (h : i ≤ j) : M.L i ∣ M.L j := M.U_dvd_U (hl h)
lemma U_dvd_N (t : ℕ) : M.U t ∣ M.N t := dvd_mul_right ..
lemma den_pos (t : ℕ) : 0 < M.den t := Finset.prod_pos fun c _ ↦ M.p_pos c
lemma den_ne_zero (t : ℕ) : M.den t ≠ 0 := (M.den_pos t).ne'
lemma palette_pos (c : ℕ) : 0 < M.palette c := Nat.zero_le _ |>.trans_lt (M.hue_lt c 0 0)
lemma x_lt (c a : ℕ) : M.x c a < M.p c := Nat.mod_lt _ (M.p_pos _)
lemma y_lt (c a : ℕ) : M.y c a < M.p c := Nat.mod_lt _ (M.p_pos _)
lemma buf₀_lt (c a : ℕ) : M.buf₀ c a < M.b c := Nat.mod_lt _ (M.b_pos _)
lemma buf₁_lt (c a : ℕ) : M.buf₁ c a < M.b c := Nat.mod_lt _ (M.b_pos _)
lemma label_lt (t a : ℕ) : M.label t a < M.k t := Nat.mod_lt _ (M.k_pos _)

private lemma epoch_bdd (a : ℕ) : BddAbove {t | M.N t ≤ a} :=
  ⟨a, fun t ht ↦ (M.le_N t).trans ht⟩

lemma N_epoch_le {a : ℕ} (ha : M.N 0 ≤ a) : M.N (M.epoch a) ≤ a :=
  Nat.sSup_mem (s := {t | M.N t ≤ a}) ⟨0, ha⟩ (M.epoch_bdd _)
lemma le_epoch_of_N_le {t a : ℕ} (h : M.N t ≤ a) : t ≤ M.epoch a :=
  le_csSup (s := {t | M.N t ≤ a}) (M.epoch_bdd a) h
lemma lt_N_epoch_succ (a : ℕ) : a < M.N (M.epoch a+1) := by
  by_contra! he
  have := M.le_epoch_of_N_le he
  omega
lemma epoch_mem {a : ℕ} (h : M.N 0 ≤ a) : M.N (M.epoch a) ≤ a ∧ a < M.N (M.epoch a+1) :=
  ⟨M.N_epoch_le h, M.lt_N_epoch_succ a⟩
lemma epoch_eq_of_mem (hl : Monotone M.left) {a t : ℕ} (h₁ : M.N t ≤ a) (h₂ : a < M.N (t+1)) :
    M.epoch a = t := by
  apply le_antisymm _ (M.le_epoch_of_N_le h₁)
  apply csSup_le (s := {t | M.N t ≤ a}) ⟨_, h₁⟩
  intro s hs
  exact Nat.le_of_lt_succ ((M.N_strictMono hl).lt_iff_lt.mp (lt_of_le_of_lt hs h₂))
lemma epoch_eq_iff (hl : Monotone M.left) {a : ℕ} (ha : M.N 0 ≤ a) {t : ℕ} :
    M.epoch a = t ↔ M.N t ≤ a ∧ a < M.N (t+1) := by
  constructor
  · rintro rfl; exact M.epoch_mem ha
  · rintro ⟨h1, h2⟩; exact M.epoch_eq_of_mem hl h1 h2
lemma epoch_monoOn : MonotoneOn M.epoch (Set.Ici (M.N 0)) := by
  intro a ha b _ hab
  exact M.le_epoch_of_N_le ((M.N_epoch_le ha).trans hab)
lemma epoch_le_self {a : ℕ} (h : M.N 0 ≤ a) : M.epoch a ≤ a :=
  (M.le_N _).trans (M.N_epoch_le h)
lemma tendsto_epoch : Tendsto M.epoch atTop atTop := tendsto_atTop.2 fun t ↦
  (eventually_ge_atTop (M.N t)).mono fun _ h ↦ M.le_epoch_of_N_le h
lemma epoch_N (hl : Monotone M.left) (t : ℕ) : M.epoch (M.N t) = t :=
  M.epoch_eq_of_mem hl le_rfl ((M.N_strictMono hl) (Nat.lt_succ_self t))

lemma epoch_center_choice (hl : Monotone M.left) {n t a : ℕ} (hn : n < M.N (t+1))
    (ha : M.N (t-1) ≤ a) (han : a ≤ n) : M.epoch a = t-1 ∨ M.epoch a = t := by
  by_cases h : M.N t ≤ a
  · exact Or.inr (M.epoch_eq_of_mem hl h (lt_of_le_of_lt han hn))
  · left; apply M.epoch_eq_of_mem hl ha
    have ht : 0 < t := by
      cases t with
      | zero => exact False.elim (h ha)
      | succ t => omega
    rw [Nat.sub_add_cancel ht]
    exact lt_of_not_ge h

end Erdos66.Roll.Model
