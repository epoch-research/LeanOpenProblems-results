import FormalConjecturesUtil
/-! # Passing from avoidance on lacunary lengths to all lengths -/
namespace Erdos138
open Filter

/-- Binary colorability of `range N` without constant nontrivial `k`-progressions. -/
def AvoidsZero (N k : ℕ) : Prop := ∃ f : ℕ → Fin 2,
    ∀ a d, 0 < d → a + (k-1)*d < N → ∀ c, ¬∀ i < k, f (a+i*d) = c

theorem AvoidsZero.mono {N M k l : ℕ} (h : AvoidsZero N k) (hM : M ≤ N) (hkl : k ≤ l) :
    AvoidsZero M l := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f, fun a d hd hm c hc => hf a d hd ?_ c (fun i hi ↦ hc i (hi.trans_le hkl))⟩
  exact ((Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le_sub_right hkl 1)) a).trans_lt hm).trans_le hM

/-- Convenience version of `AvoidsZero` with a raw `Bool` coloring. -/
theorem avoidsZero_of_bool {f : ℕ → Bool} {N k : ℕ}
    (hf : ∀ a d, 0 < d → a + (k-1)*d < N → ∀ c, ¬∀ i < k, f (a+i*d) = c) :
    AvoidsZero N k := by
  let e (x : Bool) : Fin 2 := if x then 1 else 0
  have he : Function.Injective e := by intro x y h; cases x <;> cases y <;> simp_all [e]
  refine ⟨e ∘ f, fun a d hd h c hc ↦ ?_⟩
  have : ∃ b, e b = c := by fin_cases c <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩
  obtain ⟨b,rfl⟩ := this
  exact hf a d hd h b (fun i hi ↦ he (hc i hi))

/-- Variant for arbitrary fixed exponent `s≥1`, including the `s=8` parameterization. -/
theorem eventually_avoidsZero_of_geometric {s : ℕ} (hs : 0 < s)
    (h : ∀ C : ℕ, ∀ᶠ j : ℕ in atTop, AvoidsZero (2^(C*(2^j)^s)) ((2^j)^s)) :
    ∀ b : ℕ, ∀ᶠ k : ℕ in atTop, AvoidsZero (b^k) k := by
  intro b
  let R := 2^s
  have hR : 1 < R := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hs.ne'
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (h (R*b))
  filter_upwards [eventually_ge_atTop (R^J), eventually_gt_atTop (0:ℕ)] with k hk hk0
  let j := Nat.log R k
  have hjJ : J ≤ j := Nat.le_log_of_pow_le hR hk
  have hRj : (2^j)^s = R^j := by rw [← pow_mul, Nat.mul_comm j, pow_mul]
  have hkl : R^j ≤ k := Nat.pow_log_le_self _ hk0.ne'
  have hku : k < R^(j+1) := Nat.lt_pow_of_log_lt hR (Nat.lt_succ_self (Nat.log R k))
  have H := hJ j hjJ
  rw [hRj] at H
  apply H.mono _ hkl
  calc b^k ≤ (2^b)^k := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) k
       _ = 2^(b*k) := (pow_mul _ _ _).symm
       _ ≤ 2^((R*b)*R^j) := by
         apply Nat.pow_le_pow_right (by decide : 0 < 2)
         rw [pow_succ] at hku
         calc b*k ≤ b*(R^j*R) := Nat.mul_le_mul_left b hku.le
              _ = (R*b)*R^j := by ac_rfl

/-- Translate the input shift convention to `[1,N]`. -/
theorem AvoidsZero.toIcc {N k : ℕ} (h : AvoidsZero N k) : ∃ f : ℕ → Fin 2,
    ∀ a d, 1 ≤ a → 0 < d → a + (k-1)*d ≤ N → ∀ c, ¬∀ i < k, f (a+i*d) = c := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun z ↦ f (z-1), fun a d ha hd hN c hc ↦ hf (a-1) d hd (by omega) c ?_⟩
  intro i hi
  simpa [show a+i*d-1 = a-1+i*d by omega] using hc i hi

end Erdos138
