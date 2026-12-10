import Submission.Basic

/-! A partition by the first differing bit turns the bipartite bound into
an $O(n\log n)$ coarse bound. This is only used on small exceptional sets. -/

open SimpleGraph Filter Asymptotics
namespace EG184
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def BipBound (V : Type*) [Fintype V] (b : ℕ) : Prop :=
  ∀ (G : SimpleGraph V) (s : Set V), (∀ {u v}, G.Adj u v → (u ∈ s ↔ v ∉ s)) →
    Covered G (b * Fintype.card V)

private lemma cover_bits {ι : Type*} {b : ℕ} (hb : BipBound V b) (test : ι → V → Bool)
    (is : Finset ι) (G : SimpleGraph V)
    (h : ∀ {u v}, G.Adj u v → ∃ i ∈ is, test i u ≠ test i v) :
    Covered G (is.card * (b * Fintype.card V)) := by
  classical
  induction is using Finset.induction_on generalizing G with
  | empty =>
    have hg : G = ⊥ := by ext u v; exact ⟨fun hu ↦ by simpa using h hu, False.elim⟩
    subst G
    simpa using (covered_bot (V := V))
  | @insert a s ha ih =>
    let H : SimpleGraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧ test a u = test a v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.symm⟩⟩
        loopless := ⟨fun u h ↦ G.irrefl h.1⟩ }
    have hle : H ≤ G := fun _ _ hu ↦ hu.1
    have hH := ih H (by
      intro u v hh
      obtain ⟨i,hi,hi'⟩ := h hh.1
      refine ⟨i, (Finset.mem_insert.mp hi).resolve_left ?_, hi'⟩
      rintro rfl
      exact hi' hh.2)
    have hK := hb (G \ H) {v | test a v = true} (by
      intro u v huv
      have hv : test a u ≠ test a v := fun eq ↦ huv.2 ⟨huv.1,eq⟩
      simp only [Set.mem_setOf_eq]
      cases h1 : test a u <;> cases h2 : test a v <;> simp_all)
    have hS := hH.sup hK disjoint_sdiff_self_right
    simpa only [sup_sdiff_cancel_right hle, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul]
      using hS

lemma covered_log {b : ℕ} (hb : BipBound V b) (G : SimpleGraph V) :
    Covered G ((Nat.log 2 (Fintype.card V) + 1) * (b * Fintype.card V)) := by
  classical
  let k := Nat.log 2 (Fintype.card V) + 1
  have hc : Fintype.card V ≤ Fintype.card (Fin k → Bool) := by
    simpa [Fintype.card_fun,k] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card V)).le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  have H := cover_bits hb (fun i v ↦ f v i) Finset.univ G (by
    intro u v h
    by_contra! H
    exact h.ne (f.injective (funext fun i ↦ H i (Finset.mem_univ _))))
  simpa [k] using H

/-- The multiplicative constant is uniform; only the threshold depends on `b`. -/
lemma small_covered_eventually (b : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ {V : Type*} [Fintype V], BipBound V b →
    (Fintype.card V : ℝ) ≤ (N : ℝ) ^ (99 / 100 : ℝ) →
    ∀ G : SimpleGraph V, Covered G N := by
  let d : ℝ := 1 / 100
  have hd : 0 < d := by norm_num [d]
  let c : ℝ := Real.log 2 / (2 * ((b:ℝ)+1))
  have hc : 0 < c := by dsimp [c]; positivity
  have Hlog := (isLittleO_log_rpow_atTop hd).bound hc
  have Hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually Hlog
  have Hpow := ((tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (2*((b:ℝ)+1))
  filter_upwards [Hcast,Hpow,eventually_ge_atTop 1] with N hN hP hn
  intro V _ hb hV G
  apply (covered_log hb G).weaken
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hnv : Fintype.card V ≤ N := by
    exact_mod_cast hV.trans (Real.rpow_le_self_of_one_le hn' (by norm_num))
  have hlog : Real.log (N:ℝ) ≤ c * (N:ℝ)^d := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) d)] using hN
  have hlog' : ((Nat.log 2 (Fintype.card V) : ℕ) : ℝ) ≤ Real.log (N:ℝ) / Real.log 2 :=
    (Nat.cast_le.mpr (Nat.log_mono_right hnv)).trans (by simpa [Real.logb] using Real.natLog_le_logb N 2)
  have hd' : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : (↑(Nat.log 2 (Fintype.card V)) + 1 : ℝ) * b ≤ (N:ℝ)^d := by
    rw [le_div_iff₀ hd'] at hlog'
    have hc' : c * (2*((b:ℝ)+1)) = Real.log 2 := by dsimp [c]; field_simp
    have hy : 0 ≤ ((Nat.log 2 (Fintype.card V):ℕ):ℝ) := by positivity
    dsimp only [Function.comp_apply] at hP
    have hz : ((Nat.log 2 (Fintype.card V):ℕ):ℝ) * (2*((b:ℝ)+1)) ≤ (N:ℝ)^d := by
      apply (mul_le_mul_iff_right₀ hd').mp
      calc _ = (((Nat.log 2 (Fintype.card V):ℕ):ℝ) * Real.log 2) * (2*((b:ℝ)+1)) := by ring
           _ ≤ (c * (N:ℝ)^d) * (2*((b:ℝ)+1)) := by exact mul_le_mul_of_nonneg_right (hlog'.trans hlog) (by positivity)
           _ = _ := by rw [mul_right_comm, hc', mul_comm]
    nlinarith
  exact_mod_cast (show (((Nat.log 2 (Fintype.card V) + 1) * (b * Fintype.card V) : ℕ):ℝ) ≤ N from by
    push_cast
    rw [← mul_assoc]
    calc _ ≤ (N:ℝ)^d * (N:ℝ)^(99/100:ℝ) := by gcongr
         _ = (N:ℝ) ^ (d + 99/100 : ℝ) := (Real.rpow_add (by linarith) ..).symm
         _ = _ := by norm_num [d])

end
end EG184
