import Submission.SplitApexOpenLink
import Submission.SplitApexOpenCounting

/-!
# Fixed-apex upper bounds and the exact sharp degree inequality

All parent bounds are ordinary simple-graph bounds. Every finite link order,
including zero, is covered by the all-orders parent bound. Summation is over
ALL ordered apex pairs, not just adjacent pairs. The critical cancellation is
`d^(n+3) / d^(1+beta) = d^(n+2-beta)`.
-/
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Open
open SimpleGraph Finset OrientedTheta

/-- `n` counts middles, so the connector length is `n+1`. -/
def gamma (n : ℕ) (β : ℝ) : ℝ := 1/((n:ℝ)+2-β)

theorem gamma_pos (n : ℕ) {β : ℝ} (hβ : β < 1) : 0 < gamma n β := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  unfold gamma
  exact one_div_pos.mpr (by linarith)

theorem gamma_lt_one (n : ℕ) {β : ℝ} (hβ : β < 1) : gamma n β < 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  unfold gamma
  exact (div_lt_one (by linarith)).mpr (by linarith)

def linkCoefficient (F : ℕ → ℕ) (n K : ℕ) (c β : ℝ) : ℝ :=
  ((3^(n+2)*conflictBound F n : ℕ) : ℝ)*c*(2*(K:ℝ))^(1+β)

theorem linkCoefficient_nonneg (F : ℕ → ℕ) (n K : ℕ) {c β : ℝ} (hc : 0 ≤ c) :
    0 ≤ linkCoefficient F n K c β := by unfold linkCoefficient; positivity

variable {V W : Type*} [Fintype V] [Fintype W]
    (B : SimpleGraph V) (σ : B.Coloring Bool) (G : SimpleGraph W)

/-- An ordinary parent bound applied AFTER global conflict removal. -/
theorem apex_paths_upper (hB : B.Connected) (F : ℕ → ℕ) (hF : 1 ≤ F 1)
    (n K d : ℕ) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hupper : ∀ N : ℕ, (extremalNumber N B : ℝ) ≤ c*(N:ℝ)^(1+β))
    (hmax : ∀ v, G.degree v ≤ K*d) (hfree : (envelope σ n).Free G) (z w : W) :
    ((apexPaths G F n z w).card : ℝ) ≤ linkCoefficient F n K c β*(d:ℝ)^(1+β) := by
  by_cases hzw : z = w
  · have hz : apexPaths G F n z w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_,hpz,hpw⟩ := (mem_apexPaths G F n z w p).mp hp
      exact p.first_ne_last (by omega) (hpz.trans (hzw.trans hpw.symm))
    rw [hz,card_empty,Nat.cast_zero]
    exact mul_nonneg (linkCoefficient_nonneg F n K hc) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨χ,S,hSC,hr,hi,hcount⟩ := select_link_paths G F hF n (apexPaths G F n z w) z w
    (fun p hp => (mem_apexPaths G F n z w p).mp hp)
  have he : ∀ p ∈ S, p.first = z ∧ p.last = w := fun p hp =>
    ((mem_apexPaths G F n z w p).mp (hSC hp)).2
  have hlinkfree : B.Free (linkGraph S) := by
    rintro ⟨f⟩
    exact hfree (envelope_of_link B σ hB S χ hr hi z w hzw he f)
  have hecount : ((linkGraph S).edgeFinset.card : ℝ) ≤
      c*(Fintype.card (LinkVertex S) : ℝ)^(1+β) :=
    (Nat.cast_le.mpr (card_edgeFinset_le_extremalNumber hlinkfree)).trans (hupper _)
  have horderN : Fintype.card (LinkVertex S) ≤ 2*K*d := by
    have ho := link_order_le S z w he
    have hz := hmax z
    have hw := hmax w
    nlinarith
  have horder : (Fintype.card (LinkVertex S) : ℝ) ≤ 2*(K:ℝ)*(d:ℝ) := by exact_mod_cast horderN
  let a : ℕ := 3^(n+2)*conflictBound F n
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  calc
    ((apexPaths G F n z w).card : ℝ) ≤ (a:ℝ)*(S.card:ℝ) := by exact_mod_cast hcount
    _ ≤ (a:ℝ)*((linkGraph S).edgeFinset.card : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (link_edges_ge S χ hr hi)) ha
    _ ≤ (a:ℝ)*(c*(Fintype.card (LinkVertex S) : ℝ)^(1+β)) :=
      mul_le_mul_of_nonneg_left hecount ha
    _ ≤ (a:ℝ)*(c*(2*(K:ℝ)*(d:ℝ))^(1+β)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) horder (by linarith)) hc) ha
    _ = linkCoefficient F n K c β*(d:ℝ)^(1+β) := by
      rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ 2*(K:ℝ)) (Nat.cast_nonneg d)]
      unfold linkCoefficient a
      ring

/-- Exact disintegration into ordered fixed-apex fibres; diagonal fibres vanish
by simplicity, but retaining them makes the summation uniform. -/
theorem clean_paths_disintegration (F : ℕ → ℕ) (n : ℕ) :
    (cleanPaths G F n).card = ∑ z : W, ∑ w : W, (apexPaths G F n z w).card := by
  have h := sum_fibre_card (C := cleanPaths G F n) (J := (univ : Finset (W × W)))
    (fun p => (p.first,p.last)) (fun _ _ => mem_univ _)
  simpa only [Fintype.sum_prod_type,Prod.mk.injEq,apexPaths] using h.symm

theorem clean_paths_upper (hB : B.Connected) (F : ℕ → ℕ) (hF : 1 ≤ F 1)
    (n K d : ℕ) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hupper : ∀ N : ℕ, (extremalNumber N B : ℝ) ≤ c*(N:ℝ)^(1+β))
    (hmax : ∀ v, G.degree v ≤ K*d) (hfree : (envelope σ n).Free G) :
    ((cleanPaths G F n).card : ℝ) ≤
      (Fintype.card W : ℝ)^2*linkCoefficient F n K c β*(d:ℝ)^(1+β) := by
  rw [clean_paths_disintegration G F n]
  simp only [Nat.cast_sum]
  calc
    _ ≤ ∑ _z : W, ∑ _w : W, linkCoefficient F n K c β*(d:ℝ)^(1+β) :=
      sum_le_sum (fun z _ => sum_le_sum (fun w _ => apex_paths_upper B σ G hB F hF n K d hc hβ hupper hmax hfree z w))
    _ = _ := by simp; ring

/-- The exact critical-density inequality, with no exponent loss. -/
theorem degree_power_bound [Nonempty W] (hB : B.Connected) (F : ℕ → ℕ) (hF : 1 ≤ F 1)
    (n K d : ℕ) (hd : 0 < d) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hupper : ∀ N : ℕ, (extremalNumber N B : ℝ) ≤ c*(N:ℝ)^(1+β))
    (hmax : ∀ v, G.degree v ≤ K*d) (hfree : (envelope σ n).Free G)
    (hlower : Fintype.card W*d^(n+3) ≤ 2*(cleanPaths G F n).card) :
    (d:ℝ)^((n:ℝ)+2-β) ≤ (2*linkCoefficient F n K c β)*(Fintype.card W:ℝ) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hN : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hlo : (Fintype.card W:ℝ)*(d:ℝ)^(n+3) ≤ 2*((cleanPaths G F n).card:ℝ) := by
    exact_mod_cast hlower
  have hup := clean_paths_upper B σ G hB F hF n K d hc hβ hupper hmax hfree
  have hcancel : (d:ℝ)^(n+3) ≤ (2*linkCoefficient F n K c β)*(Fintype.card W:ℝ)*(d:ℝ)^(1+β) := by
    apply (mul_le_mul_iff_right₀ hN).mp
    nlinarith
  have hsplit : (d:ℝ)^(n+3) = (d:ℝ)^((n:ℝ)+2-β)*(d:ℝ)^(1+β) := by
    rw [←Real.rpow_add hdR]
    have he : (n:ℝ)+2-β+(1+β) = ((n+3:ℕ):ℝ) := by push_cast; ring
    rw [he,Real.rpow_natCast]
  rw [hsplit] at hcancel
  exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hdR (1+β))).mp hcancel

/-- Taking the reciprocal power of the positive critical exponent. -/
theorem degree_bound_of_clean_count [Nonempty W] (hB : B.Connected) (F : ℕ → ℕ) (hF : 1 ≤ F 1)
    (n K d : ℕ) (hd : 0 < d) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hupper : ∀ N : ℕ, (extremalNumber N B : ℝ) ≤ c*(N:ℝ)^(1+β))
    (hmax : ∀ v, G.degree v ≤ K*d) (hfree : (envelope σ n).Free G)
    (hlower : Fintype.card W*d^(n+3) ≤ 2*(cleanPaths G F n).card) :
    (d:ℝ) ≤ (2*linkCoefficient F n K c β)^(gamma n β)*(Fintype.card W:ℝ)^(gamma n β) := by
  have hpow := degree_power_bound B σ G hB F hF n K d hd hc hβ hupper hmax hfree hlower
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hpow (gamma_pos n hβ1).le
  have hs : (0:ℝ) < (n:ℝ)+2-β := by have hn := Nat.cast_nonneg (α := ℝ) n; linarith
  have he : ((n:ℝ)+2-β)*gamma n β = 1 := by unfold gamma; field_simp
  rw [←Real.rpow_mul (Nat.cast_nonneg d),he,Real.rpow_one,
    Real.mul_rpow (mul_nonneg (by norm_num) (linkCoefficient_nonneg F n K hc)) (Nat.cast_nonneg _)] at h
  exact h

end Erdos571.SplitApex.Open
