import Submission.Proof.FiberVC

/-! # Prime cycles at any fixed rate below two, with a positive linear margin -/

namespace Erdos138.OrdinaryGain

open Finset Filter FiberTransfer
open scoped Topology

/-- At least `r` slots disagree with *each* constant bit, on every nonzero cyclic step. -/
def Robust (k r p : ℕ) (b : ZMod p → Fin 2) : Prop := ∀ a d : ZMod p, d ≠ 0 →
    ∀ c : Fin 2, r ≤ (univ.filter (fun j : Fin k ↦ b (a+(j.val:ZMod p)*d) ≠ c)).card

private theorem robust_word {k p : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hkp : k ≤ p)
    {η : ℝ} (he : 0 < η) (he' : η < 1/2)
    (size : 8 * (p:ℝ) * k^2 * Real.exp (Real.binEntropy η)^k ≤ 2^k) :
    ∃ b : ZMod p → Fin 2, Robust k ⌊η*k⌋₊ p b := by
  classical
  let t := ⌊η*(k:ℝ)⌋₊
  let L : Finset (Fin k → Fin 2) := univ.filter fun m ↦ (ones m).card ≤ t
  let flip (m : Fin k → Fin 2) (j : Fin k) := (1:Fin 2)-m j
  let U := L ∪ L.image flip
  have hdim : (L.image ones).vcDim ≤ t := by
    apply Finset.sup_le; intro s hs
    obtain ⟨z,hz,hsz⟩ := (Finset.mem_shatterer.mp hs).exists_superset
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    exact (card_le_card hsz).trans (mem_filter.mp hm).2
  have hv : ((L.image ones).vcDim:ℝ) ≤ η*k := (Nat.cast_le.mpr hdim).trans (Nat.floor_le (by positivity))
  have hcard := mask_count he he' hv
  have hU : U.card ≤ 2*L.card := (card_union_le _ _).trans (by
    have hI := card_image_le (s:=L) (f:=flip); omega)
  have hbound' : 4*(p:ℝ)*(k:ℝ)^2*U.card ≤ 2^k := calc
    _ ≤ 4*(p:ℝ)*(k:ℝ)^2*(2*Real.exp (Real.binEntropy η)^k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (by exact_mod_cast hU : (U.card:ℝ) ≤ 2*L.card).trans (by gcongr)
    _ = _ := by ring
    _ ≤ _ := size
  have hbound : 4*p*k^2*U.card ≤ 2^k := by exact_mod_cast hbound'
  obtain ⟨b,hb⟩ := avoid_cyclic_library hp hk hkp (fun _ _ ↦ U) (fun _ _ _ ↦ le_rfl) hbound
  refine ⟨b,fun a d hd c ↦ ?_⟩
  let m (j : Fin k) := b (a+(j.val:ZMod p)*d)
  have hnot : m ∉ U := fun h ↦ hb a d hd m h (fun _ ↦ rfl)
  by_contra! h
  apply hnot
  fin_cases c
  · apply mem_union_left
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    exact (card_le_card (fun j hj ↦ mem_filter.mpr ⟨mem_univ _,by
      change m j ≠ 0; rw [(mem_filter.mp hj).2]; decide⟩)).trans h.le
  · apply mem_union_right; apply mem_image.mpr
    refine ⟨flip m,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · refine (card_le_card (fun j hj ↦ mem_filter.mpr ⟨mem_univ _,?_⟩)).trans h.le
      change m j ≠ 1
      intro hm; have hh := (mem_filter.mp hj).2
      change 1 - m j = (1:Fin 2) at hh
      simp [hm] at hh
    · funext j; dsimp [flip]; abel

/-- Size between `b^k` and `4*b^k`; the margin is a fixed positive fraction of `k`,
uniform on the full tail, for *each* fixed `1 < b < 2`. -/
theorem eventually_robust_root {b : ℝ} (hb : 1 < b) (hb2 : b < 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ k : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ k ≤ p ∧ b^k ≤ (p:ℝ) ∧
      (p:ℝ) ≤ 4*b^k ∧ ∃ B : ZMod p → Fin 2, Robust k ⌊η*k⌋₊ p B := by
  have hb0 : 0<b := by linarith
  have hcont : Continuous (fun x : ℝ ↦ b*Real.exp (Real.binEntropy x)) :=
    continuous_const.mul (Real.continuous_exp.comp Real.binEntropy_continuous)
  obtain ⟨η,he,he',hs⟩ : ∃ η : ℝ, 0<η ∧ η<1/2 ∧ b*Real.exp (Real.binEntropy η)<2 := by
    have h : ∀ᶠ x : ℝ in 𝓝[>] 0, b*Real.exp (Real.binEntropy x)<2 :=
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa)
    have h2 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1/2 := (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    obtain ⟨x,hx,hx',hx''⟩ := (hpos.and (h2.and h)).exists
    exact ⟨x,hx,hx',hx''⟩
  let z := b*Real.exp (Real.binEntropy η)
  have hz : 0 < z := by dsimp [z]; positivity
  have hsmall := tendsto_pow_const_div_const_pow_of_one_lt 2
    (show (1:ℝ)<2/z by rwa [lt_div_iff₀ hz,one_mul])
  have ht : ∀ᶠ k : ℕ in atTop, (k:ℝ)^2/(2/z)^k < 1/32 := hsmall.eventually (gt_mem_nhds (by norm_num))
  have hklt : ∀ᶠ k : ℕ in atTop, (k:ℝ) < b^k := by
    have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 hb).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [h] with k hk
    simpa only [pow_one,div_lt_one (by positivity : (0:ℝ)<b^k)] using hk
  refine ⟨η,he,?_⟩
  filter_upwards [ht,hklt,eventually_ge_atTop (2:ℕ)] with k h hkb hk
  let m := ⌈b^k⌉₊
  have hm' : b^k ≤ (m:ℝ) := Nat.le_ceil _
  have hm0 : 0 < m := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨p,hp,hmp,hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm0.ne'
  have hmp' : (m:ℝ) < p := by exact_mod_cast hmp
  have hkp : k ≤ p := by exact_mod_cast (hkb.le.trans hm' |>.trans hmp'.le)
  have hpm' : (p:ℝ) ≤ 2*m := by exact_mod_cast hp2m
  have hbp : (p:ℝ) ≤ 4*b^k := by
    have := Nat.ceil_lt_add_one (show 0 ≤ b^k by positivity)
    linarith [one_le_pow₀ hb.le (n:=k)]
  refine ⟨p,hp,hkp,hm'.trans hmp'.le,hbp,robust_word hp hk hkp he he' ?_⟩
  rw [div_pow,div_div_eq_mul_div] at h
  have hh := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^k) (by norm_num : (0:ℝ)<32)).mp h
  dsimp [z] at hh; rw [mul_pow] at hh
  calc
    8*(p:ℝ)*(k:ℝ)^2*Real.exp (Real.binEntropy η)^k ≤
      8*(4*b^k)*(k:ℝ)^2*Real.exp (Real.binEntropy η)^k := by gcongr
    _ ≤ 2^k := by linarith only [hh]

end Erdos138.OrdinaryGain
