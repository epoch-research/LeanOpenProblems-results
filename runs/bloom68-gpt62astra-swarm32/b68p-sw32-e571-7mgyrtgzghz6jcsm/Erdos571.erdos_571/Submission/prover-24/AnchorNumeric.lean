import FormalConjecturesUtil

/-! # Numerical estimates for the anchored subdivision recursion -/

open SimpleGraph Filter Finset Asymptotics

namespace Erdos571

/-- The number of edges in the packed shadow controls the ambient degree scale. -/
theorem degree_bound_of_shadow {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (k K B D₀ : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {n d : ℕ}, 0 < n →
      (D₀ ≤ d → ∃ m e : ℕ, m ≤ 2*K*d ∧ d^(k+2) ≤ B*n*e ∧
         (e : ℝ) ≤ A * (m : ℝ)^(1+x)) →
      (d : ℝ) ≤ L * (n : ℝ)^((k : ℝ)+1-x)⁻¹ := by
  let q : ℝ := (k : ℝ)+1-x
  let c : ℝ := (B : ℝ)*A*(2*(K : ℝ))^(1+x)
  have hq : 0 < q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let L : ℝ := max (max 1 D₀) (c^q⁻¹)
  have hL₁ : 1 ≤ L := (le_max_left ..).trans (le_max_left ..)
  have hLD : (D₀ : ℝ) ≤ L := (le_max_right ..).trans (le_max_left ..)
  have hLC : c ^ q⁻¹ ≤ L := le_max_right ..
  refine ⟨L,hL₁, ?_⟩
  intro n d hn h
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 1 ≤ (n : ℝ)^q⁻¹ := Real.one_le_rpow hn₁ (inv_nonneg.mpr hq.le)
  change (d : ℝ) ≤ L * (n : ℝ)^q⁻¹
  rcases le_or_gt D₀ d with hD | hD
  · obtain ⟨m, e, hm, hpow, he⟩ := h hD
    rcases eq_or_lt_of_le (Nat.zero_le d) with hd | hd
    · simp only [← hd, Nat.cast_zero]; positivity [show 0 ≤ L by linarith]
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hm' : (m : ℝ) ≤ (2 * (K : ℝ))*(d : ℝ) := by exact_mod_cast hm
    have hpow' : (d : ℝ)^(k+2) ≤ (B : ℝ)*n*e := by exact_mod_cast hpow
    have hdp : (d : ℝ)^q ≤ c * n := by
      apply le_of_mul_le_mul_right (a := (d : ℝ)^(1+x)) _ (Real.rpow_pos_of_pos hd' _)
      calc
        (d : ℝ)^q*(d : ℝ)^(1+x) = (d : ℝ)^(k+2) := by
          rw [← Real.rpow_add hd', show q+(1+x)=(↑(k+2 : ℕ):ℝ) by dsimp [q]; push_cast; ring,
            Real.rpow_natCast]
        _ ≤ (B : ℝ)*n*e := hpow'
        _ ≤ (B : ℝ)*n*(A*(m : ℝ)^(1+x)) := mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ (B : ℝ)*n*(A*((2*(K : ℝ))*(d : ℝ))^(1+x)) := by gcongr
        _ = c*(n:ℝ)*(d : ℝ)^(1+x) := by rw [Real.mul_rpow (by positivity) (by positivity)]; dsimp [c]; ring
    calc
      (d : ℝ) ≤ (c*n)^q⁻¹ := (Real.le_rpow_inv_iff_of_pos hd'.le (by positivity) hq).2 hdp
      _ = c^q⁻¹*(n : ℝ)^q⁻¹ := Real.mul_rpow hc (by positivity)
      _ ≤ L*(n : ℝ)^q⁻¹ := mul_le_mul_of_nonneg_right hLC (by positivity)
  · calc
      (d : ℝ) ≤ D₀ := by exact_mod_cast hD.le
      _ ≤ L := hLD
      _ ≤ L * (n : ℝ)^q⁻¹ := le_mul_of_one_le_right (by linarith) hn'

/-- A power-law bound on an extremal number at infinity may be made uniform. -/
theorem uniform_extremal_bound {W : Type*} (H : SimpleGraph W) {y : ℝ} (hy : 0 ≤ y)
    (h : (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^y)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ, (extremalNumber m H : ℝ) ≤ A * (m : ℝ)^y := by
  obtain ⟨C,hC,hbound⟩ := h.exists_nonneg
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound.bound
  let D := (range N).sup (extremalNumber · H)
  refine ⟨max C D,hC.trans <| le_max_left .., fun m => ?_⟩
  have hm₀ : 0 ≤ (m : ℝ)^y := Real.rpow_nonneg m.cast_nonneg _
  by_cases hm : N ≤ m
  · have h' : (extremalNumber m H : ℝ) ≤ C*(m : ℝ)^y := by
      simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg hm₀] using hN m hm
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hm₀)
  rcases m.eq_zero_or_pos with rfl | hp
  · classical
    have hz : extremalNumber 0 H = 0 := by simp [extremalNumber]
    rw [hz, Nat.cast_zero]; exact mul_nonneg (hC.trans <| le_max_left ..) (Real.rpow_nonneg (by simp) _)
  · have hp' : 1 ≤ (m : ℝ)^y := Real.one_le_rpow (by exact_mod_cast hp) hy
    have hD : extremalNumber m H ≤ D := le_sup (f := (extremalNumber · H)) (mem_range.mpr (Nat.lt_of_not_ge hm))
    exact (Nat.cast_le.mpr hD).trans <| (le_max_right _ _).trans
      (le_mul_of_one_le_right (hC.trans <| le_max_left ..) hp')

/-- The only input needed about the anchored transformation from the finite combinatorial
    extraction. On a nearly regular host, the old extremal number bounds the size of a packed
    shadow with many edges. -/
def PackedShadowBound {W W' : Type*} (k : ℕ) (H : SimpleGraph W) (H' : SimpleGraph W') : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ B D₀ : ℕ, ∀ {U : Type} [Fintype U] [Nonempty U]
      (G : SimpleGraph U) [DecidableRel G.Adj], G.IsBipartite → H'.Free G → ∀ d : ℕ,
      D₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
        ∃ m : ℕ, m ≤ 2*K*d ∧ d^(k+2) ≤ B*(Fintype.card U)*extremalNumber m H

/-- Convert the packed-shadow estimate to the degree bound required by almost regularization. -/
theorem regular_bound_of_packed {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {k : ℕ} {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (hOld : (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^(1+x)))
    (hpack : PackedShadowBound k H H') :
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Type} [Fintype U] [Nonempty U]
      (G : SimpleGraph U) [DecidableRel G.Adj], G.IsBipartite → H'.Free G → ∀ d : ℝ,
      (∀ v, d ≤ G.degree v ∧ (G.degree v : ℝ) ≤ K*d) →
        d ≤ C * (Fintype.card U : ℝ)^((k : ℝ)+1-x)⁻¹ := by
  obtain ⟨A,hA,hA'⟩ := uniform_extremal_bound H (by linarith : 0 ≤ 1+x) hOld
  intro K hK
  let kK : ℕ := ⌈K⌉₊
  have hK' : K ≤ (kK : ℝ) := Nat.le_ceil _
  obtain ⟨B,D,h'⟩ := hpack kK (by exact_mod_cast hK.trans hK')
  obtain ⟨C,hC,hcut⟩ := degree_bound_of_shadow hx₀ hx₁ k kK B D A hA
  refine ⟨C, by linarith, ?_⟩
  intro U _ _ G _ hb hf d hd
  let d' : ℕ := ⌈d⌉₊
  have hdd' : d ≤ (d' : ℝ) := Nat.le_ceil _
  apply hdd'.trans (hcut Fintype.card_pos ?_)
  intro hD
  have hdeg (v : U) : d' ≤ G.degree v ∧ G.degree v ≤ kK*d' := by
    refine ⟨Nat.ceil_le.mpr (hd v).1, ?_⟩
    have hh : (G.degree v : ℝ) ≤ (kK : ℝ)*(d' : ℝ) := calc
      _ ≤ K * d := (hd v).2
      _ ≤ K * (d' : ℝ) := mul_le_mul_of_nonneg_left hdd' (by linarith)
      _ ≤ (kK : ℝ) * (d' : ℝ) := mul_le_mul_of_nonneg_right hK' (by positivity)
    exact_mod_cast hh
  obtain ⟨m,hm,he⟩ := h' G hb hf d' hD hdeg
  exact ⟨m,_,hm,he,hA' m⟩

end Erdos571

