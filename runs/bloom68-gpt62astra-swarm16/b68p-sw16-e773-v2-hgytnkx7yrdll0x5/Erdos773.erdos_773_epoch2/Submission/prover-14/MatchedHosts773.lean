import Submission.ObservedBSG773
import Submission.PeakLift773

/-! # Matched original integer rows in two sparse derivative hosts

This file goes all the way from real-turn ordinary derivative peaks to two independently
small-doubling true graphs in `ℤ × UnitAddCircle`.  All approximation is at the original
frequencies, not at any common parameter before dilation.
-/
namespace Erdos773.MatchedHosts
noncomputable section
open Finset Bias PeakGrid
open scoped Pointwise

variable {ι : Type*} [DecidableEq ι]

/-- A true graph in unwrapped lag and the exact frequency circle. Every point, not merely
a point selected after extracting some tube, is a peak at its actual lifted frequency. -/
structure Host (N : ℕ) (f : ℤ → ℂ) (τ : ℝ) (D : ℕ) (Y : Finset HostPoint) : Prop where
  nonempty : Y.Nonempty
  bounded : ∀ p ∈ Y, p.1 ∈ box (2*N)
  graph : Set.InjOn Prod.fst (Y : Set HostPoint)
  small : (Y+Y).card ≤ D * Y.card
  freq : ∀ (h : ℤ) (u : ℝ), (h,(u:UnitAddCircle)) ∈ Y → τ ≤ derivPeak N f h (2*Real.pi*u)

/-- Uniform polynomial budgets for integer rows having multiplicities, inverse peak
heights, and inverse row density all bounded by `K`. -/
def base (K : ℕ) := 68*K^2
def loss (K : ℕ) := ObservedBSG.nextK (ObservedBSG.nextK (base K))
def dbl (K : ℕ) := ObservedBSG.doubling (ObservedBSG.nextK (base K))

private def node (P : ℕ) [NeZero P] (l : ι → ℤ) (θ : ι → ℝ) (r : ι) : Node P :=
  ((l r : ℤ), rounded P (θ r))

omit [DecidableEq ι] in
private lemma prep {N P K : ℕ} [NeZero P] (R : Finset ι) (l : ι → ℤ) (θ : ι → ℝ)
    (f : ℤ → ℂ) (hs : ∀ x ∉ box N, f x = 0) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hN : 0 < N) (hk : 0 < K) (hP : 8*N<P) (hPf : 6*Real.pi*N≤(1/(K:ℝ))*P)
    (hPu : (P:ℝ) ≤ 34*(K:ℝ)*N) (hc : ∀ h, (R.filter fun r => l r = h).card ≤ K)
    (hp : ∀ r ∈ R, 1/(K:ℝ) ≤ derivPeak N f (l r) (2*Real.pi*(θ r))) :
    (∀ h, (R.filter (fun r => (node P l θ r).1 = h)).card ≤ base K) ∧
    (∀ r ∈ R, (P:ℝ) ≤ base K * PeakEnergy773.peak (pad P f) (node P l θ r).1 (node P l θ r).2) ∧
    R.image (node P l θ) ⊆ spectrum N P f (1/(K:ℝ)/2) := by
  classical
  have hk0 : (0:ℝ)<K := by exact_mod_cast hk
  have ht : (0:ℝ)<1/(K:ℝ) := by positivity
  have hb (r : ι) (hr : r ∈ R) := lag_mem_of_peak hs ht (hp r hr)
  have hsub : R.image (node P l θ) ⊆ spectrum N P f (1/(K:ℝ)/2) := by
    rintro _ hm; obtain ⟨r,hr,rfl⟩ := mem_image.mp hm
    exact (rounded_matched hN (by omega : 6*N<P) hs hf ht hPf (hp r hr)
      (t := (θ r : UnitAddCircle)) (le_refl _)).1
  refine ⟨fun h => ?_, fun r hr => ?_, hsub⟩
  · have hfilter : R.filter (fun r => (node P l θ r).1 = h) ⊆ R.filter (fun r => l r = h.valMinAbs) := by
      intro r hr
      obtain ⟨hr,hh⟩ := mem_filter.mp hr
      have hc' := signed_cast_of_mem_box (by omega : 2*(2*N)<P) (hb r hr)
      exact mem_filter.mpr ⟨hr,hc'.symm.trans (congrArg ZMod.valMinAbs hh)⟩
    exact ((card_le_card hfilter).trans (hc _)).trans <| by
      dsimp [base]; nlinarith only [Nat.le_mul_self K]
  · have hh := (mem_spectrum.mp (hsub (mem_image_of_mem _ hr))).2
    calc
      (P:ℝ) ≤ 34*K*N := hPu
      _ = (base K:ℝ) * ((1/(K:ℝ)/2)*N) := by dsimp [base]; push_cast; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

set_option maxHeartbeats 800000 in
omit [DecidableEq ι] in
private lemma piece_lift {N P D : ℕ} [NeZero P] {R S : Finset ι} {l : ι → ℤ} {θ : ι → ℝ}
    {Y : Finset (Node P)} {f : ℤ → ℂ} {τ : ℝ} (hN : 0 < N) (hP : 8*N<P)
    (hs : ∀ x ∉ box N, f x = 0) (hne : S.Nonempty)
    (hc : ObservedBSG.Piece (node P l θ) R S Y D)
    (hu : R.image (node P l θ) ⊆ spectrum N P f τ)
    (hl : ∀ r ∈ S, l r ∈ box (2*N)) :
    Host N f τ D (liftSet Y) ∧ ∀ r ∈ S,
      ∃ z : UnitAddCircle, (l r,z) ∈ liftSet Y ∧ ‖z-(θ r:UnitAddCircle)‖ ≤ 1/(2*(P:ℝ)) := by
  have hy := hc.used.trans hu
  have hy' := restricted_spectrum hy
  have hh : ∀ r ∈ S, (l r, ZMod.toAddCircle (rounded P (θ r))) ∈ liftSet Y := fun r hr =>
    (mem_liftSet_iff (hl r hr) (by omega : 4*N<P)).mpr ⟨_,hc.reaches _ hr,rfl⟩
  refine ⟨⟨?_, ?_, (liftSet_graph_iff _).mpr hc.graph, ?_, ?_⟩,
    fun r hr => ⟨_,hh _ hr, rounded_gap ..⟩⟩
  · obtain ⟨r,hr⟩ := hne; exact ⟨_,hh r hr⟩
  · rintro p hp; obtain ⟨q,hq,rfl⟩ := mem_map.mp hp; exact hy' q hq
  · rw [card_lift_add hP hy' hy', card_liftSet]; exact hc.small
  · intro h u hm
    exact derivPeak_of_mem_lift hy hN (by omega : 6*N<P) hs hm

/-- Full finite two-host selector. `θ₁,θ₂` may encode *any* two different multiples of a
single common parameter chosen on each original row; neither that parameter nor any of its
integral multiples is changed. The only loss in vertical accuracy is at most `1/N`. -/
theorem select (R : Finset ι) (l₁ l₂ : ι → ℤ) (θ₁ θ₂ : ι → ℝ) (f₁ f₂ : ℤ → ℂ)
    (N K : ℕ) (hN : 0<N) (hK : 0<K) (hd : N ≤ K*R.card)
    (hs₁ : ∀ x ∉ box N, f₁ x = 0) (hs₂ : ∀ x ∉ box N, f₂ x = 0)
    (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) (hf₂ : ∀ x, ‖f₂ x‖ ≤ 1)
    (hc₁ : ∀ h, (R.filter fun r => l₁ r = h).card ≤ K)
    (hc₂ : ∀ h, (R.filter fun r => l₂ r = h).card ≤ K)
    (hp₁ : ∀ r ∈ R, 1/(K:ℝ) ≤ derivPeak N f₁ (l₁ r) (2*Real.pi*(θ₁ r)))
    (hp₂ : ∀ r ∈ R, 1/(K:ℝ) ≤ derivPeak N f₂ (l₂ r) (2*Real.pi*(θ₂ r))) :
    ∃ S ⊆ R, ∃ Y₁ Y₂ : Finset HostPoint, N ≤ loss K*S.card ∧
      Host N f₁ (1/(K:ℝ)/2) (dbl K) Y₁ ∧ Host N f₂ (1/(K:ℝ)/2) (dbl K) Y₂ ∧
      ∀ r ∈ S, (∃ z, (l₁ r,z) ∈ Y₁ ∧ ‖z-(θ₁ r:UnitAddCircle)‖ ≤ 1/(N:ℝ)) ∧
        (∃ z, (l₂ r,z) ∈ Y₂ ∧ ‖z-(θ₂ r:UnitAddCircle)‖ ≤ 1/(N:ℝ)) := by
  classical
  let P := fixedSize N (K:ℝ)
  have hk : (1:ℝ)≤K := by exact_mod_cast hK
  have ⟨hP,hPf,hPu⟩ := fixedSize_spec hN hk
  change 8*N<P at hP
  change _ ≤ 1/(K:ℝ)*P at hPf
  change (P:ℝ) ≤ _ at hPu
  let _ : NeZero P := ⟨(by omega : P≠0)⟩
  obtain ⟨hC₁,hτ₁,hsub₁⟩ := prep R l₁ θ₁ f₁ hs₁ hf₁ hN hK hP hPf hPu hc₁ hp₁
  obtain ⟨hC₂,hτ₂,hsub₂⟩ := prep R l₂ θ₂ f₂ hs₂ hf₂ hN hK hP hPf hPu hc₂ hp₂
  have hbk : 0 < base K := by dsimp [base]; positivity
  have hden : P ≤ base K*R.card := calc
    _ ≤ 34*K*N := by exact_mod_cast hPu
    _ ≤ 34*K*(K*R.card) := Nat.mul_le_mul_left _ hd
    _ ≤ _ := by dsimp [base]; ring_nf; omega
  obtain ⟨S,hSR,V₁,V₂,hr₁,hr₂,hsize,_⟩ := ObservedBSG.paired R _ _ _ _ (base K) hbk hden
    (norm_pad_le_one hf₁) (norm_pad_le_one hf₂) hC₁ hC₂ hτ₁ hτ₂
  have hdS : N ≤ loss K*S.card := (by omega : N≤P).trans hsize
  have hne : S.Nonempty := card_pos.mp <| by by_contra! hh; rw [Nat.eq_zero_of_le_zero hh, Nat.mul_zero] at hdS; omega
  have ht : 0<1/(K:ℝ) := by positivity
  obtain ⟨hy₁,hw₁⟩ := piece_lift hN hP hs₁ hne hr₁ hsub₁ (fun r hr => lag_mem_of_peak hs₁ ht (hp₁ r (hSR hr)))
  obtain ⟨hy₂,hw₂⟩ := piece_lift hN hP hs₂ hne hr₂ hsub₂ (fun r hr => lag_mem_of_peak hs₂ ht (hp₂ r (hSR hr)))
  have he : (1:ℝ)/(2*P) ≤ 1/N := by
    gcongr
    exact_mod_cast (by omega : N ≤ 2*P)
  refine ⟨S,hSR,_,_,hdS,{hy₁ with small := hy₁.small.trans ?_},hy₂,?_⟩
  · exact Nat.mul_le_mul_right _ (ObservedBSG.doubling_mono (ObservedBSG.le_nextK _ hbk))
  · intro r hr
    obtain ⟨z,hz,hw⟩ := hw₁ r hr
    obtain ⟨z',hz',hw'⟩ := hw₂ r hr
    exact ⟨⟨z,hz,hw.trans he⟩,⟨z',hz',hw'.trans he⟩⟩
end
end Erdos773.MatchedHosts
