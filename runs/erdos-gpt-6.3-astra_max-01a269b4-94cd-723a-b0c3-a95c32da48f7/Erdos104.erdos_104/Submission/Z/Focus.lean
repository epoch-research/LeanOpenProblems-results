import Submission.Z.Base

noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System}

theorem focus (h : Bank Y C) (ht : Target Y F) : Nonempty (Lens Y C F) := by
  obtain ⟨δ,hδ,hF⟩ := ht
  obtain ⟨L,_,hC⟩ := h.pos
  -- Fix the cost per target edge before choosing the population scale.
  let B := max 1 (L / δ)
  have hB : 1 ≤ B := le_max_left _ _
  have hD : 1 ≤ ChartD a.K :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ a.hk)
  obtain ⟨A,hA,win⟩ := W.window hD hB
  have grow : Tendsto (fun i => δ * Y.size i ^ 2) Y.U atTop := by
    simpa only [pow_two] using (Y.big.atTop_mul_atTop₀ Y.big).const_mul_atTop hδ
  -- Choosing the radius in a positive subtype also covers indices off the filter.
  let Good (j n : ℕ) (x : Edge × Edge × {r : ℝ // 0 < r}) :=
    F n ⊆ Y.E n ∧ ∃ w : Window (Y.p n).n (F n) (C n) j A, x = (w.e,w.f,⟨w.r,w.hr⟩)
  have hw : ∀ᶠ i in Y.t.zoom.U, ∃ x, Good (k i) (parent i) x := by
    apply Y.t.before (P := fun j n => ∃ x, Good j n x)
    intro j hj
    filter_upwards [hF,hC,grow.eventually (eventually_ge_atTop ((2*j^2 : ℕ) : ℝ))]
      with n hn hc hm
    have hsum : (∑ p ∈ (Y.p n).n.P, C n p) ≤ B * (F n).card := calc
      _ ≤ L * Y.size n ^ 2 := (div_le_iff₀ (sq_pos_of_pos (Y.pos n))).mp hc.1
      _ = (L / δ) * (δ * Y.size n ^ 2) := by rw [← mul_assoc, div_mul_cancel₀ _ hδ.ne']
      _ ≤ _ := mul_le_mul (le_max_right _ _) hn.2 (by positivity) (zero_le_one.trans hB)
    obtain ⟨w⟩ := win ((Y.p n).marks.sub hn.1) (C n) hc.2 hsum j hj
      (Nat.cast_le.mp (hm.trans hn.2))
    exact ⟨_,hn.1,w,rfl⟩
  let : Nonempty {r : ℝ // 0 < r} := ⟨⟨1,one_pos⟩⟩
  obtain ⟨x,hx⟩ := Time.choose (t := Y.t.zoom) hw
  refine ⟨⟨fun i => (x i).1, fun i => (x i).2.1, fun i => (x i).2.2.val,
    fun i => (x i).2.2.property, A, hA, h, ?_⟩⟩
  filter_upwards [hx] with i hi
  obtain ⟨hs,w,he⟩ := hi
  rw [he]
  exact ⟨hs,w.he,w.hf,w.sep,w.low,w.high⟩

end Erdos104.Z
