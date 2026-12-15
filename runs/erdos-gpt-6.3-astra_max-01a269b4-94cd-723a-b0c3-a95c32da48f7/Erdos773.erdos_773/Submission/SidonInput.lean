import Submission.SidonData

/-! # Extremal Sidon sets give inputs to the cut form -/
noncomputable section
open Filter Finset
namespace E773

/-- A nonzero term would give an equality of sums of squares, and the cut
excludes both ways in which the Sidon property can hold for that equality. -/
private theorem sidon_term_zero {A : Finset ℕ} {f : Fn} (hA : IsSidon (A : Set ℕ))
    (hf : ∀ x, f x ≠ 0 → ∃ y ∈ A, x ^ 2 = (y : ℤ)) {p a : ZZ} (hc : Clean p a) :
    term4 f f f f p a = 0 := by
  by_contra h
  simp only [term4, mul_eq_zero, star_eq_zero, not_or] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  obtain ⟨x, hx, ex⟩ := hf _ h₁
  obtain ⟨y, hy, ey⟩ := hf _ h₂
  obtain ⟨z, hz, ez⟩ := hf _ h₃
  obtain ⟨w, hw, ew⟩ := hf _ h₄
  have he : x + w = y + z := by
    have e := Pyth p a
    rw [ex, ew, ey, ez] at e
    exact_mod_cast e
  rcases hA x hx y hy w hw z hz he with ⟨hxy, _⟩ | ⟨hxz, _⟩
  · exact hc.1 (by rw [ex, ey, hxy])
  · exact hc.2.1 (by rw [ex, ez, hxz])

/-- Take just the positive root of each square, preserving cardinality. -/
private theorem extremal_sidon_input (n : ℕ) :
    ∃ f : Fn, Supported n f ∧ Bounded 1 f ∧
      (∀ k : ℕ, n ≤ k → ‖avg k f‖ = (maxSquares n : ℝ) / k) ∧
      ∀ p a, Clean p a → term4 f f f f p a = 0 := by
  let B := (Icc 1 n).image fun j : ℕ => j ^ 2
  have hn : (B.powerset.filter fun A : Finset ℕ => IsSidon (A : Set ℕ)).Nonempty :=
    ⟨∅, by simp [IsSidon]⟩
  obtain ⟨A, hA, hcard⟩ := exists_mem_eq_sup _ hn Finset.card
  change maxSquares n = A.card at hcard
  obtain ⟨hsub, hsid⟩ := mem_filter.mp hA
  have hr (y : ℕ) (hy : y ∈ A) : (y.sqrt : ℤ) ^ 2 = (y : ℤ) ∧ (y.sqrt : ℤ) ∈ bs n := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_powerset.mp hsub hy)
    simp [Nat.sqrt_eq', mem_bs, (mem_Icc.mp hj).2]
  let S := A.image fun y => (y.sqrt : ℤ)
  have hs : S ⊆ bs n := image_subset_iff.mpr fun y hy => (hr y hy).2
  have hsize : S.card = maxSquares n := by
    rw [hcard]
    apply card_image_iff.mpr
    intro x hx y hy he
    have hxy : (x : ℤ) = (y : ℤ) :=
      (hr x hx).1.symm.trans ((congrArg (fun z : ℤ => z ^ 2) he).trans (hr y hy).1)
    exact_mod_cast hxy
  let f : Fn := fun x => if x ∈ S then 1 else 0
  refine ⟨f, fun x hx => if_neg fun h => hx (hs h), ?_, ?_, ?_⟩
  · intro x
    unfold f
    split <;> simp
  · intro k hk
    unfold avg f
    rw [sum_ite_mem, inter_eq_right.mpr (hs.trans (bs_mono hk)), sum_const, nsmul_eq_mul,
      mul_one, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
      hsize, div_eq_mul_inv, mul_comm]
  · intro p a hc
    refine sidon_term_zero hsid ?_ hc
    intro x hx
    have hxS : x ∈ S := by simpa [f] using hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hxS
    exact ⟨y, hy, (hr y hy).1⟩

theorem sidon_input [Scale] (m : ℕ → ℕ) (hm : ∀ᶠ i in U, m i ≤ N i)
    (h : ¬ Tiny (vn (fun i => maxSquares (m i)) / nH)) : CounterInput := by
  choose f hs hb hmean hzero using fun i => extremal_sidon_input (m i)
  refine ⟨f, ⟨?_, fun _ => 1, mild_one, .of_forall hb⟩, ?_, ?_⟩
  · exact hm.mono fun i hi x hx => hs i x fun hmem => hx (bs_mono hi hmem)
  · have he : vc (mean f) = vn (fun i => maxSquares (m i)) / nH := by
      to_ev
      exact hm.mono fun i hi => hmean i (N i) hi
    rwa [he]
  · intro W
    to_ev
    refine .of_forall fun i => norm_eq_zero.mpr ?_
    unfold L form4
    refine mul_eq_zero_of_right _ (sum_eq_zero fun p _ => mul_eq_zero_of_right _ ?_)
    exact sum_eq_zero fun a ha => hzero i p a (mem_filter.mp ha).2

end E773
