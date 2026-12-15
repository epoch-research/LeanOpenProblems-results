import Submission.PSData

/-! # Comparing modeled packet pairs with their projected representatives -/
noncomputable section
namespace E773.GM
open Filter

/-- If either side is non-tiny, its resonance test allows a major-arc comparison. -/
private theorem close_on_major [Scale] {x y : ℕ → ℂ} {a : H}
    (hx : ¬ Tiny (vc x) → Major 1200 2 a) (hy : ¬ Tiny (vc y) → Major 10000 2 a)
    (h : Major 10000 2 a → Close x y) : Close x y := by
  by_cases tx : Tiny (vc x)
  · by_cases ty : Tiny (vc y)
    · exact (tx.add ty).mono (vc_nonneg _) (vc_sub_le x y)
    · exact h (hy ty)
  · exact h ((hx tx).mono (by decide))

/-- Absorb the radial carrier into the profile before comparing lattice means. -/
theorem modelMean [Scale] (h : RadialLift) (hr : MeanRes) (hr' : RadMean)
    (hs : SpatialMean) : ModelMean := by
  intro X V hX hV
  obtain ⟨m,A,hm,hA,he⟩ := hV.unpack
  have ht := hr' (fun i => (m i : ℕ)) _ (fun i => (X i).1.a) hm hA.proj
  refine Close.trans (close_on_major (fun hn => (hr X hX hn).2) ht ?_) (Close.of_ev ?_)
  · intro ha
    obtain ⟨l,B,hl,hB,he'⟩ := h (fun i => (m i : ℕ)) A (fun i => (X i).1.a) hm hA ha
    have hb := hs (fun i => (l i : ℕ)) B hl hB
    refine Close.trans (Close.of_ev ?_) (hb.trans (Close.of_ev ?_))
    · filter_upwards [he,he'] with i hi hi'
      rw [hi.1,hi'.1]
    · filter_upwards [he'] with i hi
      rw [hi.2]
  · filter_upwards [he] with i hi
    rw [hi.2]

private theorem nice_pull [Scale] {m q : ℕ → ℕ} {A : ∀ i, Leaf (m i)}
    (h : ∀ i, m i ∣ q i) (ha : Nice 13000 A) : Nice 13000 (fun i => pull (h i) (A i)) := by
  obtain ⟨K,hK,hA⟩ := ha
  exact ⟨K,hK,hA.mono fun i hi => hi.pull (h i)⟩

/-- Both the unprojected and projected grids are unchanged on refining the
residue moduli to their product. -/
private theorem spatial_mixed [Scale] {W : Weights} (hs : SpatialGram W)
    {m l : ℕ → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (l i)]
    {A : ∀ i, Leaf (m i)} {B : ∀ i, Leaf (l i)}
    (hm : Mild (vn m)) (hl : Mild (vn l)) (hA : Nice 13000 A) (hB : Nice 13000 B) :
    Close (fun i => bil (R i) (N i) (W i) (evalGrid (N i) (A i)) (evalGrid (N i) (B i)))
      (fun i => inn (N i) (evalGrid (N i) (proj ((R i)^40000) (A i)))
        (evalGrid (N i) (proj ((R i)^40000) (B i)))) := by
  have ha := nice_pull (q := fun i => m i * l i) (fun _ => Nat.dvd_mul_right _ _) hA
  have hb := nice_pull (q := fun i => m i * l i) (fun _ => Nat.dvd_mul_left _ _) hB
  have hc := hs (fun i => m i * l i) _ _ (by rw [vn_mul]; exact hm.mul hl) ha hb
  simpa only [proj_pull, eval_pull] using hc

private theorem change_carrier {α β : ℝ} {u v : Field2} (h : radial (α-β) u = v) :
    radial α u = radial β v := by
  rw [← h]
  funext x
  dsimp only [radial]
  rw [← mul_assoc, ← e_add, ← add_mul, add_comm β, sub_add_cancel]

/-- Absorb the difference of radial carriers into the first profile.
The common modulation then cancels from both pairings. -/
theorem modelGram [Scale] {W : Weights} (h : RadialLift) (hr : Resonance W)
    (hr' : RadRes) (hs : SpatialGram W) : ModelGram W := by
  intro X Y V Z hX hY hV hZ
  obtain ⟨m,A,hm,hA,he⟩ := hV.unpack
  obtain ⟨l,B,hl,hB,hf⟩ := hZ.unpack
  have ht := hr' (fun i => (m i : ℕ)) (fun i => (l i : ℕ)) _ _
    (fun i => (X i).1.a) (fun i => (Y i).1.a) hm hl hA.proj hB.proj
  refine Close.trans (close_on_major (fun hn => (hr X Y hX hY hn).2.2) ht ?_) (Close.of_ev ?_)
  · intro ha
    obtain ⟨q,C,hq,hC,hg⟩ := h (fun i => (m i : ℕ)) A
      (fun i => (X i).1.a - (Y i).1.a) hm hA ha
    have hc := spatial_mixed hs hq hl hC (hB.mono (by decide))
    refine Close.trans (Close.of_ev ?_) (hc.trans (Close.of_ev ?_))
    · filter_upwards [he,hf,hg] with i hi hj hk
      rw [hi.1,hj.1,change_carrier hk.1,bil_radial]
    · filter_upwards [hg] with i hi
      rw [change_carrier hi.2,inn_radial]
  · filter_upwards [he,hf] with i hi hj
    rw [hi.2,hj.2]

end E773.GM
