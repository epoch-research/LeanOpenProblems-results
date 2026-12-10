import Submission.E773.Ensemble

/-! Horizontal slice packing for finite subsets of the time–circle plane. -/

namespace E773

open scoped Pointwise

theorem timeCard_le_card (X : Finset Plane) : timeCard X ≤ X.card :=
  Finset.card_image_le

/-- If `Y` lies in a strip of `L + 1` integer times, its translates by one
representative of each time of `X` pack into `L + 1` copies of `Y + X`. -/
theorem timeCard_packing_mul (X Y : Finset Plane) (L : ℕ) (a : ℤ)
    (ht : ∀ z ∈ Y, a ≤ z.1 ∧ z.1 ≤ a + L) :
    Y.card * timeCard X ≤ (L + 1) * (Y + X).card := by
  classical
  have hex : ∀ n ∈ X.image Prod.fst, ∃ x : T, (n, x) ∈ X := by
    intro n hn
    obtain ⟨⟨m, x⟩, hx, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨x, hx⟩
  choose! phase hphase using hex
  let pack (p : Plane × ℤ) : ℤ × Plane := (p.1.1, p.1 + (p.2, phase p.2))
  have hinj : Function.Injective pack := by
    rintro ⟨y, m⟩ ⟨z, n⟩ h
    change (y.1, y + (m, phase m)) = (z.1, z + (n, phase n)) at h
    obtain ⟨hyz, hs⟩ := Prod.mk.inj h
    have hsum : y.1 + m = z.1 + n := congrArg Prod.fst hs
    have hmn : m = n := by omega
    subst n
    exact Prod.ext (add_right_cancel hs) rfl
  have hpack : (Y ×ˢ X.image Prod.fst).card ≤
      (Finset.Icc a (a + L) ×ˢ (Y + X)).card := by
    refine Finset.card_le_card_of_injOn pack ?_ hinj.injOn
    intro p hp
    obtain ⟨hy, hn⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (ht _ hy), Finset.add_mem_add hy (hphase _ hn)⟩
  have hlen : (Finset.Icc a (a + L)).card = L + 1 := by
    rw [Int.card_Icc]
    omega
  simpa only [timeCard, Finset.card_product, hlen] using hpack

end E773
