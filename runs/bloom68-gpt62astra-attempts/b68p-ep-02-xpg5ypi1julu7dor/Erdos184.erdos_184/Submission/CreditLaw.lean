import Submission.RouteBase

/-! Each routing step pays its cost from the rods and tickets it removes. -/

namespace EG

open Finset

private theorem mem_tickets_iff {P : Finset Rod} {slot : Rod → ℕ} {opts : ℕ → Finset ℕ}
    {j b : ℕ} : (j, b) ∈ tickets P slot opts ↔
      ∃ p ∈ P, slot p = j ∧ ∃ x ∈ p.tips, b ∈ opts x := by
  constructor
  · intro h
    obtain ⟨p, hp, ht⟩ := mem_biUnion.mp h
    obtain ⟨b', hb', he⟩ := mem_image.mp ht
    obtain ⟨hs, rfl⟩ := Prod.mk.inj he
    exact ⟨p, hp, hs, mem_biUnion.mp hb'⟩
  · rintro ⟨p, hp, hs, x, hx, hb⟩
    exact mem_biUnion.mpr ⟨p, hp, mem_image.mpr
      ⟨b, mem_biUnion.mpr ⟨x, hx, hb⟩, by rw [hs]⟩⟩

private theorem tickets_mono {P' P : Finset Rod} {slot : Rod → ℕ} {opts' opts : ℕ → Finset ℕ}
    (hP : P' ⊆ P) (hO : ∀ x, opts' x ⊆ opts x) : tickets P' slot opts' ⊆ tickets P slot opts := by
  rintro ⟨j, b⟩ h
  obtain ⟨p, hp, hs, x, hx, hb⟩ := mem_tickets_iff.mp h
  exact mem_tickets_iff.mpr ⟨p, hP hp, hs, x, hx, hO x hb⟩

/-- Each removed rod pays at least `1 / Q.card` in a long closure. -/
private theorem long_rod_mass {Q : Finset Rod} {d : ℕ → ℕ} (hne : Q.Nonempty)
    (hlev : ∀ p ∈ Q, 0 < p.level d ∧ p.level d ≤ 8 * Q.card) :
    (1 : ℝ) ≤ ∑ p ∈ Q, 8 / (p.level d : ℝ) := by
  have hc : 0 < (Q.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  calc
    (1 : ℝ) = ∑ _p ∈ Q, 1 / (Q.card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, ← div_eq_mul_one_div, div_self hc.ne']
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hl, hu⟩ := hlev p hp
      rw [div_le_div_iff₀ hc (by exact_mod_cast hl), one_mul]
      exact_mod_cast hu

/-- At a stall, the tickets for the certified choices at this slot pay at least three. -/
private theorem stall_ticket_mass {S : Finset ℕ} {d : ℕ → ℕ} {x j : ℕ}
    (hpos : 0 < d x) (hsize : d x ≤ 4 * S.card) (hsame : ∀ b ∈ S, d b = d x) :
    (3 : ℝ) ≤ ∑ e ∈ S.image (fun b => (j, b)), 12 / (d e.2 : ℝ) := by
  have hinj : Set.InjOn (fun b => (j, b)) (S : Set ℕ) := fun _ _ _ _ h => (Prod.mk.inj h).2
  rw [sum_image hinj]
  calc
    (3 : ℝ) ≤ (S.card : ℝ) * (12 / (d x : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast hpos)]
      have h : (d x : ℝ) ≤ 4 * (S.card : ℝ) := by exact_mod_cast hsize
      linarith only [h]
    _ = ∑ _b ∈ S, 12 / (d x : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ = _ := sum_congr rfl fun b hb => by simp [hsame b hb]

theorem credit_law : CreditLaw := by
  intro P slot d opts j s bounded same
  let r (p : Rod) : ℝ := 8 / (p.level d : ℝ)
  let w (e : ℕ × ℕ) : ℝ := 12 / (d e.2 : ℝ)
  let T := tickets P slot opts
  let U := tickets (P \ s.Q) slot (fun x => opts x \ s.spend x)
  have hw (e : ℕ × ℕ) : 0 ≤ w e := by dsimp only [w]; positivity
  have hbat {p : Rod} (hp : p ∈ s.Q) : p ∈ P ∧ slot p = j := mem_filter.mp (s.sub hp)
  have hQP : s.Q ⊆ P := fun _ hp => (hbat hp).1
  have hlev {p : Rod} (hp : p ∈ s.Q) : 0 < p.level d ∧ 6 * p.level d ≤ j := by
    obtain ⟨hpP, hs⟩ := hbat hp
    obtain ⟨lo, hi⟩ := bounded p hpP
    exact ⟨by omega, hs ▸ lo⟩
  have hUT : U ⊆ T := tickets_mono sdiff_subset (fun _ => sdiff_subset)
  change (s.k : ℝ) + ((∑ p ∈ P \ s.Q, r p) + ∑ e ∈ U, w e) ≤ (∑ p ∈ P, r p) + ∑ e ∈ T, w e
  suffices pay : (s.k : ℝ) ≤ (∑ p ∈ s.Q, r p) + ∑ e ∈ T \ U, w e by
    linarith only [pay, sum_sdiff (f := r) hQP, sum_sdiff (f := w) hUT]
  rcases s.charge with ⟨hk, hj⟩ | ⟨hk, x, ⟨p, hp, hx⟩, S, hS, hsize, hfree⟩
  · have low : (1 : ℝ) ≤ ∑ p ∈ s.Q, r p := by
      apply long_rod_mass s.nonempty
      intro p hp
      obtain ⟨hpos, hlo⟩ := hlev hp
      exact ⟨hpos, by omega⟩
    rw [hk, Nat.cast_one]
    exact low.trans (le_add_of_nonneg_right (sum_nonneg fun e _ => hw e))
  · have hpos : 0 < d x := by
      apply lt_of_lt_of_le (hlev hp).1
      simp only [Rod.tips, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact min_le_left ..
      · exact min_le_right ..
    let L := S.image (fun b => (j, b))
    -- A witness for a surviving (j,b) would be in this batch, outside Q,
    -- contradicting the charge certificate's disjointness at its tip.
    have freed : L ⊆ T \ U := by
      intro e he
      obtain ⟨b, hb, rfl⟩ := mem_image.mp he
      refine mem_sdiff.mpr ⟨mem_tickets_iff.mpr ⟨p, hQP hp, (hbat hp).2, x, hx, hS hb⟩, ?_⟩
      intro hu
      obtain ⟨q, hq, hs, z, hz, hbz⟩ := mem_tickets_iff.mp hu
      obtain ⟨hqP, hqQ⟩ := mem_sdiff.mp hq
      have hqb : q ∈ batch P slot j \ s.Q := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hqP, hs⟩, hqQ⟩
      exact disjoint_left.mp (hfree q hqb z hz) hb (mem_sdiff.mp hbz).1
    calc
      (s.k : ℝ) ≤ 3 := by exact_mod_cast hk
      _ ≤ ∑ e ∈ L, w e := stall_ticket_mass hpos hsize (fun b hb => same p (hQP hp) x hx b (hS hb))
      _ ≤ ∑ e ∈ T \ U, w e := sum_le_sum_of_subset_of_nonneg freed (fun e _ _ => hw e)
      _ ≤ _ := le_add_of_nonneg_left (sum_nonneg fun p _ => by dsimp only [r]; positivity)

end EG
