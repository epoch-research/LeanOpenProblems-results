import Submission.Lift
/-! # Distance energy via clean pairs in the projective lift -/
noncomputable section
namespace Erdos1083.Dist
open Inc Module Finset
open scoped EuclideanGeometry
variable {d : ℕ}

/-- Cauchy–Schwarz on the fibers of `f`, counting ordered collisions. -/
private lemma collision_bound {α β : Type} [DecidableEq β] (t : Finset α) (f : α → β)
    (r : Finset β) (hr : ∀ x ∈ t, f x ∈ r) :
    count t ^ 2 ≤ count r * count ((t ×ˢ t).filter fun p => f p.1 = f p.2) := by
  let E := (t ×ˢ t).filter fun p => f p.1 = f p.2
  have hE : ∀ p ∈ E, f p.1 ∈ r := fun p h => hr p.1 (mem_product.mp (mem_filter.mp h).1).1
  calc
    count t ^ 2 = (∑ b ∈ r, count (t.filter fun x => f x = b)) ^ 2 := by
      rw [cnt_fiber t f r hr]
    _ ≤ count r * ∑ b ∈ r, count (t.filter fun x => f x = b) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ = count r * count E := by
      rw [cnt_fiber E (fun p => f p.1) r hE]
      congr 1
      refine sum_congr rfl fun b _ => ?_
      rw [sq, ← cnt_product]
      congr 1
      ext p
      simp only [E, mem_product, mem_filter]
      grind

lemma energy (s : Finset (ℝ^d)) (L : ℝ)
    (hinj : Function.Injective (mark (d := d)))
    (hp : ∀ p q : Pt d, Perp (form d) (mark p) (mark q) ↔ dist p.1 q.1 = dist p.2 q.2)
    (hm : ∀ M : P (IX d), MaxIso (form d) d M → pop (family s) M ≤ 10 * L^(d-1)) :
    (count s)^4 ≤ ((distinctDistances s : ℝ)+1) *
      count (clean (form d) d d d L (family s) (family s)) := by
  let r := insert (0 : ℝ) (distanceSet s)
  let f : Pt d → ℝ := fun p => dist p.1 p.2
  have hr : ∀ x ∈ s ×ˢ s, f x ∈ r := by
    rintro ⟨p, q⟩ hx
    rcases eq_or_ne p q with rfl | hne
    · exact mem_insert.mpr (.inl (dist_self p))
    · obtain ⟨ha, hb⟩ := mem_product.mp hx
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨(p, q), mem_offDiag.mpr ⟨ha, hb, hne⟩, rfl⟩))
  have hc : count r ≤ (distinctDistances s : ℝ) + 1 := by
    unfold count r distinctDistances
    exact_mod_cast card_insert_le 0 (distanceSet s)
  calc
    (count s)^4 = count (s ×ˢ s)^2 := by rw [cnt_product]; ring
    _ ≤ count r * count (((s ×ˢ s) ×ˢ (s ×ˢ s)).filter fun p => f p.1 = f p.2) :=
      collision_bound _ f r hr
    _ ≤ _ := by
      refine mul_le_mul hc ?_ (cnt0 _) (by positivity)
      -- An equal-distance quadruple ((p,q),(u,v)) gives the marks of (p,u) and (q,v).
      refine Nat.cast_le.mpr (card_le_card_of_injOn (fun x : Pt d × Pt d =>
        (mark (x.1.1, x.2.1), mark (x.1.2, x.2.2))) ?_ ?_)
      · rintro ⟨⟨p, q⟩, u, v⟩ hx
        simp only [mem_coe, mem_filter, mem_product] at hx
        obtain ⟨⟨⟨ha, hb⟩, hu, hv⟩, he⟩ := hx
        exact mem_clean.mpr ⟨mem_image_of_mem mark (mem_product.mpr ⟨ha, hu⟩),
          mem_image_of_mem mark (mem_product.mpr ⟨hb, hv⟩), (hp (p, u) (q, v)).mpr he,
          fun M hM _ _ h => not_lt_of_ge (hm M hM) h.1⟩
      · rintro ⟨⟨p, q⟩, u, v⟩ _ ⟨⟨p', q'⟩, u', v'⟩ _ he
        simp only [Prod.mk.injEq, hinj.eq_iff] at he
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
        rfl

end Erdos1083.Dist
