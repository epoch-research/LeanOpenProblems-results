import Submission.PathCount
import Submission.HeavyDRC
import Submission.HeavyPack

/-! # Locating rich endpoint pairs in a large family of paths -/

namespace E571

open Finset

open Classical in
/-- On paths with fixed endpoints and second vertex `w`, dropping the first
vertex gives an injection into the suffixes from `w` to the final endpoint. -/
private theorem card_endpoint_fiber_le_suffix {V : Type*} {i : ℕ}
    (H : Finset (PFrame V (i + 1))) (w : V) (z : V × V) :
    ((H.filter (fun p => p 1 = w)).filter (fun p => (p 0, p (Fin.last (i + 1))) = z)).card ≤
      (fib (H.image (seg 1 i (by omega))) w z.2).card := by
  classical
  apply card_le_card_of_injOn (seg 1 i (by omega))
  · intro p hp
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    obtain ⟨hpH, hw⟩ := mem_filter.mp hp'
    refine mem_filter.mpr ⟨mem_image_of_mem _ hpH, ?_, ?_⟩
    · calc seg 1 i _ p 0 = p 1 := congrArg p (Fin.ext (by simp))
           _ = w := hw
    · calc seg 1 i _ p (Fin.last i) = p (Fin.last (i + 1)) :=
             congrArg p (Fin.ext (by simp [Nat.add_comm]))
           _ = z.2 := congrArg Prod.snd he
  · intro p hp q hq he
    have h0 : p 0 = q 0 := (congrArg Prod.fst (mem_filter.mp hp).2).trans
      (congrArg Prod.fst (mem_filter.mp hq).2).symm
    funext n
    refine Fin.cases h0 (fun t => ?_) n
    have ht : (⟨1 + t.val, by omega⟩ : Fin (i + 1 + 1)) = t.succ :=
      Fin.ext (by simp [Nat.add_comm])
    simpa only [seg, ht] using congrFun he t

open Classical in
/-- If a large family of rich paths has bounded suffix fibers, some vertex has
`s` neighbors that form rich pairs with every vertex in a large common set. -/
theorem locate_rich (s W F : ℕ) : ∃ C D0 : ℕ, ∀ {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D j M : ℕ}, D0 ≤ D → 1 ≤ D → ∀ (_hj : 2 ≤ j),
    (∀ v, G.degree v ≤ D) → ∀ H : Finset (PFrame V j),
    (∀ p ∈ H, IsSP G p ∧ RichPair G j M (p 0) (p (Fin.last j))) →
    (∀ x y, (fib (H.image (seg 1 (j - 1) (by omega))) x y).card ≤ F) →
    Fintype.card V * D^j < H.card * W →
    ∃ (w : V) (X Y : Finset V), s ≤ X.card ∧ (∀ x ∈ X, G.Adj w x) ∧
      D^(j - 1) ≤ C * Y.card ∧ (∀ x ∈ X, ∀ y ∈ Y, RichPair G j M x y) := by
  classical
  obtain ⟨C, D0, hDRC⟩ := heavy_drc s (W * F)
  refine ⟨C, D0, ?_⟩
  intro V _ G _ D j M hD0 hD hj hdeg H hH hF hlarge
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨w, _, hw⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (s := H) (t := univ) (f := fun p => p 1) (w := fun _ => W) (b := D ^ (i + 1))
    (fun _ _ => mem_univ _) (by simpa using hlarge)
  let A := H.filter (fun p => p 1 = w)
  have hmany : D ^ (i + 1) < A.card * W := by simpa [A] using hw
  let N := G.neighborFinset w
  let B := ((univ : Finset (PFrame V (i + 1))).filter
    (fun p => IsSP G p ∧ p 1 = w)).image (fun p => p (Fin.last (i + 1)))
  let R := (N ×ˢ B).filter (fun z => RichPair G (i + 1) M z.1 z.2)
  let ends (p : PFrame V (i + 1)) := (p 0, p (Fin.last (i + 1)))
  have hmap (p) (hp : p ∈ A) : ends p ∈ R := by
    obtain ⟨hpH, hpw⟩ := mem_filter.mp hp
    obtain ⟨hsp, hr⟩ := hH p hpH
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hr⟩
    · apply (G.mem_neighborFinset _ _).mpr
      rw [← hpw]
      exact (hsp.2 0).symm
    · exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hsp, hpw⟩)
  have hcard : A.card ≤ F * R.card := by
    apply card_le_mul_card_image_of_maps_to hmap
    intro z _
    exact (card_endpoint_fiber_le_suffix H w z).trans (hF w z.2)
  have hdense : D ^ (i + 1) ≤ (W * F) * R.card := calc
    _ ≤ A.card * W := hmany.le
    _ ≤ (F * R.card) * W := Nat.mul_le_mul_right W hcard
    _ = _ := by ac_rfl
  obtain ⟨X, Y, hX, hXN, hY, hrect⟩ := hDRC N B (RichPair G (i + 1) M) D (i + 1)
    hD hD0 hj (hdeg w) (card_sp_endpoints_second_le G D hdeg w i) hdense
  exact ⟨w, X, Y, hX, fun x hx => (G.mem_neighborFinset _ _).mp (hXN hx), hY, hrect⟩

end E571
