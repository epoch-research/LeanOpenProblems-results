import Submission.PathCapCore

/-! # Fixing the suffix beyond the active label

Delete exceptional anchored *observations* after cleaning, not vertices from
the clean family used for future moves. Count distinct active labels, not
observations of these labels with different prefixes.
-/
namespace E571.PathCap
open SimpleGraph Finset
noncomputable section
variable {n j d K L : ℕ} {H : Host n}

open scoped Classical in
theorem select_suffix (hn : 0 < n) (hd : 0 < d) (reg : H.Regular d K)
    (S : Finset (Path H j)) (dense : n*d^j ≤ 4*L*#S) {a : ℕ} (ha : a+1 ≤ j)
    (E : Finset (Fin n)) (small : scale K L j * #E ≤ n) :
    ∃ p ∈ S, p.pt (a+1) ∉ E ∧ ∃ Y : Finset (Fin n), d ≤ scale K L j * #Y ∧
      ∀ y ∈ Y, ∃ q ∈ S, q.pt a = y ∧ ∀ i, a+1 ≤ i → i ≤ j → q.pt i = p.pt i := by
  classical
  let D := (K+1)*d
  have deg (x) : H.G.degree x ≤ D := (reg x).2.trans (by dsimp [D]; gcongr; omega)
  let bad := S.filter (fun p => p.pt (a+1) ∈ E)
  let T := S \ bad
  have sub : T ⊆ S := sdiff_subset
  have good {p} (hp : p ∈ T) : p.pt (a+1) ∉ E := fun he => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨sub hp,he⟩)
  have count := card_with_pin_in deg bad ha E (fun _ hp => (mem_filter.mp hp).2)
  have scale8 {t : ℕ} (ht : t ≤ j) : 8*L*(K+1)^t ≤ scale K L j :=
    (show 8*L*(K+1)^t ≤ 32*L*(K+1)^t by gcongr; decide).trans (le_scale ht)
  have budget : 8*L*#bad ≤ n*d^j := calc
    8*L*#bad ≤ 8*L*(#E*D^j) := Nat.mul_le_mul_left _ count
    _ = (8*L*(K+1)^j * #E) * d^j := by dsimp [D]; rw [mul_pow]; ring
    _ ≤ n*d^j := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (scale8 le_rfl)).trans small)
  have total : #T + #bad = #S := card_sdiff_add_card_eq_card (filter_subset ..)
  have dense' : n*d^j ≤ 8*L*#T := by rw [← total] at dense; nlinarith only [dense,budget]
  have pos : 0 < n*d^j := by positivity
  have ne : T.Nonempty := card_pos.mp (by
    by_contra! h
    have hz : #T = 0 := by omega
    rw [hz,Nat.mul_zero] at dense'; omega)
  let k := j-(a+1)
  have hlen : a+1+k = j := by dsimp [k]; omega
  let key := Path.window (H := H) (a+1) k hlen.le
  let keys := T.image key
  let part := fiber T key
  obtain ⟨f,hf,maximal⟩ := exists_max_image keys (fun f => #(part f)) (ne.image _)
  obtain ⟨p,hp,he⟩ := mem_image.mp hf
  let Y := (part f).image (·.pt a)
  have same {q q' : Path H j} (hq : q ∈ part f) (hq' : q' ∈ part f) :
      ∀ i, a+1 ≤ i → i ≤ j → q.pt i = q'.pt i := by
    have eqn := (mem_fiber.mp hq).2.trans (mem_fiber.mp hq').2.symm
    simpa only [hlen] using (Path.window_eq_iff hlen.le).mp eqn
  have before : #(part f) ≤ #Y*D^a := by
    apply card_le_fibers (part f) (·.pt a) Y (fun _ h => mem_image_of_mem _ h)
    intro y _
    have h := card_fixed_interval deg (fiber (part f) (·.pt a) y) (a := a) (b := j) (by omega) le_rfl (by
      intro q hq q' hq' i hi hi'
      obtain ⟨hq₁,hq₂⟩ := mem_fiber.mp hq; obtain ⟨hq₁',hq₂'⟩ := mem_fiber.mp hq'
      by_cases e : i = a
      · simpa only [e] using hq₂.trans hq₂'.symm
      · exact same hq₁ hq₁' i (by omega) hi')
    simpa using h
  have tally := (card_le_fibers T key keys (fun _ h => mem_image_of_mem _ h) maximal).trans
    (Nat.mul_le_mul (card_paths deg keys) before)
  refine ⟨p,sub hp,good hp,Y,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left (c := n*d^(j-1)) _ (by positivity)
    calc
      n*d^(j-1)*d = n*d^j := by rw [Nat.mul_assoc,← pow_succ,show j-1+1 = j by omega]
      _ ≤ 8*L*#T := dense'
      _ ≤ 8*L*((n*D^k)*(#Y*D^a)) := Nat.mul_le_mul_left _ tally
      _ = n*d^(j-1)*(8*L*(K+1)^(j-1)*#Y) := by
        rw [show (n*D^k)*(#Y*D^a) = n*#Y*(D^k*D^a) by ring,← pow_add,show k+a=j-1 by omega]
        dsimp [D]; rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (scale8 (Nat.sub_le ..)))
  · intro y hy; obtain ⟨q,hq,hy'⟩ := mem_image.mp hy
    exact ⟨q,sub (mem_fiber.mp hq).1,hy',same hq (mem_fiber.mpr ⟨hp,he⟩)⟩

end
end E571.PathCap
