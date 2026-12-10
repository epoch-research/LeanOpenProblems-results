import Submission.Geometry.RepeatedChart
import Submission.Tables.Wheel

/-! # An alternating rim cannot repeat its internal pair

Rotate to start at the marked slot, then choose a single turn preserving
the word and regular on all three hexagons. The shadows constrain the
lists at the ends of transverse bars. On the triangle edges themselves
we use only properness of the finite labeling given by `Cover.read`.
-/

namespace Erdos508.Geometry
open Filter Topology RepeatedChart

/-- Preserve the marked word while making both auxiliary hexagons regular. -/
private theorem fresh_turn {C : Cover} {x : ℂ} {u : Circle} (hu : C.good x u) :
    ∃ t : Circle, C.word x t = C.word x u ∧ C.good x t ∧ C.good x (t * moser) ∧
      C.good x (t * root) := by
  have reg (v : Circle) : ∀ᶠ t : Circle in residual Circle, C.good x (t * v) := by
    apply Filter.eventually_all.mpr; intro k
    simpa only [Circle.coe_mul, mul_assoc] using C.eventually_regular x ((v : ℂ) * (hex k : ℂ))
  have base : ∀ᶠ t in residual Circle, C.good x t := Filter.eventually_all.mpr
    (fun k => C.eventually_regular x (hex k))
  have same (k : Fin 6) : ∀ᶠ t in 𝓝 u, C.word x t k = C.word x u k :=
    (C.regularAt_turn_iff x (hex k) u).mp (hu k)
  obtain ⟨t, ⟨ht, hm, hr⟩, hw⟩ := ((frequently_of_residual u (base.and ((reg moser).and (reg root)))).and_eventually
    (Filter.eventually_all.mpr same)).exists
  exact ⟨t, funext hw, ht, hm, hr⟩

/-- An alternating bit is specified by its value at zero. -/
private theorem phase {e : Fin 5} {W : Tables.Word} (h : Tables.Alternates e W) (k : Fin 6) :
    e ∈ W k ↔ (k.val % 2 = 0 ↔ e ∈ W 0) := by
  have h₁ : e ∈ W 1 ↔ e ∉ W 0 := h 0
  have h₂ : e ∈ W 2 ↔ e ∉ W 1 := h 1
  have h₃ : e ∈ W 3 ↔ e ∉ W 2 := h 2
  have h₄ : e ∈ W 4 ↔ e ∉ W 3 := h 3
  have h₅ : e ∈ W 5 ↔ e ∉ W 4 := h 4
  fin_cases k <;> norm_num <;> tauto

/-- Three distinct names outside a pair exhaust its complement in `Fin 5`. -/
private theorem triangle_hits {S : Mask} (hs : S.card = 2) {e : Fin 5} (he : e ∉ S)
    {f : Fin 3 → Fin 5} (hf : Function.Injective f) (hout : ∀ j, f j ∉ S) : ∃ j, f j = e := by
  have sub : Finset.univ.image f ⊆ Sᶜ := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_compl.mpr (hout j)
  have eq : Finset.univ.image f = Sᶜ := Finset.eq_of_subset_of_card_le sub (by
    simp [Finset.card_compl, hs, Finset.card_image_of_injective _ hf])
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (show e ∈ Finset.univ.image f by rw [eq]; exact Finset.mem_compl.mpr he)
  exact ⟨j, hj⟩

private theorem impossible_pose {C : Cover} (hs : C.Shadows) {x : ℂ} {e : Fin 5} {S : Mask}
    (hcard : S.card = 2) (he : e ∉ S) {t : Circle}
    (ht : C.good x t) (hm : C.good x (t * moser)) (hr : C.good x (t * root))
    (evenA : ∀ k : Fin 6, k.val % 2 = 0 → C.word x t k = S)
    (altB : Tables.Alternates e (C.word x (t * moser)))
    (altH : Tables.Alternates e (C.word x (t * root))) : False := by
  -- The H phase chooses the sign, so that the H source at every Z contains e.
  obtain ⟨b, inH⟩ : ∃ b : Bool, ∀ j : Fin 3, e ∈ C.word x (t * root) (evenSlot j + hstep b) := by
    by_cases hh : e ∈ C.word x (t * root) 0
    · exact ⟨true, fun j => (phase altH _).mpr (iff_of_true
        ((show ∀ j, (evenSlot j + hstep true).val % 2 = 0 by decide) j) hh)⟩
    · exact ⟨false, fun j => (phase altH _).mpr (iff_of_false
        ((show ∀ j, (evenSlot j + hstep false).val % 2 ≠ 0 by decide) j) hh)⟩
  let p (v : Fin 3 × Fin 3) := place x t (vertex b v.1 v.2)
  obtain ⟨c, hc, proper⟩ := C.read p
  have col : Function.Injective (fun j : Fin 3 => c (j,0)) := by
    intro i j hij; by_contra hne
    exact proper (i,0) (j,0) (column_unit x t b i j hne) hij
  have row (j : Fin 3) : Function.Injective (fun k : Fin 3 => c (j,k)) := by
    intro k l hkl; by_contra hne
    exact proper (j,k) (j,l) (row_unit x t b j k l hne) hkl
  -- Both lists at the two summands are excluded at the sum.
  have qsrc (j : Fin 3) := exclusions hs false (evenSlot j) (evenSlot j + 3) ht hm (hc (j,0))
  have ysrc (j : Fin 3) := exclusions hs false (evenSlot j) (evenSlot j + step b) ht hm (hc (j,1))
  have zsrc (j : Fin 3) := exclusions hs true (evenSlot j + step b) (evenSlot j + hstep b) ht hr (hc (j,2))
  have ev (j : Fin 3) : (evenSlot j).val % 2 = 0 := (show ∀ j, (evenSlot j).val % 2 = 0 by decide) j
  have ev' (j : Fin 3) : (evenSlot j + step b).val % 2 = 0 :=
    (show ∀ b j, (evenSlot j + step b).val % 2 = 0 by decide) b j
  have outS (j k : Fin 3) : c (j,k) ∉ S := by
    fin_cases k
    · rw [← evenA _ (ev j)]; exact (qsrc j).1
    · rw [← evenA _ (ev j)]; exact (ysrc j).1
    · rw [← evenA _ (ev' j)]; exact (zsrc j).1
  -- The Q triangle must use e. Thus the B phase cannot contain e at odd slots.
  have hB : e ∈ C.word x (t * moser) 0 := by
    by_contra h
    obtain ⟨j, hj⟩ := triangle_hits hcard he col (fun j => outS j 0)
    have odd := (show ∀ j, (evenSlot j + 3).val % 2 ≠ 0 by decide) j
    exact (qsrc j).2 (hj.symm ▸ (phase altB _).mpr (iff_of_false odd h))
  -- In each local triangle Y and Z avoid e, so Q must be e.
  have allQ (j : Fin 3) : c (j,0) = e := by
    obtain ⟨k, hk⟩ := triangle_hits hcard he (row j) (outS j)
    fin_cases k
    · exact hk
    · exact ((ysrc j).2 (hk.symm ▸ (phase altB _).mpr (iff_of_true (ev' j) hB))).elim
    · exact ((zsrc j).2 (hk.symm ▸ inH j)).elim
  exact (by decide : (0 : Fin 3) ≠ 1) (col ((allQ 0).trans (allQ 1).symm))

/-- If every regular word alternates membership of `e`, none can have the
same pair on the three slots missing `e`. No assumption on `L x` is needed. -/
theorem Cover.not_repeated_of_occurs (C : Cover) (hs : C.Shadows) (x : ℂ) (e : Fin 5)
    (hAlt : ∀ W, C.Occurs x W → Tables.Alternates e W) :
    ∀ W, C.Occurs x W → ¬Tables.Repeated e W := by
  intro W hw hrep
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨k, he, hcard, h₂, h₄, _⟩ := hrep
  have marked : C.good x (u * hex k) := by
    intro i; simpa only [hex_add, Circle.coe_mul, mul_assoc] using hu (k+i)
  have shift (i : Fin 6) : C.word x (u * hex k) i = C.word x u (k+i) := by
    simp only [Cover.word, hex_add, Circle.coe_mul, mul_assoc]
  obtain ⟨t, htW, ht, hm, hr⟩ := fresh_turn marked
  apply impossible_pose hs hcard he ht hm hr ?_ (hAlt _ ⟨_, hm, rfl⟩) (hAlt _ ⟨_, hr, rfl⟩)
  intro i hi
  rw [htW, shift]
  rcases (show ∀ i : Fin 6, i.val % 2 = 0 → i = 0 ∨ i = 2 ∨ i = 4 by decide) i hi with h | h | h
  · simp [h]
  · exact h ▸ h₂
  · exact h ▸ h₄

end Erdos508.Geometry
