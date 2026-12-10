import Submission.EG.Defs

/-! # Cut estimates for routing

Only neighbors in the original core are charged. In particular the supply
need not have been restricted by `inside`, and the bans need not lie in the core.
-/
namespace EG.Route

private theorem cross_swap (E : Edges) (A B : VSet) : cross E A B = cross E B A := by
  have f (X Y : VSet) : cross E X Y = ∑ x ∈ X, ∑ y ∈ Y, if s(x,y) ∈ E then 1 else 0 := by
    simp [cross, nbr]
  rw [f, Finset.sum_comm, f]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [Sym2.eq_swap (a := x) (b := y)]

private theorem nbr_cut_loss (E U : Edges) (S B X : VSet) (v : ℕ) :
    (nbr E v (S \ X)).card ≤ (nbr (E \ U) v ((S \ B) \ X)).card + (nbr U v S).card + B.card := by
  have hsub : nbr E v (S \ X) ⊆ (nbr (E \ U) v ((S \ B) \ X) ∪ nbr U v S) ∪ B := by
    intro w hw
    obtain ⟨hside, he⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwS, hwX⟩ := Finset.mem_sdiff.mp hside
    by_cases hwB : w ∈ B
    · exact Finset.mem_union_right _ hwB
    apply Finset.mem_union_left
    by_cases hu : s(v,w) ∈ U
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, hu⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hwS, hwB⟩, hwX⟩, Finset.mem_sdiff.mpr ⟨he, hu⟩⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le ..) _))

/-- Simultaneous cut loss under edge and vertex deletion. The degree bound is
required only on `S`. This applies on *both* sides of every surviving cut. -/
theorem expands_delete {E U : Edges} {S B : VSet} {h d : ℝ}
    (he : Expands E S h) (hu : ∀ v ∈ S, ((nbr U v S).card : ℝ) ≤ d) :
    Expands (E \ U) (S \ B) (h - d - B.card) := by
  let R := S \ B
  have hrs : R ⊆ S := Finset.sdiff_subset
  have small (X : VSet) (hx : X ⊆ R) (hle : X.card ≤ (R \ X).card) :
      (h - d - B.card) * X.card ≤ (cross (E \ U) X (R \ X) : ℝ) := by
    have hle' := hle.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff_left X hrs))
    have hcut := he X (hx.trans hrs)
    rw [min_eq_left hle'] at hcut
    have loss : (cross E X (S \ X) : ℝ) ≤ (cross (E \ U) X (R \ X) : ℝ) + X.card * (d + B.card) := by
      unfold cross
      push_cast
      calc
        _ ≤ ∑ v ∈ X, (((nbr (E \ U) v (R \ X)).card : ℝ) + (d + B.card)) := by
          apply Finset.sum_le_sum
          intro v hv
          have ha : ((nbr E v (S \ X)).card : ℝ) ≤ (nbr (E \ U) v (R \ X)).card +
              (nbr U v S).card + B.card := by exact_mod_cast nbr_cut_loss E U S B X v
          linarith [hu v (hrs (hx hv))]
        _ = _ := by simp [Finset.sum_add_distrib, mul_add]
    linarith
  intro X hx
  change X ⊆ R at hx
  change _ * (min X.card (R \ X).card : ℕ) ≤ (cross (E \ U) X (R \ X) : ℝ)
  rcases le_total X.card (R \ X).card with hl | hl
  · rw [min_eq_left hl]; exact small X hx hl
  · have hid : R \ (R \ X) = X := Finset.sdiff_sdiff_eq_self hx
    rw [min_eq_right hl, cross_swap]
    simpa only [hid] using small (R \ X) Finset.sdiff_subset (by rwa [hid])

/-- Restore every temporary vertex ban; only the used supply edges are lost. -/
theorem expands_leftover {E U : Edges} {S : VSet} {h : ℝ} (he : Expands E S h)
    (hu : ∀ v ∈ S, ((nbr U v S).card : ℝ) ≤ h / 4) : Expands (E \ U) S (3*h/4) := by
  have hr := expands_delete (B := ∅) he hu
  simpa only [Finset.sdiff_empty, Finset.card_empty, Nat.cast_zero, sub_zero,
    show (h - h / 4) = 3 * h / 4 by ring] using hr

end EG.Route
