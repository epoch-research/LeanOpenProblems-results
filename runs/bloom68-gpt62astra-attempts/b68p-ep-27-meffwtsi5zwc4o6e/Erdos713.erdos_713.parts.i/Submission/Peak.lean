import Submission.PeakLoad
import Submission.PeakPadding

/-! # Peak subsequence for the capacity gate

An embedding into the binary blowup would realize all incidences of `row`, with
seven distinct point labels and distinct diagonal joins. This contradicts
`binary_nonFano`. The degree sum then gives the asserted lower bound. -/

namespace E713
open Gate Finset Filter SimpleGraph
namespace Peak
noncomputable section
variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

/-- Pick seven distinct points without assuming that the main-test centres themselves
are distinct: replace the undetermined points using fresh abscissas on their sole line. -/
theorem distinct_points (e : Placement k F) (hk : 100 ≤ k) (hF : 14 ≤ Fintype.card F) :
    ∃ P : Fin 7 ↪ F × F, ∀ p l, l ∈ row p → BinaryInc (P p) (label e l) := by
  classical
  choose pt hpt using main_concurrent e (by omega : 0 < k)
  let avoid := univ.image fun p => (pt p).1
  have hsize : avoid.card ≤ 7 := by
    simpa only [card_univ,Fintype.card_fin] using (card_image_le (s := univ) (f := fun p => (pt p).1))
  have henough : Fintype.card (Fin 7) ≤ avoidᶜ.card := by
    rw [Fintype.card_fin,card_compl]; omega
  obtain ⟨fresh, hf⟩ := Function.Embedding.exists_of_card_le_finset henough
  have hfresh (p q : Fin 7) : fresh p ≠ (pt q).1 := by
    have hd : fresh p ∈ avoidᶜ := hf ⟨p,rfl⟩
    exact fun h => (mem_compl.mp hd) (h ▸ mem_image_of_mem _ (mem_univ q))
  choose l₀ hl₀ using row_nonempty
  let other (p : Fin 7) : F × F :=
    (fresh p, fresh p * (label e (l₀ p)).1 - (label e (l₀ p)).2)
  let P (p : Fin 7) := if Determined (label e) p then pt p else other p
  have hinj : Function.Injective P := by
    intro p q he
    dsimp only [P] at he
    split_ifs at he with hp hq hq
    · by_contra hne
      exact determined_ne e hk hne hp hq (hpt p) (hpt q) he
    · exact False.elim (hfresh q p (congrArg Prod.fst he).symm)
    · exact False.elim (hfresh p q (congrArg Prod.fst he))
    · exact fresh.injective (congrArg Prod.fst he)
  refine ⟨⟨P,hinj⟩, ?_⟩
  intro p l hl
  change BinaryInc (P p) _
  dsimp only [P]
  split_ifs with hp
  · exact hpt p l hl
  · have he : label e l = label e (l₀ p) := by
      by_contra hn
      exact hp ⟨l,hl,l₀ p,hl₀ p,hn⟩
    rw [he]
    exact sub_add_cancel _ _

/-- An arbitrary ordinary copy (not necessarily induced) is already impossible. -/
theorem blow_free [CharP F 2] (hk : 100 ≤ k) (hF : 14 ≤ Fintype.card F) :
    (graph k).Free (blow (binaryPolarity F) (r k)) := by
  rintro ⟨e⟩
  obtain ⟨P,h⟩ := distinct_points e hk hF
  have hpts : [P 0, P 1, P 2, P 3, P 4, P 5, P 6].Nodup :=
    List.Nodup.map P.injective (l := [0,1,2,3,4,5,6]) (by decide)
  refine binary_nonFano hpts (pad_labels_ne e (by omega))
    ⟨h 0 0 ?_, h 1 0 ?_, h 4 0 ?_⟩ ⟨h 2 1 ?_, h 3 1 ?_, h 4 1 ?_⟩
    ⟨h 0 2 ?_, h 2 2 ?_, h 5 2 ?_⟩ ⟨h 1 3 ?_, h 3 3 ?_, h 5 3 ?_⟩
    ⟨h 0 4 ?_, h 3 4 ?_, h 6 4 ?_⟩ ⟨h 1 5 ?_, h 2 5 ?_, h 6 5 ?_⟩
    ⟨h 4 6 ?_, h 5 6 ?_⟩ ⟨h 5 7 ?_, h 6 7 ?_⟩ <;> decide

end
end Peak

/-- Explicit finite threshold version of the peak bound. -/
theorem peak_bound {k j : ℕ} (hk : 100 ≤ k) (hj : 4 ≤ j) :
    r k * 4 ^ j * (2 ^ j - 1) * r k ≤ 2 * extremalNumber (r k * 4 ^ j) (graph k) := by
  let F := GaloisField 2 j
  let _ := Fintype.ofFinite F
  have hj0 : j ≠ 0 := by omega
  have hF : 14 ≤ Fintype.card F := calc
    14 ≤ 2 ^ 4 := by decide
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    _ = Fintype.card F := by rw [← Nat.card_eq_fintype_card]; exact (GaloisField.card 2 j hj0).symm
  exact Peak.peak_of_free hj0 (Peak.blow_free hk hF)

/-- For sufficiently large fixed `k`, the peak estimate holds at all sufficiently
large powers `4^j`. In fact the threshold for `j` is uniform. -/
theorem peak : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
    r k * 4 ^ j * (2 ^ j - 1) * r k ≤ 2 * extremalNumber (r k * 4 ^ j) (graph k) :=
  ⟨100, fun _ hk => ⟨4, fun _ hj => peak_bound hk hj⟩⟩

theorem peak_eventually : ∀ᶠ k : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
    r k * 4 ^ j * (2 ^ j - 1) * r k ≤ 2 * extremalNumber (r k * 4 ^ j) (graph k) :=
  eventually_atTop.mpr ⟨100, fun _ hk => eventually_atTop.mpr ⟨4, fun _ hj => peak_bound hk hj⟩⟩

end E713
