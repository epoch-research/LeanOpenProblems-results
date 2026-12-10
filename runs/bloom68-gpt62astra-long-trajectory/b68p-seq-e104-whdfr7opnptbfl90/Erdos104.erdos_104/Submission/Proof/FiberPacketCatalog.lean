import Submission.Proof.FiberPacketCount
import Submission.Proof.FiberPacketFormat

/-! # One physical catalog over a finite input list
Take the union before a child, its tuple of cardinalities, its incidence
pattern, its labeling, and its physical frame are chosen. In particular
the members of this catalog are plane points, not names local to a child. -/
namespace Audit104.FiberPacket
noncomputable section
open Finset
open scoped Classical

def catalogPrice (n t : ℕ) := formatPrice n * ((price n * (t+1)^n) * (3*n+n^2))

/-- Put ALL readings of all good frames of one format in a list, including
both the sites and the pins. No density conclusion is used on a bad format. -/
private theorem format_pool {n t : ℕ} {d : ℝ} (hd : 0 < d) (large : cutoff d ≤ n)
    (c : Role) (L : Finset ℂ) (hL : L.card ≤ t) (k : Format n) :
    ∃ Z : Finset ℂ, Z.card ≤ (price n*(t+1)^n)*(3*n+n^2) ∧ (k.2.MinOff c (d*n) →
      ∀ w ∈ k.2.overList c L, ∀ l, w l ∈ Z) := by
  by_cases deg : k.2.MinOff c (d*n)
  · have width := width_of_size k.1
    obtain ⟨fin,cap⟩ := k.2.list_count hd large width c deg L
    let S := fin.toFinset
    have hs : S.card ≤ price n*(t+1)^n := calc
      _ = _ := (Set.ncard_eq_toFinset_card _ fin).symm
      _ ≤ _ := cap
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (hL.trans (Nat.le_succ _)) _).trans
        (Nat.pow_le_pow_right (by omega) (width c)))
    let pool (w : Frame (Vert k.1) (Edge k.1)) := univ.image w
    refine ⟨S.biUnion pool,?_,fun _ w hw l ↦ mem_biUnion.mpr ⟨w,fin.mem_toFinset.mpr hw,mem_image_of_mem _ (mem_univ l)⟩⟩
    apply (card_biUnion_le_card_mul S pool _ ?_).trans (Nat.mul_le_mul_right _ hs)
    exact fun w _ ↦ card_image_le.trans (by simpa only [card_univ] using k.2.labels_le width)
  · exact ⟨∅,Nat.zero_le _,fun h ↦ (deg h).elim⟩

/-- The same plane catalog works for **all** proper templates/drawings on
this fixed-role list, regardless of their abstract label types. Its price
does not depend on the points in the list, the density, or a parent size. -/
theorem point_catalog {n t : ℕ} {d : ℝ} (hd : 0 < d) (large : cutoff d ≤ n)
    (c : Role) (L : Finset ℂ) (hL : L.card ≤ t) : ∃ Z : Finset ℂ, Z.card ≤ catalogPrice n t ∧
    ∀ {V : Role → Type} {E : Type} [∀ r, Fintype (V r)] [Fintype E] (T : Template V E),
      Template.Width (V := V) n → T.MinOff c (d*n) → ∀ w ∈ T.overList c L, ∀ l, w l ∈ Z := by
  choose pool size cover using format_pool hd large c L hL
  refine ⟨univ.biUnion pool,(card_biUnion_le_card_mul _ _ _ (fun k _ ↦ size k)).trans ?_,?_⟩
  · rw [card_univ]; exact Nat.mul_le_mul_right _ (formats_le n)
  intro V E _ _ T width deg w hw l
  obtain ⟨s,⟨v⟩,⟨f⟩⟩ := exists_size T width
  let k : Format n := ⟨s,T.relabel v f⟩
  have mem : transfer v f w ∈ k.2.overList c L := ⟨T.transfer_proper v f hw.1,fun u ↦ hw.2 ((v c).symm u)⟩
  have h := cover k (T.relabel_minOff v f deg) _ mem (labelEquiv v f l)
  exact mem_biUnion.mpr ⟨k,mem_univ _,by simpa [transfer] using h⟩

end
end Audit104.FiberPacket
