import Submission.BankDefs
import Submission.Rings
import Submission.Spokes
import Submission.BankCloseSide

/-! # Closing the edges outside two routing banks

`EG184.bank_close` leaves a remainder supported on the union of the banks.
It charges at most `2n` cycles and at most `4n` unused spokes as single edges.
-/

open SimpleGraph Finset

namespace EG184

variable {V Z : Type*} {G : SimpleGraph V} {z : V → Z} {B : Bool → Finset V}

namespace BankClose

/-- Split the unreserved edges outside the bank union. The true side takes those
touching the false bank; the false side gets all others, including outside–outside edges. -/
private theorem split [DecidableEq V] (J : SimpleGraph V) (hd : Disjoint (B false) (B true))
    (hout : ∀ ⦃x y⦄, J.Adj x y → x ∈ B false ∪ B true → y ∉ B false ∪ B true) :
    ∃ H : Bool → SimpleGraph V, H false ⊔ H true = J ∧
      (Pairwise fun i j => Disjoint (H i) (H j)) ∧
      ∀ i ⦃x y⦄, (H i).Adj x y → x ∉ B i ∧ y ∉ B i := by
  let K := touch J (B false)
  have hK : K ≤ J := fun _ _ h => h.1
  refine ⟨fun i => cond i K (J \ K), sdiff_sup_cancel hK,
    pairwise_disjoint_on_bool.mpr disjoint_sdiff_self_right, ?_⟩
  intro i x y h
  cases i with
  | false => exact ⟨fun hx => h.2 ⟨h.1, .inl hx⟩, fun hy => h.2 ⟨h.1, .inr hy⟩⟩
  | true =>
    obtain ⟨hxy, hx | hy⟩ := h
    · exact ⟨Finset.disjoint_left.mp hd hx,
        fun hy => hout hxy (mem_union_left _ hx) (mem_union_right _ hy)⟩
    · exact ⟨fun hx => hout hxy (mem_union_right _ hx) (mem_union_left _ hy),
        Finset.disjoint_left.mp hd hy⟩

end BankClose

open BankClose

variable [Fintype V]

/-- Two disjoint routing banks and a spoke reservation suffice, even if `n` is
only an upper bound on the order. No size or density assumption is needed here. -/
theorem bank_close_of_card_le {n : ℕ} (hV : Fintype.card V ≤ n)
    (hz : ∀ ⦃x y⦄, G.Adj x y → z x = z y) (hd : Disjoint (B false) (B true))
    (routes : ∀ i, RoutesBank G z n (B i)) (S : Spokes G n B) :
    ∃ R ≤ G, R.support ⊆ (B false : Set V) ∪ B true ∧ Fits (G \ R) (6 * (n : ℝ)) := by
  classical
  let U := B false ∪ B true
  let J := G \ (S.graph ⊔ inside G U)
  have hpart (i) : B i ⊆ U := by
    cases i
    exacts [subset_union_left, subset_union_right]
  have hB : Pairwise fun i j => Disjoint (B i) (B j) := by
    rintro (_ | _) (_ | _) hn <;> first | exact (hn rfl).elim | exact hd | exact hd.symm
  have hout ⦃x y⦄ (hxy : J.Adj x y) (hx : x ∈ U) : y ∉ U :=
    fun hy => hxy.2 (.inr ⟨hxy.1, hx, hy⟩)
  obtain ⟨H, hsplit, hHD, hmiss⟩ := BankClose.split J hd hout
  have hHJ (i) : H i ≤ J := by
    rw [← hsplit]
    cases i
    exacts [le_sup_left, le_sup_right]
  have hHG (i) : H i ≤ G := (hHJ i).trans (show J ≤ G from sdiff_le)
  have hpool (i) : pool S i ≤ S.graph ⊔ inside G U := sup_le_sup (sideSpokes_le S i) (inside_mono (hpart i))
  have hcross (i j) : Disjoint (H i) (pool S j) :=
    (show Disjoint J (S.graph ⊔ inside G U) from disjoint_sdiff_self_left).mono (hHJ i) (hpool j)
  choose C hcov hupper hfits using fun i =>
    close_side hz hV S hB i (routes i) (hHG i) (hcross i i) (hmiss i)
  -- The side pools are disjoint even on the edges running between the banks.
  have hCC := (pairwise_sup hHD (pools_disjoint S hB) hcross Bool.false_ne_true).mono
    (hupper false) (hupper true)
  let K := C false ⊔ C true
  have hJK : J ≤ K := hsplit ▸ sup_le_sup (hcov false) (hcov true)
  have hCG (i) : C i ≤ G := (hupper i).trans <| sup_le (hHG i)
    ((hpool i).trans (sup_le S.graph_le (inside_le U)))
  have hpaid : K ⊔ S.graph ≤ G := sup_le (sup_le (hCG false) (hCG true)) S.graph_le
  have hk : Fits K ((n : ℝ) + n) := fits_sup hCC (hfits false) (hfits true)
  -- Pay only for spokes not already used by the cycles, so none is counted twice.
  have hs : Fits (S.graph \ K) (4 * (n : ℝ)) := by
    apply fits_mono (fits_singles _)
    exact_mod_cast (card_le_card (edgeFinset_mono (show S.graph \ K ≤ S.graph from sdiff_le))).trans
      (S.graph_card_le hV)
  refine ⟨G \ (K ⊔ S.graph), sdiff_le, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hG, hn⟩ := (mem_support _).mp hx
    by_contra h
    have hJ : J.Adj x y := ⟨hG, fun ha => ha.elim (fun hs => hn (.inr hs))
      (fun hi => h (mem_union.mp hi.2.1))⟩
    exact hn (.inl (hJK hJ))
  · rw [_root_.sdiff_sdiff_eq_self hpaid, ← sup_sdiff_self K S.graph]
    exact fits_mono (fits_sup disjoint_sdiff_self_right hk hs) (by linarith)

open Classical in
/-- Bank closure at the order of the graph, with explicit constant `6`. -/
theorem bank_close (hz : ∀ ⦃x y⦄, G.Adj x y → z x = z y)
    (hd : Disjoint (B false) (B true)) (routes : ∀ i, RoutesBank G z (Fintype.card V) (B i))
    (S : Spokes G (Fintype.card V) B) :
    ∃ R ≤ G, R.support ⊆ (↑(B false ∪ B true) : Set V) ∧ Fits (G \ R) (6 * (Fintype.card V : ℝ)) := by
  simpa only [Finset.coe_union] using bank_close_of_card_le le_rfl hz hd routes S

end EG184
