import Submission.BulkBasic

/-! Recursive separation at weak cuts. Charge an endpoint on the smaller side only;
the integer `log2` budget falls there and never increases on the other side. -/
namespace EG.Bulk
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]

private lemma split_charge (x y h D : ℕ) (hx : 0 < x) (hy : 0 < y) :
    x*(D+h*x.log2) + y*(D+h*y.log2) + h*(min x y) ≤ (x+y)*(D+h*(x+y).log2) := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [min_comm y x, add_comm y x, add_comm (y*_)] using this y x hy hx (by omega)
  have half : x.log2 + 1 ≤ (x+y).log2 := by
    rw [← Nat.log2_two_mul (by omega : x ≠ 0), Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  have other : y.log2 ≤ (x+y).log2 := by
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  rw [min_eq_left hxy, Nat.add_mul]
  calc
    _ = x*(D+h*(x.log2+1)) + y*(D+h*y.log2) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ half) _))
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ other) _))

private lemma split_edges {W X : Finset V} {E : ES V} (he : On W E) :
    ∃ C : ES V, C.card ≤ cuts W E X ∧ E ⊆ (inner X E ∪ inner (W \ X) E) ∪ C := by
  let Y := W \ X
  let B (v : V) := (nb X E v).image (fun w => s(v,w))
  refine ⟨Y.biUnion B, card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le), ?_⟩
  intro e h
  induction e using Sym2.ind with
  | h a b =>
    obtain ⟨ha,hb⟩ := On.endpoints_mem he h
    by_cases hax : a ∈ X <;> by_cases hbx : b ∈ X
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,fun v hv => (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv)).elim (fun e => e ▸ hax) (fun e => e ▸ hbx)⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hb,hbx⟩,mem_image.mpr
        ⟨a,mem_nb.mpr ⟨hax,by rwa [Sym2.eq_swap]⟩,Sym2.eq_swap⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,hax⟩,mem_image.mpr
        ⟨b,mem_nb.mpr ⟨hbx,h⟩,rfl⟩⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,fun v hv => (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv)).elim
        (fun e => e ▸ mem_sdiff.mpr ⟨ha,hax⟩) (fun e => e ▸ mem_sdiff.mpr ⟨hb,hbx⟩)⟩))

/-- Lift a uniform bound for expanding blocks to all edge sets. This does not lose a
logarithm on the piece budget, only on the number of discarded cut edges. -/
theorem cut_reduce (n h k D : ℕ)
    (block : ∀ (C : Finset V) (F : ES V), On C F → C.card ≤ n → Expands C F h →
      ∃ P ⊆ F, Pack P (k*C.card) ∧ (F \ P).card ≤ C.card*D)
    (W : Finset V) (E : ES V) (hon : On W E) (hn : W.card ≤ n) :
    ∃ P ⊆ E, Pack P (k*W.card) ∧ (E \ P).card ≤ W.card*(D+h*W.card.log2) := by
  classical
  induction W using Finset.strongInduction generalizing E with
  | H W ih =>
    by_cases ex : Expands W E h
    · obtain ⟨P,hP,hpack,hr⟩ := block W E hon hn ex
      exact ⟨P,hP,hpack,hr.trans (Nat.mul_le_mul_left _ (by omega))⟩
    simp only [Expands, not_forall, not_le] at ex
    obtain ⟨X,hX,hh⟩ := ex
    let Y := W \ X
    have hpart : Y.card + X.card = W.card := card_sdiff_add_card_eq_card hX
    change cuts W E X < h * min X.card Y.card at hh
    have hx : 0 < X.card := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hh
    have hy : 0 < Y.card := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hh
    have hx' : X ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hX,fun e => by rw [e] at hpart; omega⟩
    have hy' : Y ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun e => by rw [e] at hpart; omega⟩
    let EX := inner X E
    let EY := inner Y E
    have hEX : On X EX := fun e he => ⟨(hon e (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
    have hEY : On Y EY := fun e he => ⟨(hon e (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
    obtain ⟨Px,hPx,hkx,hrx⟩ := ih X hx' EX hEX (by omega)
    obtain ⟨Py,hPy,hky,hry⟩ := ih Y hy' EY hEY (by omega)
    have hd : Disjoint EX EY := by
      apply Finset.disjoint_left.mpr
      intro e hex hey
      induction e using Sym2.ind with
      | h a b => exact (mem_sdiff.mp (On.endpoints_mem hEY hey).1).2 (On.endpoints_mem hEX hex).1
    obtain ⟨C,hC,hcov⟩ := split_edges (X := X) hon
    have hsub : E \ (Px ∪ Py) ⊆ (EX \ Px ∪ (EY \ Py)) ∪ C := by
      intro e he
      obtain ⟨he,hnp⟩ := mem_sdiff.mp he
      rcases mem_union.mp (hcov he) with hu | hc
      · rcases mem_union.mp hu with h1 | h2
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨h1,fun hp => hnp (mem_union_left _ hp)⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h2,fun hp => hnp (mem_union_right _ hp)⟩))
      · exact mem_union_right _ hc
    have hw : X.card + Y.card = W.card := by omega
    refine ⟨Px ∪ Py,union_subset (hPx.trans (filter_subset ..)) (hPy.trans (filter_subset ..)),
      Pack.mono (Pack.union hkx hky (hd.mono hPx hPy)) (by rw [←Nat.mul_add,hw]), ?_⟩
    calc
      _ ≤ _ := (card_le_card hsub).trans (card_union_le ..)
      _ ≤ _ := Nat.add_le_add (card_union_le ..) hC
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add hrx hry) hh.le
      _ ≤ _ := hw ▸ split_charge X.card Y.card h D hx hy

end EG.Bulk
