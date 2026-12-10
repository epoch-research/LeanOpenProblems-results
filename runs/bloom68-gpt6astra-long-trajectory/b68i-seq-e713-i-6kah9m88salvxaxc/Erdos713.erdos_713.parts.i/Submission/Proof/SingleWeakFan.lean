import Submission.Proof.WeakPhysical

/-! A rainbow fan with separate pool size C and color-support width H. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
variable {V : Type*} [DecidableEq V]

/-- An entirely finite sufficient inequality for a rooted rainbow fan.
The loss is paid by the local support bound for each occurring color. -/
theorem exists_mesoRainbowFan (S W : Finset V) (L : V → V → Finset V)
    (a : V) (C H m w : ℕ) (ha : a ∈ S) (haw : a ∈ W)
    (hsym : ∀ x y, L x y = L y x) (hloop : ∀ x, L x x = ∅)
    (hpool : ∀ x y, (L x y).card ≤ C)
    (hcap : ∀ u, (colorSupport S L u).card ≤ H)
    (hdeg : ∀ x ∈ S, m ≤ (linkNeighbors S L x).card)
    (hW : W.card ≤ w)
    (hlarge : S.card * (2*H+1) <
      (m - w*(H+1)) * (m - (w*(H+1)+C*H+1))) :
    Nonempty (RainbowFan S W L a) := by
  let U := linkNeighbors S L a \ (W ∪ colorHit S L W)
  have hUsub : U ⊆ S := sdiff_subset.trans (filter_subset _ _)
  have hUlow : m - w*(H+1) ≤ U.card := by
    have hh := colorHit_card S W L H hcap
    have hb : (W ∪ colorHit S L W).card ≤ w*(H+1) := by
      calc
        _ ≤ W.card + (colorHit S L W).card := card_union_le _ _
        _ ≤ w + w*H := Nat.add_le_add hW (hh.trans (Nat.mul_le_mul_right H hW))
        _ = _ := by ring
    exact (tsub_le_tsub (hdeg a ha) hb).trans (card_sdiff_lower _ _)
  let F (v : V) := linkNeighbors S L v \
    (insert a W ∪ colorHit S L (W ∪ L a v))
  have hFsub (v : V) : F v ⊆ S := sdiff_subset.trans (filter_subset _ _)
  have hFlow (v : V) (hv : v ∈ U) : m - (w*(H+1)+C*H+1) ≤ (F v).card := by
    have hh := colorHit_card S (W ∪ L a v) L H hcap
    have hb : (insert a W ∪ colorHit S L (W ∪ L a v)).card ≤ w*(H+1)+C*H+1 := by
      calc
        _ ≤ (insert a W).card + (colorHit S L (W ∪ L a v)).card := card_union_le _ _
        _ ≤ (w+1) + (w+C)*H := Nat.add_le_add
          ((card_insert_le _ _).trans (Nat.add_le_add_right hW 1))
          (hh.trans (Nat.mul_le_mul_right H
            ((card_union_le _ _).trans (Nat.add_le_add hW (hpool a v)))))
        _ = _ := by ring
    exact (tsub_le_tsub (hdeg v (hUsub hv)) hb).trans (card_sdiff_lower _ _)
  have hpaths : S.card * (2*H+1) < ∑ v ∈ U, (F v).card := by
    calc
      _ < (m-w*(H+1)) * (m-(w*(H+1)+C*H+1)) := hlarge
      _ ≤ U.card * (m-(w*(H+1)+C*H+1)) := Nat.mul_le_mul_right _ hUlow
      _ = ∑ _v ∈ U, (m-(w*(H+1)+C*H+1)) := by simp
      _ ≤ _ := sum_le_sum hFlow
  obtain ⟨c,hc,hcMany⟩ := exists_large_fiber U S F (fun v _ => hFsub v) (2*H+1) hpaths
  let T := U.filter fun v => c ∈ F v
  have hT : 2*H+1 < T.card := hcMany
  obtain ⟨v0,hv0⟩ := card_pos.1 (lt_trans (by omega : 0 < 2*H+1) hT)
  have vinfo {v : V} (hv : v ∈ T) :
      v ∈ S ∧ v ∉ W ∧ v ∉ colorHit S L W ∧
      (L a v).Nonempty ∧ (L c v).Nonempty ∧
      c ∉ insert a W ∧ c ∉ colorHit S L (W ∪ L a v) := by
    obtain ⟨hvU,hcF⟩ := mem_filter.1 hv
    obtain ⟨hvN,hvB⟩ := mem_sdiff.1 hvU
    obtain ⟨hcN,hcB⟩ := mem_sdiff.1 hcF
    have hn := mem_filter.1 hvN
    have hm := mem_filter.1 hcN
    refine ⟨hn.1, ?_, ?_, hn.2, ?_, ?_, ?_⟩
    · intro h; exact hvB (mem_union_left _ h)
    · intro h; exact hvB (mem_union_right _ h)
    · simpa only [hsym c v] using hm.2
    · intro h; exact hcB (mem_union_left _ h)
    · intro h; exact hcB (mem_union_right _ h)
  have hi0 := vinfo hv0
  obtain ⟨u0,hu0⟩ := hi0.2.2.2.1
  obtain ⟨w0,hw0⟩ := hi0.2.2.2.2.1
  have hroots {v u r : V} (hv : v ∈ T) (hu : u ∈ L a v) (hr : r ∈ L c v) :
      u ∉ W ∧ r ∉ W ∧ u ≠ r := by
    have hi := vinfo hv
    have huf := not_mem_hit hi.1 ha hi.2.2.1 hu
    have hrf : r ∉ W ∪ L a v :=
      not_mem_hit hc hi.1 hi.2.2.2.2.2.2 (by simpa only [hsym v c] using hr)
    refine ⟨huf, fun h => hrf (mem_union_left _ h), ?_⟩
    intro he
    exact hrf (mem_union_right _ (he ▸ hu))
  have hr0 := hroots hv0 hu0 hw0
  let B := insert v0 (colorSupport S L u0 ∪ colorSupport S L w0)
  have hB : B.card ≤ 2*H+1 := by
    exact (card_insert_le _ _).trans ((Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add (hcap u0) (hcap w0))) 1).trans_eq (by omega))
  obtain ⟨v1,hv1,hv1B⟩ := exists_mem_notMem_of_card_lt_card (hB.trans_lt hT)
  have hi1 := vinfo hv1
  obtain ⟨u1,hu1⟩ := hi1.2.2.2.1
  obtain ⟨w1,hw1⟩ := hi1.2.2.2.2.1
  have hr1 := hroots hv1 hu1 hw1
  have hv10 : v1 ≠ v0 := by intro h; exact hv1B (by simp [B,h])
  have hn0 : v1 ∉ colorSupport S L u0 := by intro h; exact hv1B (by simp [B,h])
  have hn1 : v1 ∉ colorSupport S L w0 := by intro h; exact hv1B (by simp [B,h])
  have sep {r z : V} (hz : z ∈ S) (hr : r ∈ L z v1)
      (hnot : v1 ∉ colorSupport S L r) : False := hnot (mem_filter.2 ⟨hi1.1,z,hz,hr⟩)
  have hu01 : u0 ≠ u1 := by intro h; exact sep ha (h ▸ hu1) hn0
  have hu0w1 : u0 ≠ w1 := by intro h; exact sep hc (h ▸ hw1) hn0
  have hw0u1 : w0 ≠ u1 := by intro h; exact sep ha (h ▸ hu1) hn1
  have hw01 : w0 ≠ w1 := by intro h; exact sep hc (h ▸ hw1) hn1
  have hca : c ≠ a := by intro h; exact hi0.2.2.2.2.2.1 (by simp [h])
  have hcw : c ∉ W := by intro h; exact hi0.2.2.2.2.2.1 (mem_insert_of_mem h)
  have hcv0 : c ≠ v0 := by intro h; simpa [h,hloop] using hw0
  have hcv1 : c ≠ v1 := by intro h; simpa [h,hloop] using hw1
  have hav0 : a ≠ v0 := by intro h; exact hi0.2.1 (h ▸ haw)
  have hav1 : a ≠ v1 := by intro h; exact hi1.2.1 (h ▸ haw)
  refine ⟨{
    cross := ![a,c,v0,v1]
    root := ![u0,w0,u1,w1]
    cross_injective := ?_
    root_injective := ?_
    fixed := rfl
    cross_mem := ?_
    cross_fresh := ?_
    root_fresh := ?_
    mem0 := hu0
    mem1 := hw0
    mem2 := hu1
    mem3 := hw1 }⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simp_all
  · intro i hi; fin_cases i <;> simp_all
  · intro i; fin_cases i <;> simp_all


end SingleWeak
