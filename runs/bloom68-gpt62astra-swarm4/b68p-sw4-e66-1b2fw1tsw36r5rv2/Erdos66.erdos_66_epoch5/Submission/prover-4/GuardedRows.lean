import Submission.GuardedRowFlat

/-! # A first-endpoint exceptional set for composition in the digit DP

Project all nonsplitting compatible label pairs onto their first label, allowing
*both* incoming bits to vary. Together with the single x-repeat boundary this
gives an endpoint-only predicate. Thus standard DP row bounds apply unchanged,
even though the original failed-regularity event involves both endpoints. -/

noncomputable section
namespace Erdos66.GuardedCell
open Finset Radix
variable {p K R L EB : ℕ} {ED : ℝ} [Fact p.Prime]

/-- For the fixed targets: all first labels participating in a nonsplitting
compatible pencil, with no incoming bit specified. -/
def badTags (S : RawMask.Seed p K L EB ED) (h : Fin K) (T : Dig p R) : Finset (Fin K) := by
  classical exact univ.biUnion fun bc : Bit × Bit =>
    ((tagPairs h bc.1).filter fun ij => (Query.mk ij.1 ij.2 T bc.2).BadLabel S).image Prod.fst

lemma mem_badTags {S : RawMask.Seed p K L EB ED} {h i j : Fin K} {T : Dig p R} {b c : Bit}
    (hij : (i,j) ∈ tagPairs h b) (hb : (Query.mk i j T c).BadLabel S) : i ∈ badTags S h T := by
  classical
  exact mem_biUnion.mpr ⟨(b,c),mem_univ _,mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨hij,hb⟩,rfl⟩⟩

/-- Two tag entries, two possible integer sums per entry, two physical entries,
and two middle carries. Projection to first labels can only reduce the cost. -/
theorem badTags_card_le (S : RawMask.Seed p K L EB ED) (h : Fin K) (T : Dig p R) :
    (badTags S h T).card ≤ 16*EB := by
  classical
  let E (bc : Bit × Bit) := (tagPairs h bc.1).filter fun ij => (Query.mk ij.1 ij.2 T bc.2).BadLabel S
  have e (bc : Bit × Bit) : (E bc).card ≤ 4*EB := by
    let H := (baseLabel h bc.1).val
    have e₁ := badLabel_card_le S T bc.2 H
    have e₂ := badLabel_card_le S T bc.2 (H+K)
    dsimp only [E]; rw [tagPairs_eq_union, filter_union]
    exact (card_union_le _ _).trans ((Nat.add_le_add e₁ e₂).trans_eq (by ring))
  calc
    _ ≤ ∑ bc : Bit × Bit, ((E bc).image Prod.fst).card := card_biUnion_le
    _ ≤ ∑ _ : Bit × Bit, 4*EB := sum_le_sum fun bc _ => card_image_le.trans (e bc)
    _ = _ := by simp; ring

/-- The only public gate needed by the DP: targets `h,z` and first endpoint
`i,d`. Neither a partner label/digit nor an entry carry is an argument. -/
def BadFirst (F : Family) (f h z i d : ℕ) : Prop :=
  let T := unpack (F.p f) (F.R f) (F.hR f) z
  tag F f i ∈ badTags (F.seed f) (tag F f h) T ∨ (unpack (F.p f) _ (F.hR f) d).hx = T.hx

variable (F : Family) (lo hi stage : ℕ → ℕ)

open Classical in
/-- Filtered count form of the injective ticket parametrization. -/
lemma fiber_filter_card (f i j : ℕ) (T : Dig (F.p f) (F.R f)) (c : Bit) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    let A := layout F lo hi stage
    let Q : Query _ _ _ := ⟨tag F f i,tag F f j,T,c⟩
    ((A.fiber f i j T.pack c).filter P).card =
      ((Q.tickets (F.seed f)).filter fun w => P (Q.values (F.seed f) w)).card := by
  intro A Q
  rw [fiber_eq,filter_image]
  exact card_image_of_injOn ((Q.values_inj _ (F.hR f)).mono (filter_subset _ _))

/-- Any actual irregular incidence in a compatible label pair has a bad first
endpoint. Membership in the fiber includes both masks and the physical sum. -/
theorem badFirst_of_not_reg (f h z i j d e c : ℕ) (hc : c ≤ 1) :
    let A := layout F lo hi stage
    A.Compatible f h i j → (d,e) ∈ A.fiber f i j z c → ¬ A.reg f i j z c (A.code f i d) →
      BadFirst F f h z i d := by
  classical
  intro A ok hm hn
  obtain ⟨hi',hj',b1,hb1,hs⟩ := ok
  let b : Bit := ⟨b1,by omega⟩; let t : Bit := ⟨c,by omega⟩
  let T := unpack (F.p f) (F.R f) (F.hR f) z
  let S := F.seed f
  let Q : Query _ _ _ := ⟨tag F f i,tag F f j,T,t⟩
  have hz : z < A.M f := (Geom.Layout.mem_fiber.mp hm).2.2.1 ▸ Nat.mod_lt _ (A.hM f)
  have hh : h < F.K f := hs ▸ Nat.mod_lt _ (F.hK f)
  have zT : T.pack = z := pack_unpack _ hz
  change (i+j+b1)%F.K f=h at hs
  have hij : (tag F f i, tag F f j) ∈ tagPairs (tag F f h) b := by
    apply mem_tagPairs.mpr
    change (i % F.K f + j % F.K f + b1) % F.K f = h % F.K f
    simpa only [Nat.mod_eq_of_lt (show i < F.K f from hi'),Nat.mod_eq_of_lt (show j < F.K f from hj'),Nat.mod_eq_of_lt hh] using hs
  change tag F f i ∈ badTags S (tag F f h) T ∨ (unpack _ _ _ d).hx = T.hx
  by_cases hbad : Q.BadLabel S
  · exact Or.inl (mem_badTags hij hbad)
  right; by_contra hne
  have hm' : (d,e) ∈ A.fiber f i j T.pack t := zT ▸ hm
  rw [fiber_eq] at hm'
  obtain ⟨w,hw,heq⟩ := mem_image.mp hm'
  have hd : (Q.a S w).pack = d := congrArg Prod.fst heq
  have hguard : w.2.1 ≠ Q.T.hx := by simpa only [←hd,unpack_pack,Query.a] using hne
  have code (v : Ticket (F.R f)) : A.code f i (Q.values S v).1 = Q.leftCode S v := by
    change digitCode S Q.i (unpack _ _ _ (Q.a S v).pack) = _
    rw [unpack_pack]; rfl
  have hcode : A.code f i d = Q.leftCode S w := hd ▸ code w
  apply hn
  change ((A.fiber f i j z c).filter fun s => A.code f i s.1 = A.code f i d).card ≤ 1
  rw [←zT,hcode]
  change ((A.fiber f i j T.pack t).filter _).card ≤ _
  rw [fiber_filter_card F lo hi stage f i j T t]
  change ((Q.tickets S).filter fun v => A.code f i (Q.values S v).1 = Q.leftCode S w).card ≤ 1
  simp_rw [code]; exact Q.class_le_one S ((Q.mem_tickets S).1 hw) hguard hbad

/-- A direct companion to `rowCount_badFirst_le` for witnesses in the DP row. -/
theorem badFirst_of_row (f h z b1 b2 : ℕ) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) :
    let A := layout F lo hi stage
    ∀ w ∈ rowSet (A.K f) (A.M f) (A.allowed f) (A.allowed f) h z b1 b2,
      ¬ A.reg f w.x w.x' z b2 (A.code f w.x w.y) → BadFirst F f h z w.x w.y := by
  classical
  intro A w hw
  obtain ⟨hk,hm,hP,hQ⟩ := (mem_filter.mp hw).2
  exact badFirst_of_not_reg F lo hi stage f h z w.x w.x' w.y w.y' b2 hb2
    ⟨w.x.isLt,w.x'.isLt,b1,hb1,hk⟩ (Geom.Layout.mem_fiber.mpr ⟨w.y.isLt,w.y'.isLt,hm,hP,hQ⟩)

private lemma tagPairs_fst_inj (h : Fin K) (b : Bit) : Set.InjOn (Prod.fst : Fin K × Fin K → Fin K) ↑(tagPairs h b) := by
  rintro ⟨i,j⟩ hij ⟨u,v⟩ huv e
  change i = u at e; subst u
  exact Prod.ext rfl (((residue_iff_mate ..).1 (mem_tagPairs.mp hij)).trans
    ((residue_iff_mate ..).1 (mem_tagPairs.mp huv)).symm)

/-- Uniform local DP bound with the extra test on just the *first* endpoint. -/
theorem rowCount_badFirst_le (f h z b1 b2 : ℕ) (hh : h < F.K f) (hz : z < (layout F lo hi stage).M f)
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) :
    let A := layout F lo hi stage
    rowCount (A.K f) (A.M f) (fun i d => A.allowed f i d ∧ BadFirst F f h z i d) (A.allowed f)
      h z b1 b2 ≤ 64*(F.R f)^2*F.EB f + 4*F.K f*F.R f := by
  classical
  intro A
  let u : Fin (F.K f) := ⟨h,hh⟩; let T := unpack (F.p f) _ (F.hR f) z
  let b : Bit := ⟨b1,by omega⟩; let c : Bit := ⟨b2,by omega⟩
  let S := F.seed f
  let B := badTags S (tag F f h) T
  let P := tagPairs u b
  let N (ij : Fin (F.K f) × Fin (F.K f)) := ((A.fiber f ij.1 ij.2 T.pack c).filter
    fun de => BadFirst F f h z ij.1 de.1).card
  have zT : T.pack = z := pack_unpack _ hz
  have step (ij : Fin (F.K f) × Fin (F.K f)) :
      N ij ≤ (if ij.1 ∈ B then 4*(F.R f)^2 else 0) + 4*F.R f := by
    let Q := Query.mk ij.1 ij.2 T c
    dsimp only [N]; rw [fiber_filter_card]; simp only [tag_val]
    change ((Q.tickets S).filter (fun w => BadFirst F f h z ij.1 (Q.values S w).1)).card ≤ _
    by_cases hi' : ij.1 ∈ B
    · rw [if_pos hi']
      apply le_add_right <| (card_filter_le _ _).trans ?_
      exact (card_le_univ _).trans_eq (by simp [Ticket]; ring)
    · rw [if_neg hi',zero_add]
      have E (w : Ticket (F.R f)) : BadFirst F f h z ij.1 (Q.values S w).1 ↔ w.2.1 = T.hx := by
        change tag F f ij.1.val ∈ B ∨ (unpack _ _ _ (Q.a S w).pack).hx = _ ↔ _
        simp [hi',unpack_pack, Query.a,T]
      simp_rw [E]; exact Q.repeatSlice_card_le S T.hx
  have hbad : (P.filter fun ij => ij.1 ∈ B).card ≤ 16*F.EB f :=
    (card_le_card_of_injOn Prod.fst (t := B) (fun ij hij => (mem_filter.mp hij).2)
      ((tagPairs_fst_inj u b).mono (filter_subset _ _))).trans (badTags_card_le ..)
  calc
    _ = ∑ ij ∈ P, N ij := by
      have E : rowCount (A.K f) (A.M f) (fun i d => A.allowed f i d ∧ BadFirst F f h z i d)
          (A.allowed f) h T.pack b1 b2 = ∑ ij ∈ P, N ij := rowCount_extra_eq A (BadFirst F f h z) f u b T.pack c
      rw [zT] at E; exact E
    _ ≤ ∑ ij ∈ P, ((if ij.1 ∈ B then 4*(F.R f)^2 else 0) + 4*F.R f) := sum_le_sum fun ij _ => step ij
    _ = (P.filter fun ij => ij.1 ∈ B).card * (4*(F.R f)^2) + F.K f*(4*F.R f) := by
      rw [sum_add_distrib, ←sum_filter]; simp [P,tagPairs_card]
    _ ≤ (16*F.EB f)*(4*(F.R f)^2) + F.K f*(4*F.R f) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hbad) _
    _ = _ := by ring

end Erdos66.GuardedCell
