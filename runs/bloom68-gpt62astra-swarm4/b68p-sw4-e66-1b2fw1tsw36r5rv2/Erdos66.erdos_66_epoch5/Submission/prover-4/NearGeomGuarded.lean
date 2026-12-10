import Submission.NearGeom
import Submission.GuardedCell

/-! The abstract degree and loop hypotheses hold for the actual guarded parabola
cells. At fixed physical exit and middle carry, equality of repeat digits gives
an *integer equality* for twice each first-endpoint repeat, not just a congruence. -/
noncomputable section
namespace Erdos66.GuardedCell
open Finset
variable {p K R L EB : ℕ} {ED : ℝ} [Fact p.Prime]
namespace Query
variable (Q : Query p K R) (S : RawMask.Seed p K L EB ED)

def sameRepeats (o : ℕ) := (Q.tickets S).filter fun w =>
  (Q.a S w).hx=(Q.b S w).hx ∧ (Q.a S w).hy=(Q.b S w).hy ∧ (Q.out S w).val=o

lemma sameRepeats_le (o : ℕ) : (Q.sameRepeats S o).card ≤ 4 := by
  classical
  have eqns (w) (hw : w ∈ Q.sameRepeats S o) :
      w.2.1.val+w.2.1.val+(Q.k S w.1).val=Q.T.hx.val+R*w.1.1.val ∧
      w.2.2.val+w.2.2.val+(Q.l S w.1).val=Q.T.hy.val+R*o := by
    obtain ⟨ht,ex,ey,eo⟩ := mem_filter.mp hw
    let lk := Q.link S w ((Q.mem_tickets S).mp ht)
    have he := lk.eh; have hv := lk.ev
    rw [←ex] at he; rw [←ey] at hv; rw [←eo]
    exact ⟨he,hv⟩
  have inj : Set.InjOn Prod.fst (Q.sameRepeats S o : Set (Ticket R)) := by
    intro w hw v hv e
    obtain ⟨ex,ey⟩ := eqns _ hw; obtain ⟨ex',ey'⟩ := eqns _ hv
    change w.1=v.1 at e; rw [e] at ex ey
    exact Prod.ext e (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  simpa using card_le_card_of_injOn Prod.fst (t:=(univ : Finset (Bit × Bit))) (fun _ _ => mem_univ _) inj
end Query

variable (F : Family) (lo hi stage : ℕ → ℕ)

theorem near_cellDegree : (layout F lo hi stage).CellDegree 4 := degree_le_four F lo hi stage

/-- Sharper than the requested local bound 16. With the exit fixed, even the
repeats cost no further factor after choosing the middle carry and the root slot. -/
theorem near_loopCellBound : (layout F lo hi stage).LoopCellBound 4 := by
  classical
  let A := layout F lo hi stage
  intro f i t c o hc _
  by_cases ht : t < A.M f
  · let T := unpack (F.p f) (F.R f) (F.hR f) t
    let b : Bit := ⟨c,by omega⟩
    let S := F.seed f
    let Q : Query _ _ _ := ⟨tag F f i,tag F f i,T,b⟩
    have eqt : T.pack=t := pack_unpack _ ht
    change (A.loopClass f i t c o).card ≤ 4
    have sub : A.loopClass f i t c o ⊆ (Q.sameRepeats S o).image (Q.values S) := by
      intro z hz; obtain ⟨hm,ek,ex⟩ := mem_filter.mp hz
      change z ∈ (layout F lo hi stage).fiber f i i t c at hm
      rw [←eqt] at hm
      change z ∈ (layout F lo hi stage).fiber f i i T.pack b.val at hm
      rw [fiber_eq] at hm
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
      change digitCode S Q.i (unpack _ _ _ (Q.a S w).pack) = digitCode S Q.j (unpack _ _ _ (Q.b S w).pack) at ek
      rw [unpack_pack,unpack_pack] at ek
      obtain ⟨ehx,ehy,_⟩ := keyCode_eq.mp ek
      change w ∈ Q.tickets S at hw
      have total := (Q.link S w ((Q.mem_tickets S).mp hw)).total
      change ((Q.a S w).pack+(Q.b S w).pack+Q.c.val)/(F.p f*F.R f)^2=o at ex
      rw [total] at ex
      have eo : (Q.out S w).val = o := (join_div Q.T.pack_lt (Q.out S w).val).symm.trans ex
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,Fin.ext ehx,Fin.ext ehy,eo⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (Q.sameRepeats_le S o))
  · change ((A.fiber f i i t c).filter _).card ≤ 4
    simp [fiber_empty_of_ge (le_of_not_gt ht)]

/-- Actual ordered equal-key incidences, with no local hypotheses remaining. -/
theorem near_loops_bound {s t n : ℕ} (h : (layout F lo hi stage).Near s t) :
    let A := layout F lo hi stage
    (A.loops s t n).card ≤ 2*8^(A.highEd s-A.lowEd s) :=
  Geom.Layout.loops_bound h (near_loopCellBound F lo hi stage)

open Classical in
/-- Concrete prefix, quotient, and fixed-tag table charge for a block of targets. -/
theorem near_signature_count {s t : ℕ} (h : (layout F lo hi stage).Near s t) (S : Finset ℕ) :
    let A := layout F lo hi stage
    (S.image (A.signature s t)).card ≤ (S.image (A.sigEnds s t)).card *
      ∏ f ∈ Ico (A.sigLo s t) (A.sigHi s t), (F.R f)^2*(4*(F.L f)^2+1)^(16*F.K f) := by
  intro A
  exact Geom.Layout.signature_image_card_le h S _ (fun f _ h _ => tab_image_card_le_exact F lo hi stage f h)
end Erdos66.GuardedCell
