import Submission.Proof.VerticalCutLayer
import Submission.Proof.VerticalCutWall

/-! The two independent Ham partitions, the combined open visit bill,
and the sharper second-wall charge only where `q(x) ≠ 0`. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MvPolynomial HamPartition MesoPack
open scoped Classical
variable {T : Table} {D : ℕ}

def planeBill (d E : ℕ) := 400*(d+1)*(E+d+1)
private abbrev Roster (T : Table) := (j : Fin 2) × pinsAt T j.castSucc
private def nom (T : Table) (z : ℂ) (h : z∈T.sites) (j : Fin 2) : Roster T := ⟨j,T.w z j.castSucc,mem_image_of_mem _ h⟩

/-- The mixed loss is `n*t*O((degree(P)+1)*(degree(P)+degree(q)+1))`.
The base degree is NOT squared in this expression. -/
theorem second_wall (C : Chart T D) (sep : ∀ h∈T.sites,(C.atG 0 h).Distinct (C.atG 1 h))
    (q : Factors 2) (p : Factors 4) (np : p.wall ≠ 0) (S : Finset ℂ) (hs : S⊆T.sites)
    (base : ∀ z∈S, eval (xy (C.x z)) q.wall≠0) (fine : ∀ z∈S,eval (C.coord z) p.wall=0)
    {t : ℕ} (width : ∀ j,(leafPool (pinsAt T 2) C.base q.f j).card≤t) :
    S.card ≤ 2*T.pins.card*(t*planeBill ((2*D+1)*p.degree) q.degree) := by
  let g (v : Roster T) := C.graph v.1 v.2.val
  have den (v : Roster T) : (g v).den≠0 := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp v.2.property; intro e; apply C.definedAt z hz v.1
    rw [eq]; change (g v).den.eval _=0; simp [e]
  obtain ⟨F,deg,meet⟩ := wall_carriers g (fun v ↦ C.degree ..) den p.wall np
  have one (z : S) : ∃ j, eval (xy (C.x z.val)) (F (nom T _ (hs z.property) j))=0 := by
    have ha := C.read _ (hs z.property) 0; have hb := C.read _ (hs z.property) 1
    rcases meet (nom T _ (hs z.property) 0) (nom T _ (hs z.property) 1) (C.x z.val) (sep _ (hs z.property)) ⟨C.definedAt _ (hs z.property) 0,C.definedAt _ (hs z.property) 1,ha.trans hb.symm⟩ (by change eval (point _ ((C.atG 0 _).val _)) _=0; rw [ha]; exact fine _ z.property) with a|b
    · exact ⟨0,a⟩
    · exact ⟨1,b⟩
  let side (z : ℂ) := if h : z∈S then (one ⟨z,h⟩).choose else 0
  have hit {z : ℂ} (hz : z∈S) : eval (xy (C.x z)) (F (nom T z (hs hz) (side z)))=0 := by simpa only [side,dif_pos hz] using (one (⟨z,hz⟩ : S)).choose_spec
  apply charge_graphs C S hs _ side; intro j u X all
  by_cases use : u∈pinsAt T j.castSucc
  · let v : Roster T := ⟨j,⟨u,use⟩⟩
    have onF {x} (hx : x∈X) : eval (xy x) (F v)=0 := by
      obtain ⟨z,hz,rfl,s,e⟩ := all x hx; have eq : nom T z (hs hz) (side z)=v := by
        dsimp only [nom,v]; subst j; congr 2
      exact eq ▸ hit hz
    let addr (x : ℂ) := code q.f (xy x)
    let W := X.image addr
    choose x hx eq using fun b : W ↦ mem_image.mp b.property
    have off (x) (hx : x∈X) : eval (xy x) q.wall≠0 := by obtain ⟨z,hz,rfl,_,_⟩ := all x hx; exact base z hz
    have count := curve_words q.f (F v) (deg v).1 (fun b ↦ xy (x b)) (fun b ↦ onF (hx b)) (fun b ↦ off _ (hx b)) (fun a b h ↦ Subtype.ext ((eq a).symm.trans (h.trans (eq b))))
    rw [Fintype.card_coe] at count
    have small : (F v).totalDegree ≤ (2*D+1)*p.degree := (deg v).2.trans (Nat.mul_le_mul_left _ (totalDegree_finsetProd ..))
    apply (card_le_mul_card_image X t (f := addr) ?_).trans (Nat.mul_le_mul_left _ (count.trans ?_))
    · intro b _; apply (card_le_card (t := (leafPool (pinsAt T 2) C.base q.f b).image C.vertical) ?_).trans (card_image_le.trans (width b))
      intro x h; obtain ⟨hx,he⟩ := mem_filter.mp h; obtain ⟨z,hz,rfl,_,_⟩ := all x hx
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (hs hz),(mem_leaf_iff ..).mpr ⟨off _ hx,he⟩⟩,rfl⟩
    · dsimp [planeBill,Factors.degree]; gcongr
  · have empty : X=∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by obtain ⟨z,hz,_,_,rfl⟩ := all x hx; exact use (mem_image_of_mem _ (hs hz))
    simp [empty]

/-- Unweighted ambient Ham with the SUM of factor degrees (for visits). -/
theorem ambient {I : Type*} (d : ℕ) (S : Finset I) (x : I → V d) {s : ℕ} (sp : 0<s) :
    ∃ p : Factors d, p.wall≠0 ∧ p.degree≤4*d^2*s ∧ 2^p.len≤(2*s)^d ∧ ∀ j,(leafPool S x p.f j).card*s^d ≤ S.card := by
  obtain ⟨P⟩ := stages (fun i : S ↦ x i) (fun _ ↦ (1:ℝ)) (fun _ ↦ zero_le_one) sp
  have part := P.toPool (x := x) (w := fun _ ↦ 1) (by simp) (Nat.pow_pos (n := d) sp) (steps_spec d s sp).1
  refine ⟨⟨_,P.factor⟩,part.nonzero,P.deg,(steps_spec d s sp).2,?_⟩
  intro j; have cap := (le_div_iff₀ (by positivity)).mp (part.cap j); simp only [sum_const,nsmul_eq_mul,mul_one] at cap; exact_mod_cast cap

end
end Research104.VerticalCut
