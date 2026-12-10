import Submission.Proof.VerticalCutChart
import Submission.Proof.VerticalCutLimit

/-! Finite binning utilities: count actual images, not all formal fine
addresses, and double count visits by the two physical graph slots. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MesoPack
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J] {T : Table}

def codePart {A : Type*} (S : Finset ℂ) (key : ℂ → A) (j : A) := S.filter fun h ↦ key h=j

theorem in_part {A : Type*} {S : Finset ℂ} {key : ℂ → A} {j : A} {z : ℂ} (h : z∈codePart S key j) : z∈S ∧ key z=j := mem_filter.mp h

theorem part_sum {A : Type*} [Fintype A] (S : Finset ℂ) (key : ℂ → A) :
    ∑ j,(codePart S key j).card=S.card := (card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)).symm

theorem part_disj {A : Type*} (S : Finset ℂ) (key : ℂ → A) (i j : A) (ne : i≠j) : Disjoint (codePart S key i) (codePart S key j) := by
  apply disjoint_left.mpr; intro h hi hj; exact ne (((mem_filter.mp hi).2 : key h=i).symm.trans (mem_filter.mp hj).2)

/-- It suffices to price every finite set of different addresses witnessed
on ONE graph. There is no multiplicity or topology of cells in this step. -/
theorem visit_sum {I : Type*} [Fintype I] (T : Table) (S : Finset ℂ) (hs : S⊆T.sites) (key : ℂ → I) (B : ℕ)
    (loc : ∀ (j : Fin 2) (p : ℂ) (U : Finset I) (rep : U → ℂ),
      (∀ i, rep i∈S ∧ T.w (rep i) j.castSucc=p ∧ key (rep i)=i.val) → U.card≤B) :
    (∑ i,(visitors T (codePart S key i)).card) ≤ 2*T.pins.card*B := by
  let v (j : Fin 2) (i : I) := (codePart S key i).image (fun h ↦ T.w h j.castSucc)
  have cover (i : I) : visitors T (codePart S key i) ⊆ v 0 i ∪ v 1 i := by
    intro p h; obtain ⟨z,hz,hp⟩ := mem_biUnion.mp h; rcases mem_insert.mp hp with rfl|h
    · exact mem_union_left _ (mem_image_of_mem _ hz)
    · obtain rfl := mem_singleton.mp h; exact mem_union_right _ (mem_image_of_mem _ hz)
  have price (j : Fin 2) : ∑ i,(v j i).card ≤ T.pins.card*B := by
    rw [sum_card_eq_sum_biUnion_card (v j) univ]; simp only [mem_univ,true_and]
    have H (p : ℂ) : (univ.filter (fun i ↦ p ∈ v j i)).card≤B := by
      let U := univ.filter (fun i ↦ p∈v j i)
      choose z hz eq using fun i : U ↦ mem_image.mp (show p∈v j i.val from (mem_filter.mp i.property).2)
      exact loc j p U z (fun i ↦ ⟨(mem_filter.mp (hz i)).1,eq i,(mem_filter.mp (hz i)).2⟩)
    apply (sum_le_card_nsmul _ _ _ (fun p _ ↦ H p)).trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    intro p hp; obtain ⟨i,_,h⟩ := mem_biUnion.mp hp; obtain ⟨z,hz,rfl⟩ := mem_image.mp h; exact T.pin_mem z (hs (mem_filter.mp hz).1) _
  have c := sum_le_sum (s := (univ : Finset I)) fun i _ ↦ (card_le_card (cover i)).trans (card_union_le ..)
  rw [sum_add_distrib] at c; nlinarith only [c,price 0,price 1]

/-- Sum of one-per-abscissa charges over labels, allowing an arbitrary
subset of the sites and arbitrary collisions between labels across slots. -/
theorem charge_graphs {D : ℕ} (C : Chart T D) (S : Finset ℂ) (hs : S⊆T.sites) (B : ℕ) (j : ℂ → Fin 2)
    (cost : ∀ (s : Fin 2) (p : ℂ) (X : Finset ℂ), (∀ x∈X, ∃ z∈S, C.x z=x ∧ j z=s ∧ T.w z s.castSucc=p) → X.card≤B) :
    S.card ≤ 2*T.pins.card*B := by
  let key (h : ℂ) := (j h,T.w h (j h).castSucc)
  let K := (univ : Finset (Fin 2)) ×ˢ T.pins
  have mem (z : ℂ) (hz : z∈S) : key z∈K := mem_product.mpr ⟨mem_univ _,T.pin_mem z (hs hz) _⟩
  rw [card_eq_sum_card_fiberwise mem]; apply (sum_le_card_nsmul _ _ B ?_).trans_eq (by simp [K])
  rintro ⟨s,p⟩ _; let U := S.filter (fun z ↦ key z=(s,p))
  have spec {z} (hz : z∈U) : z∈S ∧ j z=s ∧ T.w z s.castSucc=p := by
    obtain ⟨h,e⟩ := mem_filter.mp hz; have h₁ : j z=s := congrArg Prod.fst e; have h₂ := congrArg Prod.snd e
    exact ⟨h,h₁,by simpa only [key,h₁] using h₂⟩
  have inj : Set.InjOn C.x U := fun x hx y hy eq ↦ C.graph_inj s (hs (spec hx).1) (hs (spec hy).1) (congrArg (name ∘ C.graph s) ((spec hx).2.2.trans (spec hy).2.2.symm)) eq
  change U.card≤B; rw [←card_image_of_injOn inj]; apply cost s p; intro x h; obtain ⟨z,hz,rfl⟩ := mem_image.mp h; exact ⟨z,(spec hz).1,rfl,(spec hz).2⟩

/-- Coarsening/fine addresses can be arbitrary finite types in the geometry.
Only the final uniform cut interface renumbers them. -/
def Bins.number (F : Bins T I J) : Bins T (Fin (Fintype.card I)) (Fin (Fintype.card J)) where
  part i := F.part ((Fintype.equivFin I).symm i)
  coarse i := Fintype.equivFin J (F.coarse ((Fintype.equivFin I).symm i))
  pool j := F.pool ((Fintype.equivFin J).symm j)
  sub _ := F.sub _
  disj _ _ h := F.disj _ _ ((Fintype.equivFin I).symm.injective.ne h)
  fixed i z hz := by simp; exact F.fixed _ _ hz

end
end Research104.VerticalCut
