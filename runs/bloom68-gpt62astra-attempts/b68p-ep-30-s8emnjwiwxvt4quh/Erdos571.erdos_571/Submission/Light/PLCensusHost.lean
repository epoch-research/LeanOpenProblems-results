import Submission.Light.PLThree

/-! # Pruning but retaining linearly many possible first hubs on the prescribed side -/
namespace PP.PL
open Finset SimpleGraph Filter
noncomputable section
open Classical

local instance censusHostFinDecEq {n : ℕ} : DecidableEq (Fin n) := fun _ _ => propDecidable _

private def insideArcs {V : Type} [Fintype V] (G : SimpleGraph V) (col : V→Bool) (b : Bool) (U : Finset V) :=
  (arc G col b).filter (fun e => e.1∈U ∧ e.2∈U)

private theorem drop_arc {V : Type} [Fintype V] (G : SimpleGraph V) (col : V→Bool) (b : Bool) (U : Finset V) (v : V) :
    (insideArcs G col b U).card ≤ (insideArcs G col b (U.erase v)).card + 2*(G.neighborFinset v ∩ U).card := by
  let A := insideArcs G col b U
  let L := A.filter fun p => p.1=v
  let R := A.filter fun p => p.2=v
  have hf p (hp : p∈A) : G.Adj p.1 p.2 ∧ p.1∈U ∧ p.2∈U := ⟨(mem_filter.mp (mem_filter.mp hp).1).2.2,(mem_filter.mp hp).2⟩
  have hl : L.card ≤ (G.neighborFinset v ∩ U).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro p h; obtain ⟨hh,hh'⟩ := mem_filter.mp h; exact mem_inter.mpr ⟨hh' ▸ (G.mem_neighborFinset ..).mpr (hf p hh).1,(hf p hh).2.2⟩
    · intro p hp q hq e; exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e
  have hr : R.card ≤ (G.neighborFinset v ∩ U).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p h; obtain ⟨hh,hh'⟩ := mem_filter.mp h; exact mem_inter.mpr ⟨hh' ▸ (G.mem_neighborFinset ..).mpr (hf p hh).1.symm,(hf p hh).2.1⟩
    · intro p hp q hq e; exact Prod.ext e ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have h : A⊆insideArcs G col b (U.erase v) ∪ (L∪R) := by
    intro p hp; obtain ⟨ha,hu,hv⟩ := mem_filter.mp hp
    simp [insideArcs,L,R,hp,ha,hu,hv]; tauto
  have := (card_le_card h).trans (card_union_le ..); have := card_union_le L R
  change A.card ≤ _; omega

/-- With q at most one sixteenth of d/L, maximizing surviving arcs less a
vertex charge gives minimum internal degree ≥2q *and* first-side mass ≥n/(2LK).
No condition on isolated vertices of the original host is needed. -/
theorem thick {K : ℕ} (w : Host K) {L q : ℕ} (hd : 0<w.d) (small : 16*L*q≤w.d)
    (dens : w.n*w.d ≤ L*w.G.edgeFinset.card) : ∃ U : Finset (Fin w.n),
    w.n ≤ (2*L*K)*(U.filter (fun v => w.col v=w.b)).card ∧ ∀ v∈U, 2*q ≤ (w.G.neighborFinset v∩U).card := by
  let E := insideArcs w.G w.col w.b
  let sc (U : Finset (Fin w.n)) : ℤ := (E U).card - (4*q*U.card :ℕ)
  obtain ⟨U,_,hU⟩ := exists_max_image univ sc univ_nonempty
  have opt (A : Finset (Fin w.n)) : (E A).card+4*q*U.card ≤ (E U).card+4*q*A.card := by
    have h := hU A (mem_univ _); change ((E A).card:ℤ)-(4*q*A.card:ℕ) ≤ ((E U).card:ℤ)-(4*q*U.card:ℕ) at h
    exact_mod_cast (show ((E A).card:ℤ)+(4*q*U.card:ℕ) ≤ (E U).card+(4*q*A.card:ℕ) by linarith)
  have hE : (E univ).card=w.G.edgeFinset.card := by
    simp [E,insideArcs,arc_eq _ _ _ w.proper]
  have hu := opt univ; rw [hE,card_univ,Fintype.card_fin] at hu
  have hc : w.n*w.d ≤ 2*L*(E U).card := by
    have h₁ := Nat.mul_le_mul_left L ((Nat.le_add_right _ _).trans hu); have h₂ := Nat.mul_le_mul_left w.n small
    nlinarith only [h₁,h₂,dens]
  let A := U.filter (fun v => w.col v=w.b)
  have he : (E U).card ≤ A.card*(K*w.d) := by
    have hh : (↑(E U):Set (Fin w.n×Fin w.n)).MapsTo Prod.fst A := by
      intro p hp; obtain ⟨ha,hx,hy⟩ := mem_filter.mp hp; exact mem_filter.mpr ⟨hx,(mem_filter.mp ha).2.1⟩
    rw [card_eq_sum_card_fiberwise hh]; apply sum_le_card_nsmul; intro x _
    apply le_trans _ (w.deg x); rw [← card_neighborFinset_eq_degree]
    apply card_le_card_of_injOn Prod.snd
    · intro p hp; obtain ⟨hp',e⟩ := mem_filter.mp hp
      exact e ▸ (w.G.mem_neighborFinset ..).mpr (mem_filter.mp (mem_filter.mp hp').1).2.2
    · intro p hp r hr h; exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm) h
  refine ⟨U,Nat.le_of_mul_le_mul_right (c := w.d) (by simpa [A,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hc.trans (Nat.mul_le_mul_left (2*L) he)) hd,?_⟩
  intro v hv; have h₁ := opt (U.erase v); have h₂ := drop_arc w.G w.col w.b U v
  change (E U).card ≤ (E (U.erase v)).card + 2*(w.G.neighborFinset v∩U).card at h₂
  have hh := card_erase_add_one hv; rw [← hh,mul_add,mul_one] at h₁; omega

end
end PP.PL
