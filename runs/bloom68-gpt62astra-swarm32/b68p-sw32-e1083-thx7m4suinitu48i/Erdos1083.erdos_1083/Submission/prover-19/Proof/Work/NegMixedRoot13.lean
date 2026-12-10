import Submission.Proof.Work.NegConeFirst13
import Submission.Proof.Work.MixedBatch10
import Submission.Proof.Work.NegMixed20

/-! # Two coarse passes on the original finite negative-mode flag graph

The first pass has a sharp list count independent of its large nonpositive/wall fanout.
Only its mixed edges use the second blue pass. A blue list may cover many rows:
batch those rows by their original names before cutting. All discarded occurrences
are included once in the displayed capture debit. -/

noncomputable section
namespace Erdos1083.NegMixedRoot13
open Finset PolarClaims5 MixedPacket20 MixedSchedule NegRoute13 NegConeRows13
open NegConeFirst13 (Output H Pair)
open scoped Classical
variable {A B : ℕ}



private theorem decode_subset {α β : Type*} (Y : Finset α) (p : α → β) (l : Finset (Y.image p)) :
    decode Y p l ⊆ Y := filter_subset ..

section Abstract
variable {α β W τ κ : Type*} [Fintype τ] [Fintype κ] {X : Finset α} {Y : Finset β}
  {S : Finset (α × β)} {test : τ → W → ℝ} {g : W → ℝ} {q : α → W} {N : α → β → Prop}
  {short : κ → Finset β} {L S₀ : ℕ} (P : Pack X Y S test g q N short L S₀)


def mixed : Finset (α × β) := univ.biUnion fun k ↦ onRows S (P.rows (.mixed k))

theorem card_mixed : (mixed P).card = ∑ k, (onRows S (P.rows (.mixed k))).card := by
  apply card_biUnion
  intro k _ l _ hkl
  exact disjoint_left.mpr fun z hz hz' ↦ disjoint_left.mp
    (P.disjoint (fun h ↦ hkl (slot.mixed.inj h))) (mem_onRows.mp hz).2 (mem_onRows.mp hz').2

theorem mixed_sub : mixed P ⊆ S := fun _ hz ↦
  let ⟨_,_,hw⟩ := mem_biUnion.mp hz; (mem_onRows.mp hw).1


theorem rowLists (hE : S ⊆ X ×ˢ Y) (hN : ∀ z ∈ S, N z.1 z.2) :
    MixedBatch10.RowLists (mixed P) (univ.image short) := by
  intro x hx
  obtain ⟨⟨x',y'⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hz
  exact ⟨short k,mem_image_of_mem _ (mem_univ _),fun y hy ↦ P.mixed_all (mem_onRows.mp hk).2 y
    (mem_product.mp (hE (mixed_sub P hy))).2 (hN (x',y) (mixed_sub P hy))⟩

end Abstract

section Combine
variable {i : Parent A B} {G : QuadricCore.Good (QuadraticMap.associated i.A.Q)}
  {x : i.X → i.A.V} {y : i.Y → i.A.V} {c : WittChart20.Chart G (H A B)}
  {j : i.A.V ≃ₗ[ℝ] Model A B} {hA : 2 ≤ A} {hAB : A ≤ B}
  {hj : ∀ v, i.A.Q v = MixedWitt10.g (j v)} {C₁ S₀ t : ℕ} {S : Finset (Pair i)}
  {s : ScheduleData A B}


def passData (grade : NegGradeOne i.A.Q G x y) (c : WittChart20.Chart G (H A B)) : NegMixed20.Data i :=
  ⟨G,c,total x,total y, by simpa only [total_mem] using grade⟩


theorem make_bins (o : Output i c j x y hA hAB hj 2 s.U C₁ S₀ t S)
    (hS : S ⊆ (Family A B).flags i) (hr : s.Rmin ≤ i.R) :
    ∃ b : Bins (Family A B) s 2 (C₁+1) i S, ∀ z ∈ mixed o.P, ∃ a, z ∈ b.E0 a := by
  let hE := hS.trans ((Family A B).flags_sub i)
  let hN (z) (hz : z ∈ S) := (mem_flags.mp (hS hz)).2.2
  let short (k : o.lists) := decode i.Y (NegConeFirst13.site i c y) k.val
  let FF := univ.image short
  have hF : FF.card ≤ C₁*s.U^s.H :=
    card_image_le.trans (by simpa only [card_univ,Fintype.card_coe] using o.nlists)
  have hshort : ∀ l ∈ FF, s.U * l.card ≤ i.Y.card := by
    intro l hl; obtain ⟨k,_,rfl⟩ := mem_image.mp hl; exact o.short k
  have hroot : MixedBatch10.donors (mixed o.P) ⊆ i.X := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    exact (mem_product.mp (hE (mixed_sub o.P he))).1
  obtain ⟨p⟩ := MixedBatch10.exists_batches (mixed_sub o.P) FF (Nat.two_pow_pos _)
    ((card_le_card hroot).trans i.hX.size) hF hshort (rowLists o.P hE hN)
  have big : s.U^s.H ≤ i.R^A := calc
    _ ≤ s.U^s.H * s.V := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    _ = s.T^A := (s.balance hA hAB).1
    _ ≤ i.R^A := Nat.pow_le_pow_left hr _
  let b : Bins (Family A B) s 2 (C₁+1) i S :=
    ⟨p.count, p.S, p.l, p.edges, p.count_le, fun a ↦ (p.red_sub a).trans hroot,
     fun a ↦ by obtain ⟨k,_,hk⟩ := mem_image.mp (p.list_mem a); rw [← hk]; exact decode_subset ..,
     p.eligible, p.ends, p.red_load big, fun a ↦ (p.blue_load a).trans
       (i.hY.size.trans (by simp only [Nat.sub_zero]; omega))⟩
  refine ⟨b,fun z hz ↦ ?_⟩
  obtain ⟨a,ha⟩ := p.cover _ (MixedBatch10.mem_donors hz)
  exact ⟨a,(p.mem_edges a z).mpr ⟨hz,ha⟩⟩




structure Capture (i : Parent A B) (G : QuadricCore.Good (QuadraticMap.associated i.A.Q))
    (x : i.X → i.A.V) (y : i.Y → i.A.V) (grade : NegGradeOne i.A.Q G x y)
    (c : WittChart20.Chart G (H A B)) (j : i.A.V ≃ₗ[ℝ] Model A B) (hA : 2 ≤ A) (hAB : A ≤ B)
    (hj : ∀ v, i.A.Q v = MixedWitt10.g (j v)) (C₁ C₂ d S₀ t : ℕ) (s : ScheduleData A B)
    (ε η : ℝ) (S : Finset (Pair i)) where
  first : Output i c j x y hA hAB hj 2 s.U C₁ S₀ t S
  bins : Bins (Family A B) s 2 (C₁+1) i S
  second : Pass bins C₂ d ε η ((passData grade c).loc)
  retained : S.card ≤ S₀ + 2*((∑ z : first.T, (onRows S (first.P.rows (.wall z))).card) +
    (∑ k ∈ first.R.keys, (first.R.piece k).card) + second.wallEdges.card +
    ∑ k, (second.leaves k).E.card)




theorem capture (A B : ℕ) (hA : 2 ≤ A) (hAB : A ≤ B) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ (C₁ C₂ d S₀ t : ℕ) (s : ScheduleData A B),
      ∀ (i : Parent A B), s.Rmin ≤ i.R →
      ∃ (G : QuadricCore.Good (QuadraticMap.associated i.A.Q)) (x : i.X → i.A.V) (y : i.Y → i.A.V)
        (grade : NegGradeOne i.A.Q G x y) (c : WittChart20.Chart G (H A B))
        (j : i.A.V ≃ₗ[ℝ] Model A B) (hj : ∀ v, i.A.Q v = MixedWitt10.g (j v)),
        ∀ S ⊆ (Family A B).flags i, Nonempty (Capture i G x y grade c j hA hAB hj C₁ C₂ d S₀ t s ε η S) := by
  obtain ⟨C₁,primary⟩ := NegConeFirst13.from_parent A B 2 hA hAB (by decide)
  obtain ⟨C₂,d,s,_,_,secondary⟩ := NegMixed20.menu hA hAB 2 (C₁+1) hε hη
  obtain ⟨S₀,t,run⟩ := primary s.U (Nat.two_pow_pos _)
  refine ⟨C₁,C₂,d,S₀,t,s,fun i hi ↦ ?_⟩
  obtain ⟨G,x,y,hg,c,j,hj,go⟩ := run i
  refine ⟨G,x,y,hg,c,j,hj,fun S hS ↦ ?_⟩
  obtain ⟨o⟩ := go S hS
  obtain ⟨b,hc⟩ := make_bins o hS hi
  obtain ⟨p⟩ := secondary i hi (passData hg c) S hS b
  have hp := p.card_cover _ hc
  rw [card_mixed] at hp
  have h := o.account hS
  refine ⟨o,b,p,?_⟩
  change (2-1)*S.card ≤ _ at h
  simp only [Nat.reduceSubDiff,one_mul] at h
  omega

end Combine
end Erdos1083.NegMixedRoot13
