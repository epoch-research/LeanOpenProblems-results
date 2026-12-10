import Submission.Proof.FiberPacketMotion
import Submission.Proof.FiberPacketPower

/-! # Packing the moving rows, with any one role fixed -/
namespace Audit104.FiberPacket
noncomputable section
open Finset
open scoped Classical
variable {V : Role → Type} {E : Type} [∀ r, Fintype (V r)] [Fintype E]
variable {T : Template V E} {c : Role} {p : V c → ℂ}

/-- Density-independent finite price for width `n`: at most `3n` pin
labels and `n²` edge labels, independently of the actual coordinates. -/
def price (n : ℕ) := flowerPrice 7 (3*n+n^2)

theorem slice_of_many {n : ℕ} (width : Template.Width (V := V) n) (S : Finset (Frame V E))
    (sub : (S : Set _) ⊆ T.fiber c p) (large : price n < S.card) :
    ∃ D : Slice T c p, ∀ j, D.w j ∈ S := by
  obtain ⟨f,mem,⟨F⟩⟩ := coordinate_flower (s := 7) (id : Frame V E → Frame V E) S (T.labels_le width) large
  exact ⟨⟨f,fun j ↦ sub (mem j),F⟩,mem⟩

omit [Fintype E] in
private theorem pool_le {A X : Type} [Fintype A] [DecidableEq X] (S : Finset E) (g : E → A) (f : A → X) :
    (S.image (fun e ↦ f (g e))).card ≤ Fintype.card A := by
  change (S.image (f ∘ g)).card ≤ _; rw [← image_image]; exact card_image_le.trans (card_le_univ _)

namespace Slice
variable (D : Slice T c p)

/-- The two tuples follow their *same vertex label* through all seven
frames. The pivot is one fixed physical value per edge. There is no product
of seven pool sizes and no multiplicity from parallel tuple pairs. -/
def packet (D : Slice T c p) {n : ℕ} (width : Template.Width (V := V) n) : SevenPacket E n := by
  let σ := Equiv.swap (2 : Role) c
  let a := σ 0; let b := σ 1
  have sc : σ 2 = c := Equiv.swap_apply_left ..
  have ac : a ≠ c := sc ▸ σ.injective.ne (by decide : (0:Role)≠2)
  have bc : b ≠ c := sc ▸ σ.injective.ne (by decide : (1:Role)≠2)
  have ab : a ≠ b := σ.injective.ne (by decide : (0:Role)≠1)
  let tuple (r : Role) (v : V r) (j : Fin 7) := pin (D.w j) r v
  let x (e : E) := tuple a (T.vertex a e); let y (e : E) := tuple b (T.vertex b e)
  let z (e : E) := p (T.vertex c e); let h (e : E) (j : Fin 7) := site (D.w j) e
  have readout (e : E) (j : Fin 7) : ![x e j,y e j,z e] = (fun r ↦ pin (D.w j) (σ r) (T.vertex (σ r) e)) := by
    funext r; fin_cases r
    · rfl
    · rfl
    · change p (T.vertex c e) = pin (D.w j) (σ 2) (T.vertex (σ 2) e)
      rw [sc]; exact (D.fixed j _).symm
  refine ⟨D.marks,x,y,z,h,(pool_le D.marks (T.vertex a) (tuple a)).trans (width a),(pool_le D.marks (T.vertex b) (tuple b)).trans (width b),
    (pool_le D.marks (T.vertex c) p).trans (width c),?_,?_,D.global_sites⟩
  · intro e he
    simp only [PacketStrata.Physical.Proper,PacketStrata.Physical.pin_pack,PacketStrata.Physical.hub_pack,readout]
    exact ⟨fun r j ↦ (D.proper j).unit e (σ r),fun j ↦ ((D.proper j).distinct e).comp σ.injective,
      D.varies ((D.mem_marks e).mp he),D.varies (D.endpoint_moves he ac),D.varies (D.endpoint_moves he bc)⟩
  · intro e _ t _ eq; apply T.pair a b ab
    exact Prod.ext ((D.proper 0).pins a (congrArg (fun u : (Fin 7 → ℂ) × (Fin 7 → ℂ) ↦ u.1 0) eq))
      ((D.proper 0).pins b (congrArg (fun u : (Fin 7 → ℂ) × (Fin 7 → ℂ) ↦ u.2 0) eq))

@[simp] theorem packet_rows {n : ℕ} (width : Template.Width (V := V) n) :
    (D.packet width).rows = D.marks := rfl

theorem packet_mass {q : ℝ} (hq : 0 < q) (deg : T.MinOff c (q+1)) {n : ℕ} (width : Template.Width (V := V) n) :
    q^2 ≤ (D.packet width).rows.card := by
  let σ := Equiv.swap (2 : Role) c
  have sc := Equiv.swap_apply_left (2 : Role) c
  exact D.many_marks hq deg (σ 0) (σ 1) (sc ▸ σ.injective.ne (by decide : (0:Role)≠2))
    (sc ▸ σ.injective.ne (by decide : (1:Role)≠2)) (σ.injective.ne (by decide : (0:Role)≠1))

end Slice
end
end Audit104.FiberPacket
