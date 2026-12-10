import Submission.Proof.ThreeCarriersFlip

/-! # Comparing center flips
The equalizer below is only asserted to contain the compositum of the three
unary closures. No claim that the automorphisms commute on its algebraic
closure is needed or used. -/
namespace Audit104.ThreeCarriers
noncomputable section
open IntermediateField CarrierLift RectangleIncidence ChordDivisor
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {u s r : Fin 3 → L} {h l : L} {i j t : Fin 3}

private def commuting (a b : L ≃ₐ[k] L) : IntermediateField k L where
  carrier := {z | a (b z) = b (a z)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by change _=_ at hx hy ⊢; simp [map_add,hx,hy]
  mul_mem' {x y} hx hy := by change _=_ at hx hy ⊢; simp [map_mul,hx,hy]
  inv_mem' {x} hx := by change _=_ at hx ⊢; simp [hx]
  algebraMap_mem' c := by simp

theorem flips_commute (B : Flip k u s r h l i t j) (C : Flip k u s r h l i j t) :
    ∀ z ∈ Pure k (u i) ⊔ Pure k (u j) ⊔ Pure k (u t), B.e (C.e z) = C.e (B.e z) := by
  change Pure k (u i) ⊔ Pure k (u j) ⊔ Pure k (u t) ≤ commuting B.e C.e
  refine sup_le (sup_le ?_ ?_) ?_ <;> intro v hv <;> change B.e (C.e v) = C.e (B.e v)
  · rw [C.fixI _ hv,B.fixI _ hv,C.fixI _ hv]
  · rw [C.fixJ _ hv,C.fixJ _ ((B.keep _).mpr hv)]
  · rw [B.fixJ _ hv,B.fixJ _ ((C.keep _).mpr hv)]

private theorem decode_mem (D : IntermediateField k L) {a b c A B C : L} (ha : a∈D) (hb : b∈D) (hc : c∈D)
    (hA : A∈D) (hB : B∈D) (hC : C∈D) : decode a b c A B C ∈ D :=
  D.add_mem ha (D.div_mem (D.sub_mem (D.div_mem (D.sub_mem ha hb) (D.sub_mem hA hB))
    (D.div_mem (D.sub_mem ha hc) (D.sub_mem hA hC))) (D.sub_mem hb hc))

theorem Frame.center_in (F : Frame k u s r h l) (d : Distinct i j t) :
    let D := Pure k (u i) ⊔ Pure k (u j) ⊔ Pure k (u t); h∈D ∧ l∈D := by
  let D := Pure k (u i) ⊔ Pure k (u j) ⊔ Pure k (u t)
  have a : Pure k (u i) ≤ D := le_sup_left.trans le_sup_left
  have b : Pure k (u j) ≤ D := le_sup_right.trans le_sup_left
  have c : Pure k (u t) ≤ D := le_sup_right
  have e := decode_eq (F.distinctR.ne d.1) (F.distinctR.ne d.2.1) (F.distinctS.ne d.2.2) (F.unit i) (F.unit j) (F.unit t)
  have q (v) : (r v-l)*(s v-h)=1 := (mul_comm ..).trans (F.unit v)
  have e' := decode_eq (F.distinctS.ne d.1) (F.distinctS.ne d.2.1) (F.distinctR.ne d.2.2) (q i) (q j) (q t)
  exact ⟨e ▸ decode_mem D (a (F.pureS i)) (b (F.pureS j)) (c (F.pureS t)) (a (F.pureR i)) (b (F.pureR j)) (c (F.pureR t)),
    e' ▸ decode_mem D (a (F.pureR i)) (b (F.pureR j)) (c (F.pureR t)) (a (F.pureS i)) (b (F.pureS j)) (c (F.pureS t))⟩

private theorem common_sum (B : Flip k u s r h l i t j) (C : Flip k u s r h l i j t) {z a b c : L}
    (eq : B.e (C.e z) = C.e (B.e z)) (ha : a ∈ Pure k (u i)) (hb : B.e z=a+c-z) (hc : C.e z=a+b-z) :
    b+B.e b = c+C.e c := by
  rw [hc,map_sub,map_add,B.fixI _ ha,hb,map_sub,map_add,C.fixI _ ha,hc] at eq
  linear_combination eq

private theorem sum_rotate (p : Fin 3 → L) (d : Distinct i j t) : p 0+p 1+p 2=p i+p j+p t := by
  fin_cases i <;> fin_cases j <;> fin_cases t <;> simp [Distinct] at d <;>
    simp only [show (⟨0,by decide⟩ : Fin 3)=0 from rfl,show (⟨1,by decide⟩ : Fin 3)=1 from rfl,show (⟨2,by decide⟩ : Fin 3)=2 from rfl] <;> ac_rfl

variable [IsAlgClosed k] [CharZero k] [IsAlgClosed L]

omit [IsAlgClosed L] in
private theorem common_const (T : Trio k u) {v : L} (d : j ≠ t) (a : v ∈ Pure k (u j)) (b : v ∈ Pure k (u t)) :
    ∃ c : k, algebraMap k L c=v := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  by_contra! ne
  have hv := trans_of_nonconstant (fun c ↦ (ne c).symm)
  have eq := (pure_eq_of_mem hv a).symm.trans (pure_eq_of_mem hv b)
  exact T.independent t j d.symm (mem_acl.mp (eq ▸ (pureClock k (u j)).2))

/-- The constant sums are twice the midpoint. The remaining physical reading
cannot have both coordinates constant: that would put the flipped center in
the third unary field, and hence the original center there too. -/
theorem Frame.fourth (F : Frame k u s r h l) (st : AllStable k u) :
    let x := s 0+s 1+s 2-h; let y := r 0+r 1+r 2-l
    ∃ A B : k, OnUnit x y A B ∧ ¬ (IsAlgebraic k x ∧ IsAlgebraic k y) := by
  obtain ⟨i,j,t,d,n₁,n₂⟩ := F.pivot
  obtain ⟨C⟩ := F.flip st d n₁
  obtain ⟨B⟩ := F.flip st (show Distinct i t j from ⟨d.2.1,d.1,d.2.2.symm⟩) n₂
  have cm := flips_commute B C
  obtain ⟨inH,inL⟩ := F.center_in d
  have u₁ := common_sum B C (cm _ inH) (F.pureS i) B.moveS C.moveS
  have u₂ := common_sum B C (cm _ inL) (F.pureR i) B.moveR C.moveR
  obtain ⟨A,eA⟩ := common_const F.trio d.2.2 (u₁ ▸ (Pure k (u j)).add_mem (F.pureS j) ((B.keep _).mpr (F.pureS j)))
    ((Pure k (u t)).add_mem (F.pureS t) ((C.keep _).mpr (F.pureS t)))
  obtain ⟨D,eD⟩ := common_const F.trio d.2.2 (u₂ ▸ (Pure k (u j)).add_mem (F.pureR j) ((B.keep _).mpr (F.pureR j)))
    ((Pure k (u t)).add_mem (F.pureR t) ((C.keep _).mpr (F.pureR t)))
  dsimp only; rw [sum_rotate s d,sum_rotate r d]
  refine ⟨A,D,?_,?_⟩
  · have q := congrArg C.e (F.unit t); simp only [map_mul,map_sub,map_one,C.moveS,C.moveR] at q
    rw [OnUnit,eA,eD]; linear_combination q
  · rintro ⟨as,ar⟩
    have mem {v : L} (a : IsAlgebraic k v) : v ∈ Pure k (u t) := by
      obtain ⟨v,rfl⟩ := mem_bot.mp (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k L) ▸ mem_algebraicClosure_iff.mpr a)
      exact (Pure k (u t)).algebraMap_mem _
    apply F.rank t; constructor
    · apply (C.keep _).mp; rw [C.moveS,show s i+s j-h=s i+s j+s t-h-s t by ring]; exact (Pure k _).sub_mem (mem as) (F.pureS t)
    · apply (C.keep _).mp; rw [C.moveR,show r i+r j-l=r i+r j+r t-l-r t by ring]; exact (Pure k _).sub_mem (mem ar) (F.pureR t)

end
end Audit104.ThreeCarriers
