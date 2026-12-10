import Submission.LinkSelect
import Submission.LinkLift

namespace E571.Linking
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {W : Type} {k : ℕ}

/-- The two summands are disjoint even after projection to the host, since
all left vertices have tint 1 and all right vertices have tint `k+2`. -/
def linkShape (R : Reps W k) : Shape where
  V := ↥(R.paths.image left) ⊕ ↥(R.paths.image right)
  E := ↥R.paths
  color := Sum.elim (fun _ => false) (fun _ => true)
  src p := .inl ⟨left p.val, mem_image_of_mem _ p.property⟩
  dst p := .inr ⟨right p.val, mem_image_of_mem _ p.property⟩
  src_color _ := rfl
  dst_color _ := rfl
  simple := by
    intro p q he
    apply Subtype.ext; apply R.pair_unique p.property q.property
    simpa only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] using he

private def put (R : Reps W k) (a b : W) : (linkShape R).Port k → W :=
  Sum.elim (fun side => if side then b else a)
    (Sum.elim (Sum.elim Subtype.val Subtype.val) (fun ej => inside ej.1.val ej.2))

private theorem put_slot (R : Reps W k) (a b : W) (e : (linkShape R).E) (i : ℕ) (hi : i ≤ k+1) :
    put R a b ((linkShape R).slot k e i) = e.val ⟨i+1, by omega⟩ := by
  cases i with
  | zero => rfl
  | succ j =>
    by_cases hj : j < k
    · simp only [Shape.slot, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, dif_pos hj]
      rfl
    · have eq : j = k := by omega
      subst j; simp only [Shape.slot, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, lt_self_iff_false]
      rfl

/-- The link shape itself has an anchored realization, before any mounting
of the forbidden shape is considered. -/
theorem link_anchored (R : Reps W k) (G : SimpleGraph W) (a b : W) (hn : R.paths.Nonempty)
    (hp : ∀ p ∈ R.paths, IsPath G p ∧ p 0 = a ∧ p (Fin.last (k+3)) = b) :
    (linkShape R).Anchored k G := by
  let lev (w : W) := (R.tint w).val
  obtain ⟨p₀,hp₀⟩ := hn
  have ha : lev a = 0 := by
    rw [← (hp _ hp₀).2.1]; exact congrArg Fin.val (R.tinted _ hp₀ 0)
  have hb : lev b = k+3 := by
    rw [← (hp _ hp₀).2.2]; exact congrArg Fin.val (R.tinted _ hp₀ (Fin.last (k+3)))
  have hl (v : ↥(R.paths.image left)) : lev v.val = 1 := by
    obtain ⟨p,hp',he⟩ := mem_image.mp v.property
    rw [← he]; exact congrArg Fin.val (R.tinted _ hp' 1)
  have hr (v : ↥(R.paths.image right)) : lev v.val = k+2 := by
    obtain ⟨p,hp',he⟩ := mem_image.mp v.property
    rw [← he]; exact congrArg Fin.val (R.tinted _ hp' ⟨k+2,by omega⟩)
  have hi (e : ↥R.paths) (i : Fin k) : lev (inside e.val i) = i.val+2 :=
    congrArg Fin.val (R.tinted _ e.property ⟨i.val+2, by have := i.isLt; omega⟩)
  have hpriv : Function.Injective (fun ej : ↥R.paths × Fin k => inside ej.1.val ej.2) := by
    rintro ⟨e,i⟩ ⟨q,j⟩ h
    have hlev := congrArg lev h
    change lev (inside e.val i) = lev (inside q.val j) at hlev
    rw [hi,hi] at hlev
    obtain rfl : i = j := Fin.ext (by omega)
    exact Prod.ext (Subtype.ext (R.inside_unique i e.property q.property h)) rfl
  have hv : Function.Injective (Sum.elim Subtype.val Subtype.val : (linkShape R).V → W) :=
    Subtype.val_injective.sumElim Subtype.val_injective (fun v w h => by
      have := congrArg lev h; rw [hl,hr] at this; omega)
  have hinj : Function.Injective (put R a b) := by
    apply Function.Injective.sumElim
    · rintro (_|_) (_|_) h <;> simp_all
    · apply hv.sumElim hpriv
      rintro (v|w) ⟨e,i⟩ h <;> have eq := congrArg lev h <;>
        simp only [Sum.elim_inl, Sum.elim_inr, hl, hr, hi] at eq <;> have := i.isLt <;> omega
    · rintro (_|_) ((v|w)|⟨e,i⟩) h
      · change a = v.val at h
        have eq := congrArg lev h; rw [ha,hl] at eq; omega
      · change a = w.val at h
        have eq := congrArg lev h; rw [ha,hr] at eq; omega
      · change a = inside e.val i at h
        have eq := congrArg lev h; rw [ha,hi e i] at eq; omega
      · change b = v.val at h
        have eq := congrArg lev h; rw [hb,hl] at eq; omega
      · change b = w.val at h
        have eq := congrArg lev h; rw [hb,hr] at eq; omega
      · change b = inside e.val i at h
        have eq := congrArg lev h; rw [hb,hi e i] at eq; have := i.isLt; omega
  refine ⟨⟨put R a b, hinj⟩, ?_, ?_⟩
  · rintro (v|v)
    · obtain ⟨p,hp',he⟩ := mem_image.mp v.property
      change G.Adj a v.val
      rw [← he, ← (hp _ hp').2.1]; exact (hp _ hp').1.2 0
    · obtain ⟨p,hp',he⟩ := mem_image.mp v.property
      change G.Adj b v.val
      rw [← he, ← (hp _ hp').2.2]; exact ((hp _ hp').1.2 (Fin.last (k+2))).symm
  · intro e i hle
    change G.Adj (put R a b _) (put R a b _)
    rw [put_slot _ _ _ _ _ (by omega), put_slot _ _ _ _ _ (by omega)]
    exact (hp e.val e.property).1.2 ⟨i+1,by omega⟩

/-- Only branch vertices are included in the link: its order is bounded
by the sum of the two endpoint degrees. -/
theorem link_order [Fintype W] (R : Reps W k) (G : SimpleGraph W) [DecidableRel G.Adj] (a b : W)
    (hp : ∀ p ∈ R.paths, IsPath G p ∧ p 0 = a ∧ p (Fin.last (k+3)) = b) :
    Fintype.card (linkShape R).V ≤ G.degree a + G.degree b := by
  change Fintype.card (↥(R.paths.image left) ⊕ ↥(R.paths.image right)) ≤ _
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, ← G.card_neighborFinset_eq_degree,
    ← G.card_neighborFinset_eq_degree b]
  apply Nat.add_le_add <;> apply card_le_card
  · rintro v hv
    obtain ⟨p,hm,rfl⟩ := mem_image.mp hv
    apply (G.mem_neighborFinset ..).mpr
    rw [← (hp _ hm).2.1]; exact (hp _ hm).1.2 0
  · rintro v hv
    obtain ⟨p,hm,rfl⟩ := mem_image.mp hv
    apply (G.mem_neighborFinset ..).mpr
    rw [← (hp _ hm).2.2]; exact ((hp _ hm).1.2 (Fin.last (k+2))).symm

end
end E571.Linking
