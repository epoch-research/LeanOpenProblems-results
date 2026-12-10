import Submission.Proof.Work.HamModel

/-! # Telescoping jumps along a normal pencil -/

namespace HamCut

open Finset

variable {α : Type*}

/-- The labels already crossed just before the crossing at `z`. -/
private def prior {β : Type*} [LinearOrder β] (r : α → β) (I : Finset α) (z : α) : Finset α :=
  I.filter fun x => r x < r z

/-- At distinct crossings, summing the two adjacent chamber values cancels all but
    the initial and final chambers in characteristic two. -/
private theorem sum_crossings {β : Type*} [LinearOrder β] [DecidableEq α]
    (r : α → β) (G : Finset α → ZMod 2) (I : Finset α) (hinj : Set.InjOn r I) :
    ∑ z ∈ I, (G (prior r I z) + G (insert z (prior r I z))) = G ∅ + G I := by
  revert hinj
  induction I using Finset.induction_on_max_value r with
  | empty => simp [CharTwo.add_self_eq_zero]
  | insert a I ha hle ih =>
    intro hinj
    have hlt (x : α) (hx : x ∈ I) : r x < r a :=
      (hle x hx).lt_of_ne fun h => ha (hinj (mem_insert_of_mem hx) (mem_insert_self a I) h ▸ hx)
    have hlast : prior r (insert a I) a = I := by
      simp [prior, filter_insert, filter_eq_self.mpr hlt]
    have hprev (x : α) (hx : x ∈ I) : prior r (insert a I) x = prior r I x := by
      simp [prior, filter_insert, not_lt_of_ge (hle x hx)]
    have hs : (∑ z ∈ I, (G (prior r (insert a I) z) + G (insert z (prior r (insert a I) z)))) =
        ∑ z ∈ I, (G (prior r I z) + G (insert z (prior r I z))) :=
      sum_congr rfl fun z hz => by rw [hprev z hz]
    rw [sum_insert ha, hlast, hs, ih (hinj.mono (by exact_mod_cast subset_insert a I))]
    calc
      _ = G ∅ + G (insert a I) + (G I + G I) := by ac_rfl
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

private lemma sg_pos_factor {c : ℝ} (hc : 0 < c) (x : ℝ) : sg (c * x) = sg x := by
  simp [sg, mul_neg_iff, hc, hc.not_gt]

private lemma sg_neg_factor {c : ℝ} (hc : c < 0) (x : ℝ) : sg (c * x) = -sg x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos := mul_pos_of_neg_of_neg hc hx
    simp [sg, hx, hpos, hpos.not_gt]
  · simp [sg]
  · simp [sg, hx, hx.not_gt, mul_neg_of_neg_of_pos hc hx]

private lemma sg_of_nonzero {x : ℝ} (hx : x ≠ 0) : sg x = -1 ∨ sg x = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact Or.inl (by simp [sg, h])
  · exact Or.inr (by simp [sg, h, h.not_gt])

private lemma jump_global_neg (F : (α → ℤ) → ZMod 2) (hF : ∀ s, F (-s) = F s)
    (s : α → ℤ) (z : α) : jump F (-s) z = jump F s z := by
  classical
  have hu (k : ℤ) : Function.update (-s) z k = -(Function.update s z (-k)) := by
    funext x
    by_cases hx : x = z <;> simp [hx]
  simp [jump, hu, hF, add_comm]

/-- The orientation used to choose the frame normal does not affect an even mask's jump. -/
private theorem jump_at_normal {m : ℕ} [Fintype α] {v : α → Coeff m} (hv : GenPos v)
    {S : Finset α} (hS : S.card = m) (F : (α → ℤ) → ZMod 2) (hF : ∀ s, F (-s) = F s)
    {h : Coeff m} (hh : h ≠ 0) (hvan : ∀ a ∈ S, dotH (v a) h = 0) (z : α) :
    jump F (nsign v S) z = jump F (fun x => sg (dotH (v x) h)) z := by
  obtain ⟨hn, hnvan⟩ := normal_spec v hS.le
  obtain ⟨c, hc, he⟩ := frame_normals_proportional hv hS hh hn hvan hnvan
  have heval (x : α) : dotH (v x) (normal v S) = c * dotH (v x) h := by
    rw [he]
    change v x ⬝ᵥ (c • h) = c * (v x ⬝ᵥ h)
    rw [dotProduct_smul, smul_eq_mul]
  rcases lt_or_gt_of_ne hc with hc | hc
  · have hs : nsign v S = -(fun x => sg (dotH (v x) h)) := by
      funext x
      simp only [nsign, heval, sg_neg_factor hc, Pi.neg_apply]
    rw [hs, jump_global_neg F hF]
  · have hs : nsign v S = fun x => sg (dotH (v x) h) := by
      funext x
      simp only [nsign, heval, sg_pos_factor hc]
    rw [hs]

/-- Given the signs `d` at positive infinity, the current sign is `d` on crossed labels
    and `-d` on the rest. -/
private def chamber [DecidableEq α] (d : α → ℤ) (J : Finset α) (x : α) : ℤ :=
  if x ∈ J then d x else -d x

private theorem jump_to_chambers [DecidableEq α] (F : (α → ℤ) → ZMod 2)
    (s d : α → ℤ) (J : Finset α) (z : α) (hz : z ∉ J) (hd : d z = -1 ∨ d z = 1)
    (hoff : ∀ x, x ≠ z → s x = chamber d J x) :
    jump F s z = F (chamber d J) + F (chamber d (insert z J)) := by
  classical
  have hlo : Function.update s z (-d z) = chamber d J := by
    funext x
    rcases eq_or_ne x z with rfl | hx
    · simp [chamber, hz]
    · simpa [hx] using hoff x hx
  have hhi : Function.update s z (d z) = chamber d (insert z J) := by
    funext x
    rcases eq_or_ne x z with rfl | hx
    · simp [chamber]
    · simpa [chamber, hx] using hoff x hx
  calc
    jump F s z = F (Function.update s z (-d z)) + F (Function.update s z (d z)) := by
      unfold jump
      rw [Subsingleton.elim (fun a b : α => Classical.propDecidable (a = b)) ‹DecidableEq α›]
      rcases hd with hd | hd <;> simp [hd, add_comm]
    _ = _ := by rw [hlo, hhi]

/-- Sweeping a pencil through the codimension-one subframe `p` gives zero total jump
    for any globally sign-invariant function with values in `ZMod 2`. -/
theorem pencil_jump_sum {m : ℕ} [Fintype α] [DecidableEq α] (v : α → Coeff m) (hv : GenPos v)
    (p : Finset α) (hp : p.card + 1 = m) (F : (α → ℤ) → ZMod 2) (hF : ∀ s, F (-s) = F s) :
    ∑ z ∈ (univ \ p), jump F (nsign v (insert z p)) z = 0 := by
  classical
  obtain ⟨u, w, _, hbase, hslope, hinj, hroot⟩ := exists_pencil v hv p univ hp
  let I : Finset α := univ \ p
  let r : α → ℝ := pencilRoot v u w
  let d : α → ℤ := fun x => sg (dotH (v x) w)
  have hI (x : α) : x ∈ I ↔ x ∉ p := by simp [I]
  have hr : Set.InjOn r (I : Set α) := by simpa only [r, I, coe_sdiff] using hinj
  have htrans (x : α) (hx : x ∈ I) : dotH (v x) w ≠ 0 := hslope x (mem_univ x) ((hI x).mp hx)
  have hfixed (x : α) (hx : x ∈ p) : d x = 0 := by simp [d, (hbase x hx).2, sg]
  have hj (z : α) (hz : z ∈ I) : jump F (nsign v (insert z p)) z =
      F (chamber d (prior r I z)) + F (chamber d (insert z (prior r I z))) := by
    have hzp := (hI z).mp hz
    have hcard : (insert z p).card = m := by rw [card_insert_of_notMem hzp, hp]
    obtain ⟨hn, hvan⟩ := hroot z (mem_univ z) hzp
    rw [jump_at_normal hv hcard F hF hn hvan z]
    apply jump_to_chambers F _ d (prior r I z) z (by simp [prior]) (sg_of_nonzero (htrans z hz))
    intro x hxz
    by_cases hx : x ∈ I
    · have hne : r x ≠ r z := fun he => hxz (hr hx hz he)
      change sg (dotH (v x) (u + r z • w)) = _
      rw [dotH_pencil_factor v u w x (r z) (htrans x hx)]
      change sg ((r z - r x) * dotH (v x) w) = _
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [chamber, prior, hx, hlt, sg_pos_factor (sub_pos.mpr hlt), d]
      · simp [chamber, prior, hx, hgt.not_gt, sg_neg_factor (sub_neg.mpr hgt), d]
    · have hxp : x ∈ p := by simpa [I] using hx
      simp [hvan x (mem_insert_of_mem hxp), chamber, prior, hx, hfixed x hxp, sg]
  have hend : chamber d I = -(chamber d ∅) := by
    funext x
    by_cases hx : x ∈ I
    · simp [chamber, hx]
    · have hxp : x ∈ p := by simpa [I] using hx
      simp [chamber, hx, hfixed x hxp]
  calc
    _ = ∑ z ∈ I, (F (chamber d (prior r I z)) + F (chamber d (insert z (prior r I z)))) :=
      sum_congr rfl hj
    _ = F (chamber d ∅) + F (chamber d I) := sum_crossings r (fun J => F (chamber d J)) I hr
    _ = 0 := by rw [hend, hF, CharTwo.add_self_eq_zero]

end HamCut
