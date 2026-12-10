import Submission.GuardedCell
import Submission.RadixDP

/-! # Decomposing digit DP rows into physical fibers

The tag pair runs over a graph of size `K`, which is a disjoint union of two
ordinary integer-sum classes (including when the incoming carry exceeds the target).
A free physical partner is unique, so one-sided masks give exact row counts. -/

noncomputable section
namespace Erdos66.GuardedCell
open Finset Radix

variable {K M : ℕ}

lemma residue_iff_mate (h i j : Fin K) (b : Bit) :
    (i.val+j.val+b.val) % K = h.val ↔ j = mate h i b := by
  constructor
  · intro e
    apply (mate_unique (q := bitQuot i.isLt j.isLt b) ?_).1
    rw [←e]; exact (Nat.mod_add_div _ _).symm
  · rintro rfl
    rw [mate_eq]; exact join_mod h.isLt _

/-- The `K` compatible ordered label pairs for a fixed tag entry. -/
def tagPairs (h : Fin K) (b : Bit) : Finset (Fin K × Fin K) :=
  univ.filter fun ij => (ij.1.val + ij.2.val + b.val) % K = h.val

@[simp] lemma mem_tagPairs {h i j : Fin K} {b : Bit} :
    (i,j) ∈ tagPairs h b ↔ (i.val+j.val+b.val) % K = h.val := by simp [tagPairs]

lemma tagPairs_card (h : Fin K) (b : Bit) : (tagPairs h b).card = K := by
  classical
  have eq : tagPairs h b = univ.image fun i : Fin K => (i, mate h i b) := by
    ext ⟨i,j⟩
    rw [mem_tagPairs, residue_iff_mate]; constructor
    · rintro rfl; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    · rintro hj; obtain ⟨u,_,e⟩ := mem_image.mp hj
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; rfl
  rw [eq, card_image_of_injective _ (fun i j e => congrArg Prod.fst e)]; simp

/-- Tag residue of the sum *before* adding the incoming bit. -/
def baseLabel (h : Fin K) (b : Bit) := mate h ⟨0,h.pos⟩ b

lemma tagPairs_eq_union (h : Fin K) (b : Bit) :
    tagPairs h b = RawMask.pairs K (baseLabel h b).val ∪ RawMask.pairs K ((baseLabel h b).val+K) := by
  let v := baseLabel h b
  have hv : (v.val + b.val) % K = h.val := by
    simpa only [Fin.val_mk, zero_add] using (residue_iff_mate h ⟨0,h.pos⟩ v b).2 rfl
  ext ⟨i,j⟩
  simp only [mem_tagPairs, mem_union, RawMask.pairs, mem_filter, mem_univ, true_and]
  change _ ↔ i.val+j.val = v.val ∨ i.val+j.val = v.val + K
  constructor
  · intro e
    have ha := Nat.ModEq.add_right_cancel' b.val (show i.val+j.val+b.val ≡ v.val+b.val [MOD K] from e.trans hv.symm)
    have E : (i.val+j.val)%K = v.val := Eq.trans ha (Nat.mod_eq_of_lt v.isLt)
    have H : (i.val+j.val)/K < 2 := Nat.div_lt_of_lt_mul (by have := i.isLt; have := j.isLt; omega)
    have D := Nat.mod_add_div (i.val+j.val) K
    rw [E] at D
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ H) with E'|E'
    · left; simpa only [E',mul_zero,add_zero] using D.symm
    · right; simpa only [E',mul_one] using D.symm
  · intro e
    have ha : i.val+j.val ≡ v.val [MOD K] := by
      rcases e with e|e <;> unfold Nat.ModEq <;> simp [e]
    exact Eq.trans (ha.add_right b.val) hv

lemma labelClasses_disjoint (h : Fin K) (b : Bit) :
    Disjoint (RawMask.pairs K (baseLabel h b).val) (RawMask.pairs K ((baseLabel h b).val+K)) := by
  apply disjoint_left.mpr
  intro ij h₁ h₂
  have e₁ := (mem_filter.mp h₁).2
  have e₂ := (mem_filter.mp h₂).2
  have := h.pos
  omega

/-- Physical pairs at two fixed labels, for arbitrary (possibly one-sided) DP masks. -/
def physPairs (M : ℕ) (P Q : ℕ → Prop) (z b : ℕ) : Finset (ℕ × ℕ) := by
  classical exact ((range M) ×ˢ (range M)).filter fun de =>
    (de.1+de.2+b)%M = z ∧ P de.1 ∧ Q de.2

@[simp] lemma mem_physPairs {P Q : ℕ → Prop} {z b d e : ℕ} :
    (d,e) ∈ physPairs M P Q z b ↔ d<M ∧ e<M ∧ (d+e+b)%M=z ∧ P d ∧ Q e := by
  classical simp [physPairs, and_assoc]

private lemma mem_row {P Q : ℕ → ℕ → Prop} {h z b c : ℕ} {w : Quad K M} :
    w ∈ rowSet K M P Q h z b c ↔ (w.x.val+w.x'.val+b)%K=h ∧ (w.y.val+w.y'.val+c)%M=z ∧
      P w.x w.y ∧ Q w.x' w.y' := by
  classical
  unfold rowSet
  constructor
  · intro H; exact (mem_filter.mp H).2
  · intro H; exact mem_filter.mpr ⟨mem_univ _, H⟩

/-- Outgoing carries unrestricted, exactly as in the DP. -/
theorem rowCount_eq_tagSum (P Q : ℕ → ℕ → Prop) (h : Fin K) (b : Bit) (z c : ℕ) :
    rowCount K M P Q h z b c =
      ∑ ij ∈ tagPairs h b, (physPairs M (P ij.1) (Q ij.2) z c).card := by
  classical
  let U := rowSet K M P Q h z b c
  let labels (w : Quad K M) := (w.x,w.x')
  have hm : Set.MapsTo labels ↑U ↑(tagPairs h b) := fun w hw => mem_tagPairs.2 (mem_row.1 hw).1
  calc
    _ = ∑ ij ∈ tagPairs h b, (U.filter fun w => labels w = ij).card := card_eq_sum_card_fiberwise hm
    _ = _ := by
      apply sum_congr rfl
      rintro ⟨i,j⟩ hij
      apply card_bij (fun w _ => (w.y.val,w.y'.val))
      · intro w hw
        obtain ⟨hw, eq⟩ := mem_filter.mp hw
        obtain ⟨_, hd, hP, hQ⟩ := mem_row.mp hw
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact mem_physPairs.mpr ⟨w.y.isLt,w.y'.isLt,hd,hP,hQ⟩
      · intro w hw v hv eq
        have e := (mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm
        exact Quad.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
          (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
      · rintro ⟨d,e⟩ hde
        obtain ⟨hd,he,ht,hP,hQ⟩ := mem_physPairs.mp hde
        let w : Quad K M := ⟨i,j,⟨d,hd⟩,⟨e,he⟩⟩
        exact ⟨w,mem_filter.mpr ⟨mem_row.mpr ⟨mem_tagPairs.mp hij,ht,hP,hQ⟩,rfl⟩,rfl⟩

lemma rowCount_eq_fiberSum (A : Geom.Layout) (f : ℕ) (h : Fin (A.K f)) (b : Bit) (z c : ℕ) :
    rowCount (A.K f) (A.M f) (A.allowed f) (A.allowed f) h z b c =
      ∑ ij ∈ tagPairs h b, (A.fiber f ij.1 ij.2 z c).card := rowCount_eq_tagSum ..

open Classical in
lemma rowCount_extra_eq (A : Geom.Layout) (E : ℕ → ℕ → Prop) (f : ℕ) (h : Fin (A.K f)) (b : Bit) (z c : ℕ) :
    rowCount (A.K f) (A.M f) (fun i d => A.allowed f i d ∧ E i d) (A.allowed f) h z b c =
      ∑ ij ∈ tagPairs h b, ((A.fiber f ij.1 ij.2 z c).filter fun de => E ij.1 de.1).card := by
  rw [rowCount_eq_tagSum]
  apply sum_congr rfl
  intro ij _
  congr 1
  ext ⟨d,e⟩; simp [Geom.Layout.mem_fiber, and_assoc, and_left_comm, and_comm]

open Classical in
private lemma physPairs_free (P : ℕ → Prop) (z : Fin M) (b : Bit) :
    (physPairs M P (fun _ => True) z b).card = (univ.filter fun d : Fin M => P d).card := by
  refine card_bij' (fun de h => (⟨de.1,(mem_physPairs.mp h).1⟩ : Fin M))
    (fun d _ => (d.val,(mate z d b).val)) ?_ ?_ ?_ ?_
  · intro de h; exact mem_filter.mpr ⟨mem_univ _,(mem_physPairs.mp h).2.2.2.1⟩
  · intro d hd; exact mem_physPairs.mpr ⟨d.isLt,(mate z d b).isLt,(residue_iff_mate z d _ b).2 rfl,(mem_filter.mp hd).2,trivial⟩
  · rintro ⟨d,e⟩ h
    obtain ⟨hd,he,hs,_⟩ := mem_physPairs.mp h
    have heq := (residue_iff_mate z ⟨d,hd⟩ ⟨e,he⟩ b).1 hs
    exact Prod.ext rfl (congrArg Fin.val heq.symm)
  · intro d _; rfl

private lemma physPairs_swap (P Q : ℕ → Prop) (z b : ℕ) :
    (physPairs M P Q z b).card = (physPairs M Q P z b).card := by
  apply card_equiv (Equiv.prodComm _ _)
  rintro ⟨d,e⟩; simp [add_comm d e, and_comm, and_left_comm, and_assoc]

variable (F : Family) (lo hi stage : ℕ → ℕ)

open Classical in
/-- An active physical mask contains one ordinate for each abscissa and both free repeats. -/
theorem allowed_card (f i : ℕ) :
    let A := layout F lo hi stage
    (univ.filter fun d : Fin (A.M f) => A.allowed f i d).card = F.p f * (F.R f)^2 := by
  intro A
  let D (d : Fin (A.M f)) := unpack (F.p f) _ (F.hR f) d.val
  let mk (u : ZMod (F.p f) × Fin (F.R f) × Fin (F.R f)) : Dig (F.p f) (F.R f) :=
    ⟨u.1,u.2.1,ordinate (F.seed f) (tag F f i) u.1,u.2.2⟩
  calc
    _ = (univ : Finset (ZMod (F.p f) × Fin (F.R f) × Fin (F.R f))).card := by
      apply card_bij' (fun d _ => ((D d).x,(D d).hx,(D d).hy))
        (fun u _ => (⟨(mk u).pack,(mk u).pack_lt⟩ : Fin (A.M f))) (fun _ _ => mem_univ _)
      · intro u _; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
        change mask _ _ (unpack _ _ _ (mk u).pack); rw [unpack_pack]; rfl
      · intro d hd
        have he : mk ((D d).x,(D d).hx,(D d).hy) = D d :=
          Dig.ext rfl rfl (mem_filter.mp hd).2.symm rfl
        exact Fin.ext ((congrArg Dig.pack he).trans (pack_unpack _ d.isLt))
      · intro u _; simp [D, unpack_pack, mk]
    _ = _ := by simp [ZMod.card, pow_two]

/-- Both endpoint tests are vacuous. -/
theorem rowCount_free (f h z b1 b2 : ℕ) (hh : h < F.K f) (hz : z < (layout F lo hi stage).M f)
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) :
    let A := layout F lo hi stage
    rowCount (A.K f) (A.M f) (fun _ _ => True) (fun _ _ => True) h z b1 b2 = F.K f * A.M f := by
  intro A
  let u : Fin (F.K f) := ⟨h,hh⟩; let t : Fin (A.M f) := ⟨z,hz⟩
  let b : Bit := ⟨b1,by omega⟩; let c : Bit := ⟨b2,by omega⟩
  change rowCount (F.K f) (A.M f) (fun _ _ => True) (fun _ _ => True) u t b c = _
  rw [rowCount_eq_tagSum (h := u) (b := b)]
  simp [physPairs_free (fun _ => True) t c, tagPairs_card]

/-- Only the first endpoint is masked. -/
theorem rowCount_left (f h z b1 b2 : ℕ) (hh : h < F.K f) (hz : z < (layout F lo hi stage).M f)
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) :
    let A := layout F lo hi stage
    rowCount (A.K f) (A.M f) (A.allowed f) (fun _ _ => True) h z b1 b2 = F.K f * F.p f * (F.R f)^2 := by
  classical
  intro A
  let u : Fin (F.K f) := ⟨h,hh⟩; let t : Fin (A.M f) := ⟨z,hz⟩
  let b : Bit := ⟨b1,by omega⟩; let c : Bit := ⟨b2,by omega⟩
  change rowCount (F.K f) (A.M f) (A.allowed f) (fun _ _ => True) u t b c = _
  rw [rowCount_eq_tagSum (h := u) (b := b)]
  have E (i : ℕ) := (physPairs_free (A.allowed f i) t c).trans (allowed_card F lo hi stage f i)
  simp [E, tagPairs_card, mul_assoc]

/-- Only the second endpoint is masked. -/
theorem rowCount_right (f h z b1 b2 : ℕ) (hh : h < F.K f) (hz : z < (layout F lo hi stage).M f)
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) :
    let A := layout F lo hi stage
    rowCount (A.K f) (A.M f) (fun _ _ => True) (A.allowed f) h z b1 b2 = F.K f * F.p f * (F.R f)^2 := by
  classical
  intro A
  let u : Fin (F.K f) := ⟨h,hh⟩; let t : Fin (A.M f) := ⟨z,hz⟩
  let b : Bit := ⟨b1,by omega⟩; let c : Bit := ⟨b2,by omega⟩
  change rowCount (F.K f) (A.M f) (fun _ _ => True) (A.allowed f) u t b c = _
  rw [rowCount_eq_tagSum (h := u) (b := b)]
  have E (i : ℕ) := (physPairs_swap (M := A.M f) (fun _ => True) (A.allowed f i) t c).trans
    ((physPairs_free (A.allowed f i) t c).trans (allowed_card F lo hi stage f i))
  simp [E, tagPairs_card, mul_assoc]

end Erdos66.GuardedCell
