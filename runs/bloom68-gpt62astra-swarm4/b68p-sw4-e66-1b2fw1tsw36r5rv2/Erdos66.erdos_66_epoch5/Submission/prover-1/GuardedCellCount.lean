import Submission.GuardedCellFiber

/-! Fixed-code multiplicity and the mass of actual failures of `Geom.Layout.reg`. -/
noncomputable section
namespace Erdos66.GuardedCell
open Finset
variable {p K R L EB : ℕ} {ED : ℝ} [Fact p.Prime]
namespace Query
variable (Q : Query p K R) (S : RawMask.Seed p K L EB ED)

def leftCode (w : Ticket R) := digitCode S Q.i (Q.a S w)
def codeClass (α : ℕ) := (Q.tickets S).filter fun w => Q.leftCode S w = α

lemma eq_parts {w v : Ticket R} (h : Q.leftCode S w = Q.leftCode S v) :
    w.2.1 = v.2.1 ∧ w.2.2 = v.2.2 ∧ S.col Q.i (Q.x₁ S w.1) = S.col Q.i (Q.x₁ S v.1) := by
  obtain ⟨a,b,c⟩ := keyCode_eq.1 h
  exact ⟨Fin.ext a,Fin.ext b,Fin.ext c⟩

lemma class_le_four (α : ℕ) : (Q.codeClass S α).card ≤ 4 := by
  have h : Set.InjOn Prod.fst (Q.codeClass S α : Set (Ticket R)) := by
    intro w hw v hv eq
    obtain ⟨hx,hy,_⟩ := Q.eq_parts S ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm)
    exact Prod.ext eq (Prod.ext hx hy)
  simpa using card_le_card_of_injOn Prod.fst (t := (univ : Finset (Bit × Bit)))
    (fun _ _ => mem_univ _) h

/-- The two raw pencils whose first endpoint may fail to split. -/
def BadLabel : Prop := ∃ g : Bit, ¬Set.InjOn (S.col Q.i) ↑(Q.roots S g)

lemma class_le_one {w : Ticket R} (hw : Q.valid S w) (hH : w.2.1 ≠ Q.T.hx)
    (hgood : ¬Q.BadLabel S) : (Q.codeClass S (Q.leftCode S w)).card ≤ 1 := by
  have unique (v : Ticket R) (hv : v ∈ Q.codeClass S (Q.leftCode S w)) : v = w := by
    obtain ⟨ht,eq⟩ := mem_filter.mp hv
    have hv' := (Q.mem_tickets S).mp ht
    obtain ⟨hx,hy,hcol⟩ := Q.eq_parts S eq
    have hg : v.1.1 = w.1.1 := by
      rw [←hv'.2, ←hw.2, hx]; exact bump_fixed hH _ _
    have hs : Set.InjOn (S.col Q.i) ↑(Q.roots S w.1.1) := by
      by_contra hn; exact hgood ⟨_,hn⟩
    have hx' : Q.x₁ S v.1 = Q.x₁ S w.1 := hs (hg ▸ Q.rawX_mem S hv'.1) (Q.rawX_mem S hw.1) hcol
    refine Prod.ext (Prod.ext hg ?_) (Prod.ext hx hy)
    apply Q.rawX_inj S (hg ▸ hv'.1) hw.1
    simpa only [x₁,hg] using hx'
  exact card_le_one.mpr fun a ha b hb => (unique a ha).trans (unique b hb).symm

end Query

variable (F : Family) (lo hi stage : ℕ → ℕ)

private theorem class_card (f i j : ℕ) (T : Dig (F.p f) (F.R f)) (c : Bit) (α : ℕ) :
    let A := layout F lo hi stage
    let Q : Query _ _ _ := ⟨tag F f i,tag F f j,T,c⟩
    ((A.fiber f i j T.pack c).filter fun z => A.code f i z.1 = α).card =
      (Q.codeClass (F.seed f) α).card := by
  classical
  intro A Q
  have E (w : Ticket (F.R f)) : A.code f i (Q.values (F.seed f) w).1 = Q.leftCode (F.seed f) w := by
    change digitCode _ _ (unpack _ _ _ (Q.a _ _).pack) = _
    rw [unpack_pack]; rfl
  rw [fiber_eq, filter_image]
  change (((Q.tickets (F.seed f)).filter fun w => A.code f i (Q.values (F.seed f) w).1 = α).image (Q.values (F.seed f))).card = _
  simp only [E]
  exact card_image_of_injOn ((Q.values_inj _ (F.hR f)).mono (filter_subset _ _))

lemma fiber_empty_of_ge {A : Geom.Layout} {f i j t c : ℕ} (ht : A.M f ≤ t) :
    A.fiber f i j t c = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨d,e⟩ h
  exact ((Geom.Layout.mem_fiber.mp h).2.2.1 ▸ Nat.mod_lt (d+e+c) (A.hM f)).not_ge ht

/-- At most four **pairs** in a physical fiber, with only the first code fixed. -/
theorem degree_le_four (f i j t c α : ℕ) (hc : c ≤ 1) :
    let A := layout F lo hi stage
    ((A.fiber f i j t c).filter fun z => A.code f i z.1 = α).card ≤ 4 := by
  intro A
  by_cases ht : t < A.M f
  · let T := unpack (F.p f) (F.R f) (F.hR f) t
    let b : Bit := ⟨c,by omega⟩
    let Q : Query _ _ _ := ⟨tag F f i,tag F f j,T,b⟩
    have h := (class_card F lo hi stage f i j T b α).le.trans (Q.class_le_four _ α)
    simpa only [T,pack_unpack _ ht] using h
  · simp [fiber_empty_of_ge (le_of_not_gt ht)]

/-- Actual ordered incidences rejected by the first-endpoint regularity test. -/
def irregularCount (A : Geom.Layout) (f i j t c : ℕ) : ℕ := by
  classical exact ((A.fiber f i j t c).filter fun z => ¬A.reg f i j t c (A.code f i z.1)).card

open Classical in
/-- Per-label bound for weighting: away from the bad raw pencils only the one
first-repeat boundary can contribute. -/
theorem irregularCount_le_guard (f i j : ℕ) (T : Dig (F.p f) (F.R f)) (c : Bit) :
    let Q : Query _ _ _ := ⟨tag F f i,tag F f j,T,c⟩
    irregularCount (layout F lo hi stage) f i j T.pack c ≤
      (if Q.BadLabel (F.seed f) then 4*(F.R f)^2 else 0) + 4*F.R f := by
  intro Q
  let A := layout F lo hi stage
  let S := F.seed f
  change irregularCount A f i j T.pack c ≤ (if Q.BadLabel S then 4*(F.R f)^2 else 0) + 4*F.R f
  by_cases hbad : Q.BadLabel S
  · simp only [if_pos hbad]
    apply le_add_right <| (card_filter_le _ _).trans ?_
    rw [fiber_eq]
    apply card_image_le.trans
    exact (card_le_univ _).trans_eq (by simp [Ticket]; ring)
  · simp only [if_neg hbad,zero_add]
    unfold irregularCount
    rw [fiber_eq,filter_image]
    apply card_image_le.trans
    let lim : Finset (Ticket (F.R f)) := (univ : Finset (Bit × Bit)) ×ˢ
      (({T.hx} : Finset (Fin (F.R f))) ×ˢ (univ : Finset (Fin (F.R f))))
    calc
      _ ≤ lim.card := by
        apply card_le_card
        intro w hw
        obtain ⟨ht, hn⟩ := mem_filter.mp hw
        have hw' := (Q.mem_tickets S).mp ht
        have hH : w.2.1 = T.hx := by
          by_contra ne
          apply hn
          change ((A.fiber _ _ _ _ _).filter _).card ≤ 1
          rw [class_card]
          change (Q.codeClass S (digitCode S Q.i (unpack _ _ _ (Q.a S w).pack))).card ≤ 1
          rw [unpack_pack]; exact Q.class_le_one S hw' ne hbad
        exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_singleton.mpr hH,mem_univ _⟩⟩
      _ = _ := by simp [lim]

private lemma pairs_card_le (K H : ℕ) : (RawMask.pairs K H).card ≤ K := by
  simpa using card_le_card_of_injOn Prod.fst (s := RawMask.pairs K H) (t := (univ : Finset (Fin K)))
    (fun _ _ => mem_univ _) (by
      rintro ⟨i,j⟩ h ⟨i',j'⟩ h' e
      change i=i' at e; subst i'
      have h₁ := (mem_filter.mp h).2
      have h₂ := (mem_filter.mp h').2
      exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel (h₁.trans h₂.symm))))

open Classical in
/-- Uniform number of label pairs failing to split at either middle carry. -/
theorem badLabel_card_le (S : RawMask.Seed p K L EB ED) (T : Dig p R) (c : Bit) (H : ℕ) :
    ((RawMask.pairs K H).filter fun ij => (Query.mk ij.1 ij.2 T c).BadLabel S).card ≤ 2*EB := by
  let Z (g : Bit) := (RawMask.pairs K H).filter fun ij =>
    ¬Set.InjOn (S.col ij.1) ↑((Query.mk ij.1 ij.2 T c).roots S g)
  have hZ (g : Bit) : (Z g).card ≤ EB := S.split H (T.x-(c.val:ZMod p)) (T.y-(g.val:ZMod p))
  have sub : ((RawMask.pairs K H).filter fun ij => (Query.mk ij.1 ij.2 T c).BadLabel S) ⊆ Z 0 ∪ Z 1 := by
    intro ij h
    obtain ⟨hm, g,hg⟩ := mem_filter.mp h
    fin_cases g
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hg⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,hg⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by have := hZ 0; have := hZ 1; omega))

/-- Fixed non-modular label sum. No conditioning on the outgoing physical carry.
The first term is the cost of two possible middle carries in the seed split;
the second is the single repeat boundary at which the guard can fail. -/
theorem irregular_sum_le (f H t c : ℕ) (hc : c ≤ 1) :
    let A := layout F lo hi stage
    (∑ ij ∈ RawMask.pairs (F.K f) H, irregularCount A f ij.1 ij.2 t c) ≤
      8*(F.R f)^2*F.EB f + 4*F.R f*F.K f := by
  classical
  intro A
  by_cases ht : t < A.M f
  · let T := unpack (F.p f) _ (F.hR f) t
    let b : Bit := ⟨c,by omega⟩
    let S := F.seed f
    let P := RawMask.pairs (F.K f) H
    let bad (ij : Fin (F.K f) × Fin (F.K f)) := (Query.mk ij.1 ij.2 T b).BadLabel S
    have hh (ij : Fin (F.K f) × Fin (F.K f)) : irregularCount A f ij.1 ij.2 t c ≤
        (if bad ij then 4*(F.R f)^2 else 0) + 4*F.R f := by
      simpa only [tag_val, T,pack_unpack _ ht] using irregularCount_le_guard F lo hi stage f ij.1 ij.2 T b
    calc
      _ ≤ ∑ ij ∈ P, ((if bad ij then 4*(F.R f)^2 else 0) + 4*F.R f) := sum_le_sum fun ij _ => hh ij
      _ = (P.filter bad).card*(4*(F.R f)^2) + P.card*(4*F.R f) := by
        rw [sum_add_distrib, ← sum_filter]; simp
      _ ≤ (2*F.EB f)*(4*(F.R f)^2) + F.K f*(4*F.R f) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (badLabel_card_le S T b H))
          (Nat.mul_le_mul_right _ (pairs_card_le _ _))
      _ = _ := by ring
  · have e (i j : ℕ) : A.fiber f i j t c = ∅ := fiber_empty_of_ge (le_of_not_gt ht)
    simp [irregularCount,e]

end Erdos66.GuardedCell
