import Submission.TriangleGauge

/-! # Dense additive tags: distinct representatives or a dense fixed fiber

Only additivity of the tags, multiplicity of site pairs, and cardinalities are used here.
A large dense fiber need not be a fixed positive fraction of the ambient labels.
-/

open Finset
namespace Erdos104.TagLock
open Erdos104.TriangleGauge
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A B C Γ ι τ : Type*} [Fintype A] [Fintype B] [Fintype C]

abbrev fiber (X : A → Γ) (u : Γ) := univ.filter fun a => X a = u

lemma sum_pair_bound (S : Finset τ) (X : A → Γ) (Y : B → Γ) (t : τ → Γ) (u : τ → Γ)
    (hinj : Set.InjOn (fun e => (t e,u e)) S) :
    ∑ s ∈ S, (fiber X (t s)).card * (fiber Y (u s)).card ≤ Fintype.card A * Fintype.card B := by
  let h : A × B → Γ × Γ := fun p => (X p.1,Y p.2)
  have hh (i j) : (univ.filter (fun p : A × B => h p = (i,j))).card =
      (fiber X i).card * (fiber Y j).card := by
    have : (univ.filter (fun p : A × B => h p = (i,j))) = fiber X i ×ˢ fiber Y j := by
      ext p; simp [fiber,h]
    rw [this,card_product]
  simp_rw [← hh]
  let g (e : τ) := (t e,u e)
  change ∑ s ∈ S, (univ.filter fun p : A × B => h p = g s).card ≤ _
  rw [← sum_image (f := fun v => (univ.filter fun p : A × B => h p = v).card) hinj,
    sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le ..).trans_eq (by simp)

lemma fiber_pair {E F : Finset ι} (hF : F ⊆ E) (a : ι → A) (b : ι → B) {k : ℕ}
    (hk : cap E (fun e => (a e,b e)) k)
    (X : A → Γ) (Y : B → Γ) (i j : Γ)
    (h : ∀ e ∈ F, X (a e)=i ∧ Y (b e)=j) :
    F.card ≤ k*((fiber X i).card * (fiber Y j).card) := by
  have hm := card_le_mul_card_image (f := fun e => (a e,b e)) F k (fun z _ => hk.mono hF z)
  apply hm.trans (Nat.mul_le_mul_left _ ?_)
  rw [← card_product]
  apply card_le_card
  intro p hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  obtain ⟨h₁,h₂⟩ := h e he
  simpa [fiber,h₁,h₂]

private lemma max_bound (A B C m k : ℕ)
    (mab : m ≤ k*(A*B)) (mbc : m ≤ k*(B*C)) (mca : m ≤ k*(C*A)) :
    (max A (max B C)) ^ 2 * m ≤ k * (A * B + B * C + C * A)^2 := by
  let S := A*B+B*C+C*A
  have h₁ : A*B ≤ S := by dsimp [S]; omega
  have h₂ : B*C ≤ S := by dsimp [S]; omega
  have h₃ : C*A ≤ S := by dsimp [S]; omega
  change _ ≤ k*S^2
  rcases le_total (max B C) A with ha|ha
  · rw [max_eq_left ha]
    calc A^2 * m ≤ A^2 * (k*(B*C)) := Nat.mul_le_mul_left _ mbc
         _ = k*((A*B)*(C*A)) := by ring
         _ ≤ _ := by rw [pow_two]; gcongr
  · rw [max_eq_right ha]
    rcases le_total C B with hb|hb
    · rw [max_eq_left hb]
      calc B^2 * m ≤ B^2 * (k*(C*A)) := Nat.mul_le_mul_left _ mca
           _ = k*((A*B)*(B*C)) := by ring
           _ ≤ _ := by rw [pow_two]; gcongr
    · rw [max_eq_right hb]
      calc C^2 * m ≤ C^2 * (k*(A*B)) := Nat.mul_le_mul_left _ mab
           _ = k*((B*C)*(C*A)) := by ring
           _ ≤ _ := by rw [pow_two]; gcongr

/-- Large profiles which are not quadratically dense cost at most their three pair products / R. -/
lemma sparse_cost {A B C m k R : ℕ} (hk : 0 < k)
    (mab : m ≤ k*(A*B)) (mbc : m ≤ k*(B*C)) (mca : m ≤ k*(C*A))
    (hh : R^2 * m < (max A (max B C))^2) : R*m ≤ k*(A*B + B*C + C*A) := by
  by_cases hm : m=0
  · simp [hm]
  let S := A*B+B*C+C*A
  have H : (R*m)^2 ≤ (k*S)^2 := by
    calc (R*m)^2 = R^2*m*m := by ring
         _ ≤ _ := (Nat.mul_le_mul_right m hh.le).trans (max_bound A B C m k mab mbc mca)
         _ ≤ k*S^2*k := Nat.le_mul_of_pos_right _ hk
         _ = _ := by ring
  by_contra! h
  exact (Nat.pow_lt_pow_left h two_ne_zero).not_ge H

variable [AddCommGroup Γ]

/-- Uniform inverse dichotomy for additive ternary site tags. `inc t` denotes the true marks in
one fixed tag triple. Either a high-cardinality tag class occurs on a subconfiguration of quadratic
density relative to its largest role size, or at least half the marks use only small tag classes. -/
theorem lock_or_small (E : Finset ι) (a : ι → A) (b : ι → B) (c : ι → C)
    (X : A → Γ) (Y : B → Γ) (Z : C → Γ) {k l n : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (hC : Fintype.card C ≤ n)
    (hd : n^2 ≤ l*E.card) (hab : cap E (fun e => (a e,b e)) k)
    (hbc : cap E (fun e => (b e,c e)) k) (hca : cap E (fun e => (c e,a e)) k)
    (H : ∀ e ∈ E, X (a e) + Y (b e) + Z (c e) = 0) (h : ℕ) :
    let tag (e : ι) := (X (a e),Y (b e),Z (c e))
    let sz (t : Γ × Γ × Γ) := max (fiber X t.1).card (max (fiber Y t.2.1).card (fiber Z t.2.2).card)
    (∃ t ∈ E.image tag, h < sz t ∧ (sz t)^2 ≤ (6*k*l)^2 * (E.filter fun e => tag e = t).card) ∨
      E.card ≤ 2*(E.filter fun e => sz (tag e) ≤ h).card := by
  intro tag sz
  classical
  let S := E.image tag
  let A₀ (t : Γ × Γ × Γ) := (fiber X t.1).card
  let B₀ (t : Γ × Γ × Γ) := (fiber Y t.2.1).card
  let C₀ (t : Γ × Γ × Γ) := (fiber Z t.2.2).card
  let m (t : Γ × Γ × Γ) := (E.filter fun e => tag e = t).card
  let cost t := A₀ t * B₀ t + B₀ t * C₀ t + C₀ t * A₀ t
  have hT t (ht : t ∈ S) : t.1 + t.2.1 + t.2.2 = 0 := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact H e he
  have ab : Set.InjOn (fun t : Γ × Γ × Γ => (t.1,t.2.1)) S := by
    rintro ⟨x,y,z⟩ hx ⟨u,v,w⟩ hu hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    have := hT _ hx; have := hT _ hu
    simp only at *; congr 2 <;> grind
  have bc : Set.InjOn (fun t : Γ × Γ × Γ => (t.2.1,t.2.2)) S := by
    rintro ⟨x,y,z⟩ hx ⟨u,v,w⟩ hu hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    have := hT _ hx; have := hT _ hu
    simp only at *; congr 2 <;> grind
  have ca : Set.InjOn (fun t : Γ × Γ × Γ => (t.2.2,t.1)) S := by
    rintro ⟨x,y,z⟩ hx ⟨u,v,w⟩ hu hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    have := hT _ hx; have := hT _ hu
    simp only at *; congr 2 <;> grind
  have ab' := (sum_pair_bound S X Y _ _ ab).trans (Nat.mul_le_mul hA hB)
  have bc' := (sum_pair_bound S Y Z _ _ bc).trans (Nat.mul_le_mul hB hC)
  have ca' := (sum_pair_bound S Z X _ _ ca).trans (Nat.mul_le_mul hC hA)
  have costbound : ∑ t ∈ S, cost t ≤ 3*n^2 := by
    change ∑ t ∈ S, (A₀ t*B₀ t + B₀ t*C₀ t + C₀ t*A₀ t) ≤ _
    simp only [sum_add_distrib]
    change ∑ t ∈ S, A₀ t*B₀ t ≤ n*n at ab'
    change ∑ t ∈ S, B₀ t*C₀ t ≤ n*n at bc'
    change ∑ t ∈ S, C₀ t*A₀ t ≤ n*n at ca'
    rw [pow_two]; omega
  let R := 6*k*l
  let L := S.filter fun t => h < sz t
  by_cases hf : ∃ t ∈ L, (sz t)^2 ≤ R^2 * m t
  · obtain ⟨t,ht,hh⟩ := hf
    exact Or.inl ⟨t,(mem_filter.mp ht).1,(mem_filter.mp ht).2,hh⟩
  right
  have hh t (ht : t ∈ L) : R * m t ≤ k * cost t := by
    let F := E.filter (fun e => tag e = t)
    have J e (he : e ∈ F) : X (a e) = t.1 ∧ Y (b e) = t.2.1 ∧ Z (c e) = t.2.2 := by
      have hht := (mem_filter.mp he).2
      change (_,_,_) = t at hht
      rw [← hht]; exact ⟨rfl,rfl,rfl⟩
    exact sparse_cost hk
      (fiber_pair (F := F) (filter_subset _ _) a b hab X Y _ _ fun e he => ⟨(J e he).1,(J e he).2.1⟩)
      (fiber_pair (F := F) (filter_subset _ _) b c hbc Y Z _ _ fun e he => (J e he).2)
      (fiber_pair (F := F) (filter_subset _ _) c a hca Z X _ _ fun e he => ⟨(J e he).2.2,(J e he).1⟩)
      (lt_of_not_ge fun h' => hf ⟨t,ht,h'⟩)
  have Hsum := (sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun i _ _ => Nat.zero_le (k*cost i)))
  change (∑ t ∈ L, R*m t) ≤ ∑ t ∈ S, k*cost t at Hsum
  rw [←mul_sum,←mul_sum] at Hsum
  have lsum : ∑ t ∈ L, m t = (E.filter fun e => h < sz (tag e)).card := by
    dsimp only [m]
    rw [sum_card_fiberwise_eq_card_filter]
    apply congrArg Finset.card
    apply filter_congr
    intro e he
    simp [L,S,mem_image_of_mem tag he]
  rw [lsum] at Hsum
  have Hlast := Hsum.trans (Nat.mul_le_mul_left k (costbound.trans (Nat.mul_le_mul_left 3 hd)))
  have Hlast' : (3*k*l) * (2*(E.filter fun e => h < sz (tag e)).card) ≤ (3*k*l)*E.card := by
    convert Hlast using 1 <;> first | rfl | (dsimp only [R]; ring) | ring
  have hsmall := Nat.le_of_mul_le_mul_left Hlast' (by positivity)
  have hsplit := card_filter_add_card_filter_not (s := E) (p := fun e => sz (tag e) ≤ h)
  simp only [not_le] at hsplit
  omega

/-- Number each label inside its own fiber, uniformly in the fiber. -/
def slotAt (X : A → Γ) (v : Γ) (a : A) (h : X a = v) :=
  ((Fintype.equivFin (fiber X v)) ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩).val

def slot (X : A → Γ) (a : A) := slotAt X (X a) a rfl

lemma slot_lt (X : A → Γ) (a : A) : slot X a < (fiber X (X a)).card := by
  unfold slot slotAt
  simpa only [Fintype.card_coe] using ((Fintype.equivFin (fiber X (X a)))
    ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩).isLt

lemma slot_inj (X : A → Γ) {a b : A} (ht : X a = X b) (hh : slot X a = slot X b) : a = b := by
  have ha : slotAt X (X b) a ht = slot X a := by unfold slot; congr 1; exact ht.symm
  have he : (Fintype.equivFin (fiber X (X b))) ⟨a,mem_filter.mpr ⟨mem_univ _,ht⟩⟩ =
      (Fintype.equivFin (fiber X (X b))) ⟨b,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ := Fin.ext (ha.trans hh)
  exact congrArg Subtype.val ((Fintype.equivFin _).injective he)

lemma same_slot_inj (E : Finset ι) (a : ι → A) (X : A → Γ) {s : ℕ}
    (h : ∀ e ∈ E, slot X (a e) = s) : Set.InjOn X (E.image a) := by
  intro v hv w hw htag
  obtain ⟨e,he,rfl⟩ := mem_image.mp hv
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hw
  exact slot_inj X htag ((h _ he).trans (h _ hf).symm)

/-- Choose one representative per tag in each role without dropping all marked edges. -/
theorem choose_reps (E : Finset ι) (a : ι → A) (b : ι → B) (c : ι → C)
    (X : A → Γ) (Y : B → Γ) (Z : C → Γ) (h : ℕ)
    (hE : ∀ e ∈ E, (fiber X (X (a e))).card ≤ h ∧ (fiber Y (Y (b e))).card ≤ h ∧
      (fiber Z (Z (c e))).card ≤ h) :
    ∃ F ⊆ E, E.card ≤ (h+1)^3 * F.card ∧
      Set.InjOn X (F.image a) ∧ Set.InjOn Y (F.image b) ∧ Set.InjOn Z (F.image c) := by
  let R (e : ι) (z : Fin (h+1) × Fin (h+1) × Fin (h+1)) :=
    slot X (a e) = z.1 ∧ slot Y (b e) = z.2.1 ∧ slot Z (c e) = z.2.2
  obtain ⟨⟨i,j,k⟩,F,hF,H,h⟩ := choose_color E R (by
    intro e he
    have ⟨ha,hb,hc⟩ := hE e he
    exact ⟨(⟨_,(slot_lt X _).trans_le (ha.trans (Nat.le_succ _))⟩,
      ⟨_,(slot_lt Y _).trans_le (hb.trans (Nat.le_succ _))⟩,
      ⟨_,(slot_lt Z _).trans_le (hc.trans (Nat.le_succ _))⟩),rfl,rfl,rfl⟩)
  refine ⟨F,hF,?_,same_slot_inj F a X (fun e he => (h _ he).1),
    same_slot_inj F b Y (fun e he => (h _ he).2.1),same_slot_inj F c Z (fun e he => (h _ he).2.2)⟩
  convert H using 2
  simp only [Fintype.card_prod,Fintype.card_fin]; ring

/-- The largest *actually used* role size in `F`. -/
def width (F : Finset ι) (a : ι → A) (b : ι → B) (c : ι → C) :=
  max (F.image a).card (max (F.image b).card (F.image c).card)

/-- If a dense true subhypergraph already carries additive tags which decode a statistic, one
can expose genuinely injective tags, or lock the statistic on a dense fixed fiber larger than
the supplied cutoff. Crucially, the fixed-fiber density constant does not depend on the cutoff. -/
theorem lock_or_injective {Λ : Type*} (E : Finset ι) (a : ι → A) (b : ι → B) (c : ι → C)
    (X : A → Γ) (Y : B → Γ) (Z : C → Γ) (L : ι → Λ) {k l n : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (hC : Fintype.card C ≤ n)
    (hd : n^2 ≤ l*E.card) (hab : cap E (fun e => (a e,b e)) k)
    (hbc : cap E (fun e => (b e,c e)) k) (hca : cap E (fun e => (c e,a e)) k)
    (H : ∀ e ∈ E, X (a e) + Y (b e) + Z (c e) = 0)
    (hL : ∀ e ∈ E, ∀ f ∈ E, X (a e) = X (a f) → Y (b e) = Y (b f) → L e = L f)
    (h : ℕ) : ∃ F ⊆ E,
      (h^2 < (6*k*l)^2 * F.card ∧ (width F a b c)^2 ≤ (6*k*l)^2 * F.card ∧
        ∃ v, ∀ e ∈ F, L e = v) ∨
      (n^2 ≤ l*(2*(h+1)^3) * F.card ∧ Set.InjOn X (F.image a) ∧ Set.InjOn Y (F.image b) ∧
        Set.InjOn Z (F.image c)) := by
  let tag (e : ι) := (X (a e),Y (b e),Z (c e))
  let sz (t : Γ × Γ × Γ) := max (fiber X t.1).card (max (fiber Y t.2.1).card (fiber Z t.2.2).card)
  have ht := lock_or_small E a b c X Y Z hk hl hA hB hC hd hab hbc hca H h
  change (∃ t ∈ E.image tag, h < sz t ∧ (sz t)^2 ≤ (6*k*l)^2 * (E.filter fun e => tag e = t).card) ∨
    E.card ≤ 2*(E.filter fun e => sz (tag e) ≤ h).card at ht
  obtain ⟨t,ht,hh,hm⟩|hs := ht
  · obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    let F := E.filter fun f => tag f = tag e
    have hT f (hf : f ∈ F) : X (a f)=X (a e) ∧ Y (b f)=Y (b e) ∧ Z (c f)=Z (c e) := by
      simpa only [tag, Prod.mk.injEq] using (mem_filter.mp hf).2
    have bound : width F a b c ≤ sz (tag e) := by
      apply max_le_max
      · apply card_le_card
        exact image_subset_iff.mpr (fun f hf => mem_filter.mpr ⟨mem_univ _,(hT f hf).1⟩)
      apply max_le_max
      · apply card_le_card
        exact image_subset_iff.mpr (fun f hf => mem_filter.mpr ⟨mem_univ _,(hT f hf).2.1⟩)
      · apply card_le_card
        exact image_subset_iff.mpr (fun f hf => mem_filter.mpr ⟨mem_univ _,(hT f hf).2.2⟩)
    exact ⟨F,filter_subset _ _,Or.inl ⟨(Nat.pow_lt_pow_left hh two_ne_zero).trans_le hm,
      (Nat.pow_le_pow_left bound _).trans hm,L e,fun f hf => hL f (mem_filter.mp hf).1 e he
        (hT f hf).1 (hT f hf).2.1⟩⟩
  · let S := E.filter fun e => sz (tag e) ≤ h
    obtain ⟨F,hFS,Hrep,Hi⟩ := choose_reps S a b c X Y Z h (by
      intro e he
      exact max_le_iff.mp ((mem_filter.mp he).2) |>.imp_right max_le_iff.mp)
    exact ⟨F,hFS.trans (filter_subset _ _),Or.inr ⟨by
      simpa only [Nat.mul_assoc] using hd.trans (Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left 2 Hrep))),Hi⟩⟩

end
end Erdos104.TagLock
