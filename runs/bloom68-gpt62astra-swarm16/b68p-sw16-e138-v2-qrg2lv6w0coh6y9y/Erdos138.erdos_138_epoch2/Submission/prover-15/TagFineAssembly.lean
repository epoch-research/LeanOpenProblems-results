import Submission.TagFineMod
import Submission.TagFineInt
import Submission.TagFineMass
import Submission.TagPathKeys

/-! Combine the two refinements using the common-leading-coefficient fibre certificate. -/
namespace Erdos138.TagFine
open Finset
universe v uE
variable {T : Type v} {E : Type uE}

private lemma slot_info {k x g j : ℕ} {w : ℕ → T} {t : T}
    (h : fiber k w t = (range (fiber k w t).card).image fun j => x+g*j)
    (hj : j < (fiber k w t).card) : x+g*j < k ∧ w (x+g*j) = t := by
  classical
  have hf : x+g*j ∈ fiber k w t := h ▸ mem_image_of_mem _ (mem_range.mpr hj)
  simpa only [fiber, mem_filter, mem_range] using hf

open scoped Classical in
private lemma mod_local_mass {k s R X : ℕ} {w : ℕ → T} {q : ℕ → ℤ}
    (F : QuadPath k w q X) (p : T → ℕ) (U : T × ℤ → Bool)
    (hU : ∀ t (A D C : ℤ), A % (p t : ℤ) ≠ 0 → ∀ ℓ : ℕ, s ≤ ℓ → ℓ ≤ k → ∀ z : Bool,
      (ℓ : ℝ) / (8*R) ≤ (bitcount ℓ (fun j => U (t,(A*(j : ℤ)^2+D*j+C) % (p t : ℤ))) z : ℝ)) :
    FiberSignMass k s R w (fun t => p t ∣ F.A) (fun i => U (w i, q i % (p (w i) : ℤ))) := by
  classical
  intro t hnd hs z
  obtain ⟨a,g,d,c,_,_,hg,henum,hq⟩ := F.enum t
  let n := (fiber k w t).card
  have hn : n ≤ k := (card_le_card (filter_subset ..)).trans_eq (card_range _)
  have ha : (F.A : ℤ) % (p t : ℤ) ≠ 0 := fun h => hnd (by exact_mod_cast Int.dvd_of_emod_eq_zero h)
  refine (hU t F.A d c ha n hs hn z).trans ?_
  let good := (range n).filter fun j : ℕ => U (t, ((F.A : ℤ)*(j:ℤ)^2+d*j+c) % (p t:ℤ)) = z
  have hj (j : ℕ) (hj : j ∈ good) : (a+g*j) ∈ ((fiber k w t).filter fun i=> U (w i, q i % (p (w i):ℤ))=z) := by
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    have hlt : j < n := mem_range.mp hj
    obtain ⟨hi,ht⟩ := slot_info henum hlt
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi,ht⟩, by simpa only [ht,hq j hlt] using hz⟩
  change (good.card:ℝ) ≤ _
  exact_mod_cast card_le_card_of_injOn (fun j => a+g*j) hj (fun _ _ _ _ hij => Nat.mul_left_cancel hg (Nat.add_left_cancel hij))

private lemma huge_witness {k X L : ℕ} {w : ℕ → T} {q : ℕ → ℤ}
    (F : QuadPath k w q X) (C : T × ℤ → Bool)
    (hC : ∀ t (A D E : ℤ), 1 ≤ A → A ≤ (X:ℤ) → |D| ≤ 2*(X:ℤ) → |E| ≤ (X:ℤ) →
      ∀ z : Bool, ∃ j < L, C (t, A*(j:ℤ)^2+D*j+E) = z)
    (hlong : ∃ t, L ≤ (fiber k w t).card) (z : Bool) : ∃ i < k, C (w i,q i) = z := by
  obtain ⟨t,ht⟩ := hlong
  obtain ⟨a,g,d,e,hd,he,_,henum,hq⟩ := F.enum t
  obtain ⟨j,hj,hz⟩ := hC t F.A d e (by exact_mod_cast F.Apos) (by exact_mod_cast F.Abound) hd he z
  obtain ⟨hi,hw⟩ := slot_info henum (hj.trans_le ht)
  exact ⟨a+g*j,hi,by simpa only [hw,hq j (hj.trans_le ht)] using hz⟩

open scoped Classical in
private lemma exc_bound [Fintype T] {k L : ℕ} (w : ℕ → T) (Z : T → Prop)
    (hn : ∀ t, (fiber k w t).card < L) :
    (((range k).filter fun i => Z (w i)).card : ℝ) ≤ ((univ.filter Z).card : ℝ) * L := by
  classical
  let s := univ.filter Z
  have hsum : ∑ t ∈ s, (fiber k w t).card = ((range k).filter fun i => Z (w i)).card := by
    rw [show (∑ t ∈ s, (fiber k w t).card) = ((range k).filter fun i => w i ∈ s).card from sum_card_fiberwise_eq_card_filter _ _ _]
    simp [s]
  rw [← hsum]; push_cast
  exact (sum_le_sum (fun t (_ht : t ∈ s) => (show ((fiber k w t).card:ℝ) ≤ (L:ℝ) by exact_mod_cast (hn t).le))).trans_eq (by simp [s])

open scoped Classical in
private lemma long_of_not_short {k s : ℕ} (w : ℕ → T) (Z : T → Prop)
    (hn : ¬ k ≤ 4*((range k).filter fun i => (fiber k w (w i)).card < s).card)
    (he : (((range k).filter fun i => Z (w i)).card:ℝ) ≤ k/512) :
    (k:ℝ)/2 ≤ ((goodLongSlots k s w Z).card:ℝ) := by
  classical
  let bad := (range k).filter fun i => Z (w i)
  let short := (range k).filter fun i => (fiber k w (w i)).card<s
  have hc : k ≤ short.card + bad.card + (goodLongSlots k s w Z).card := by
    have hcover : range k ⊆ (short ∪ bad) ∪ goodLongSlots k s w Z := by
      intro i hi
      by_cases h : Z (w i)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))
      by_cases h' : (fiber k w (w i)).card < s
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,h'⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,h⟩,not_lt.mp h'⟩)
    simpa only [card_range] using (card_le_card hcover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have hs' : (4:ℝ)*short.card < k := by exact_mod_cast lt_of_not_ge hn
  change (bad.card:ℝ) ≤ _ at he
  have hc' : (k:ℝ) ≤ short.card+bad.card+(goodLongSlots k s w Z).card := by exact_mod_cast hc
  linarith

open scoped Classical in
/-- Two independent sparse refinements turn the coarse guard and quadratic certificates into
an ordinary binary lookup table dispersing every edge in the finite family. -/
theorem refine_paths [Fintype T] [DecidableEq T] (hJ : JointTable.{v,v,uE}) (ee : Finset E)
    (k s L X R R0 pMax : ℕ) (hR : 2 ≤ R) (hR0 : 2 ≤ R0) (hs : 1 ≤ s) (hsk : s ≤ k)
    (hL : 0 < L) (hLk : L ≤ k) (hX : 0 < X) (p : T → ℕ)
    (hp : ∀ t, (p t).Prime ∧ k < p t ∧ p t ≤ pMax) (b : T → Bool)
    (w : E → ℕ → T) (q : E → ℕ → ℤ) (F : ∀ e ∈ ee, QuadPath k (w e) (q e) X)
    (hguard : ∀ e ∈ ee, k ≤ 4*((range k).filter fun i => (fiber k (w e) (w e i)).card<s).card →
        ∀ z, k ≤ 128*bitcount k (fun i=>b (w e i)) z)
    (hexc : ∀ A:ℕ, 0<A → A≤X → ((univ.filter fun t:T => p t ∣ A).card:ℝ)*(L:ℝ) ≤ (k:ℝ)/512)
    (hmod : (Fintype.card T : ℝ) * (k+1) * 2 * (pMax : ℝ)^3 * Real.exp (-(s : ℝ) / (8*R)) +
      ee.card * (2 : ℝ)^k / (R : ℝ)^(((k:ℝ)/512)/2) < 1)
    (hint' : (Fintype.card T : ℝ) * 2 * (4*(X : ℝ)+1)^3 * Real.exp (-(L : ℝ) / (8*R0)) +
      ee.card * (2 : ℝ)^k / (R0 : ℝ)^(((k:ℝ)/(256*R))/2) < 1) :
    ∃ C : T×ℤ → Bool, ∀ e ∈ ee, ∀ z:Bool, ∃ i<k, C (w e i,q e i)=z := by
  classical
  let A (e:E) := if he : e∈ee then (F e he).A else 1
  let Z (e:E) (t:T) := p t ∣ A e
  let good (e:E) := goodSlots k (w e) (Z e)
  have hsub (e:E) : good e ⊆ range k := by
    intro i hi
    simp only [good, goodSlots, mem_filter] at hi
    exact hi.1
  have hnond (e:E) (he:e∈ee) : ∀ i∈good e, ¬ p (w e i) ∣ (F e he).A := fun i hi => by
    simp only [good, goodSlots, mem_filter, Z, A, dif_pos he] at hi
    exact hi.2
  obtain ⟨U,hglob,hloc⟩ := exists_modTable hJ ee k s R pMax hR hs hsk p hp b w q good
    (fun e _ => hsub e) (fun e he => by
      let : DecidableEq T := fun x y => Classical.propDecidable (x = y)
      exact (F e he).modKey_two p (fun t => (hp t).1) (fun t => (hp t).2.1.le) _ (hsub e) (hnond e he))
    ((k : ℝ)/512) hmod
  let G (x:T×ℤ) := xor (b x.1) (U (x.1, x.2 % (p x.1 : ℤ)))
  have hfirst (e:E) (he:e∈ee) (hn : ¬ ∃ t, L ≤ (fiber k (w e) t).card) (z:Bool) :
      (k:ℝ)/(256*R) ≤ bitcount k (fun i=> G (w e i,q e i)) z := by
    have hx := exc_bound (k := k) (L := L) (w e) (Z e) (fun t => lt_of_not_ge fun h => hn ⟨t,h⟩)
    have hz := hx.trans (c := (k:ℝ)/512) (by
      refine le_of_eq ?_ |>.trans (hexc _ (F e he).Apos (F e he).Abound)
      apply congrArg (fun n : ℕ => (n:ℝ) * L)
      apply congrArg Finset.card
      ext t
      simp only [mem_filter, Z, A, dif_pos he])
    have hbal : (∀ z:Bool, (k:ℝ)/128 ≤ bitcount k (fun i=>b (w e i)) z) ∨
         (k:ℝ)/2 ≤ ((goodLongSlots k s (w e) (Z e)).card:ℝ) := by
      by_cases hs0 : k ≤ 4*((range k).filter fun i=>(fiber k (w e) (w e i)).card<s).card
      · left
        intro z
        have h : (k:ℝ) ≤ 128*(bitcount k (fun i=>b (w e i)) z:ℝ) := by exact_mod_cast hguard e he hs0 z
        linarith only [h]
      · exact Or.inr (long_of_not_short _ _ hs0 hz)
    have hraw := mod_local_mass (F e he) p U hloc
    have hlocal : FiberSignMass k s R (w e) (Z e) (fun i => G (w e i, q e i)) := by
      simpa only [Z,A,dif_pos he,G] using hraw.xor_tag b
    have hjump := hglob e he
    have hr : (2:ℝ) ≤ R := by exact_mod_cast hR
    refine Dmass_of_bounds hbal hz (f := (k:ℝ)/512) ?_ hlocal ?_ ?_ z
    · change (((good e).filter (fun i => b (w e i) ≠ xor (b (w e i)) (U (w e i, q e i % (p (w e i):ℤ))))).card:ℝ) ≤ _
      rw [filter_ne_xor_eq]; exact hjump.le
    · have hd : (256:ℝ) ≤ 256*R := by linarith
      linarith only [div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) k) (by norm_num : (0:ℝ)<256) hd]
    · rw [div_div]; apply div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity); linarith
  obtain ⟨V,hV,hlongV⟩ := exists_intTable hJ ee k X L R0 hR0 hX hL hLk G w q
    (fun e he => by
      let : DecidableEq T := fun x y => Classical.propDecidable (x = y)
      exact (F e he).key_two) ((k:ℝ)/(256*R)) hint'
  let C := fun x:T×ℤ => xor (G x) (V x)
  refine ⟨C, fun e he z => ?_⟩
  by_cases hm : ∃ t,L ≤ (fiber k (w e) t).card
  · exact huge_witness (F e he) C hlongV hm z
  · apply exists_bit_of_few_flips (hfirst e he hm) _ z
    change (((range k).filter fun i=>G (w e i,q e i) ≠ xor (G (w e i,q e i)) (V (w e i,q e i))).card:ℝ) < _
    rw [filter_ne_xor_eq]; exact hV e he

end Erdos138.TagFine
