import Submission.Parts.Paths

/-! Common-neighbor selection and last-edge pruning. Both arguments count in integers. -/
namespace ET.LinkProof
open Finset
noncomputable section
variable {α β : Type}

open Classical in
/-- Choose the left vertices one at a time. Each step costs at most a factor `q` in the
number of surviving terminals, even after removing all previously chosen vertices. -/
lemma common_select (R : α → β → Prop) {u q : ℕ} (hu : 0 < u) (s : ℕ)
    (X : Finset α) (Y : Finset β) (hy : Y.Nonempty) (hx : X.card ≤ q*u)
    (hd : ∀ y ∈ Y, u+s ≤ (X.bipartiteBelow R y).card) :
    ∃ A ⊆ X, A.card = s ∧ ∃ T ⊆ Y, Y.card ≤ q^s*T.card ∧ ∀ a ∈ A, ∀ y ∈ T, R a y := by
  induction s generalizing X Y with
  | zero => exact ⟨∅,empty_subset _,rfl,Y,Subset.rfl,by simp, by simp⟩
  | succ s ih =>
    obtain ⟨y₀,hy₀⟩ := hy
    have h₀ := hd _ hy₀
    have hxpos : X.Nonempty := card_pos.mp (lt_of_lt_of_le (by omega : 0 < (X.bipartiteBelow R y₀).card) (card_filter_le ..))
    obtain ⟨x,hx',hmax⟩ := X.exists_max_image (fun a => (Y.bipartiteAbove R a).card) hxpos
    let Z := Y.bipartiteAbove R x
    have hcount := card_mul_le_card_mul' R (fun y h => (show u ≤ u+(s+1) by omega).trans (hd y h)) hmax
    have hb : Y.card ≤ q*Z.card := Nat.le_of_mul_le_mul_right (c := u) (calc
      _ ≤ _ := hcount
      _ ≤ (q*u)*Z.card := Nat.mul_le_mul_right _ hx
      _ = _ := by ac_rfl) hu
    have hz : Z.Nonempty := card_pos.mp (by by_contra! e; have := card_pos.mpr (show Y.Nonempty from ⟨y₀,hy₀⟩); rw [Nat.eq_zero_of_le_zero e,mul_zero] at hb; omega)
    have hz' : Z ⊆ Y := filter_subset _ _
    obtain ⟨A,ha,has,T,ht,hT,hR⟩ := ih (X.erase x) Z hz (card_erase_le.trans hx) (by
      intro y h; have d := hd _ (hz' h); rw [bipartiteBelow,filter_erase]
      have hm : x ∈ X.bipartiteBelow R y := mem_filter.mpr ⟨hx',(mem_filter.mp h).2⟩
      have hh := card_erase_add_one hm; unfold bipartiteBelow at hh d; omega)
    refine ⟨insert x A,insert_subset hx' (ha.trans (erase_subset _ _)), ?_,T,ht.trans hz',?_,?_⟩
    · rw [card_insert_of_notMem (fun h => notMem_erase _ _ (ha h)),has]
    · calc Y.card ≤ q*Z.card := hb
           _ ≤ q*(q^s*T.card) := Nat.mul_le_mul_left _ hT
           _ = _ := by rw [pow_succ]; ac_rfl
    · intro a ha' y hy'; rcases mem_insert.mp ha' with rfl | he
      · exact (mem_filter.mp (ht hy')).2
      · exact hR _ he _ hy'

/-- Dense marked pairs into at most `(K*d)^m` terminals yield many terminals rich to
*every* member of a fixed `s`-set. -/
lemma common_dense (m s K B : ℕ) (hK : 0 < K) (hB : 0 < B) : ∃ C : ℕ, 0 < C ∧
    ∀ {α β : Type} (d), C ≤ d → ∀ (X : Finset α) (Y : Finset β) (E : Finset (α × β)), E ⊆ X ×ˢ Y →
    X.card ≤ K*d → Y.card ≤ (K*d)^m → d^(m+1) ≤ B*E.card →
    ∃ A ⊆ X, A.card = s ∧ ∃ T ⊆ Y, d^m ≤ C*T.card ∧ ∀ a ∈ A, ∀ y ∈ T, (a,y) ∈ E := by
  classical
  let a := 4*B*K^m
  let q := 2*K*a
  let C := (s+1)*a + 2*B*K*q^s
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro α β d hd X Y E hsub hx hy he
  let u := d/a
  have hsu : s+1 ≤ u := (Nat.le_div_iff_mul_le ha).mpr (by dsimp [C] at hd; omega)
  have hua : u*a ≤ d := Nat.div_mul_le_self _ _
  have hdpos : 0 < d := by
    have h : 0 < (s+1)*a := by positivity
    dsimp [C] at hd; omega
  have hx' : X.card ≤ q*u := calc
    X.card ≤ K*d := hx
    _ ≤ K*(a*(u+1)) := Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ d ha).le
    _ ≤ K*(a*(2*u)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = q*u := by dsimp [q]; ac_rfl
  let R (x : α) (y : β) := (x,y) ∈ E
  let : ∀ x y, Decidable (R x y) := fun x y => Classical.propDecidable _
  let W := Y.filter (fun y => 2*u ≤ (X.bipartiteBelow R y).card)
  let warm := E.filter (fun e => e.2 ∈ W)
  let cold := E \ warm
  have hfib (y) : (fib cold Prod.snd y).card ≤ (X.bipartiteBelow R y).card := by
    apply count_inj Prod.fst
    · rintro ⟨x,z⟩ h; obtain ⟨hc',ez⟩ := mem_fib.mp h; change z=y at ez; subst y
      have he' := (mem_sdiff.mp hc').1; exact mem_filter.mpr ⟨(mem_product.mp (hsub he')).1,he'⟩
    · intro e h e' h' eq; exact Prod.ext eq ((mem_fib.mp h).2.trans (mem_fib.mp h').2.symm)
  have hc : cold.card ≤ Y.card*(2*u) := by
    apply count_fib _ _ Prod.snd _ (fun e h => (mem_product.mp (hsub (mem_sdiff.mp h).1)).2)
    intro y hy'; by_cases h : y ∈ W
    · have ez : fib cold Prod.snd y = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro e he'; obtain ⟨hc',rfl⟩ := mem_fib.mp he'; exact (mem_sdiff.mp hc').2 (mem_filter.mpr ⟨(mem_sdiff.mp hc').1,h⟩))
      change (fib cold Prod.snd y).card ≤ _; rw [ez]; simp
    · exact (hfib _).trans (by by_contra! h'; exact h (mem_filter.mpr ⟨hy',h'.le⟩))
  have hw : warm.card ≤ X.card*W.card := by
    rw [← card_product]; apply card_le_card; intro e h; exact mem_product.mpr ⟨(mem_product.mp (hsub (mem_filter.mp h).1)).1,(mem_filter.mp h).2⟩
  have hsmall : 2*B*cold.card ≤ d^(m+1) := calc
    _ ≤ 2*B*((K*d)^m*(2*u)) := Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ hy))
    _ = (u*a)*d^m := by dsimp [a]; rw [mul_pow]; ring
    _ ≤ d*d^m := Nat.mul_le_mul_right _ hua
    _ = _ := by rw [pow_succ, mul_comm]
  have htotal := card_sdiff_add_card_eq_card (filter_subset (fun e : α × β => e.2 ∈ W) E)
  change cold.card + warm.card = E.card at htotal
  have hW : d^m ≤ 2*B*K*W.card := Nat.le_of_mul_le_mul_right (c := d) (calc
    d^m*d = d^(m+1) := (pow_succ ..).symm
    _ ≤ 2*B*warm.card := by rw [← htotal,Nat.mul_add] at he; rw [mul_assoc] at hsmall ⊢; omega
    _ ≤ 2*B*((K*d)*W.card) := Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_right _ hx))
    _ = _ := by ac_rfl) hdpos
  have hWpos : W.Nonempty := card_pos.mp (by by_contra! e; have hpow : 0 < d^m := pow_pos hdpos _; rw [Nat.eq_zero_of_le_zero e,mul_zero] at hW; omega)
  obtain ⟨A,hA,hAs,T,hT,hTc,hR⟩ := common_select R (by omega : 0 < u) s X W hWpos hx' (fun y h => (by omega : u+s ≤ 2*u).trans (mem_filter.mp h).2)
  refine ⟨A,hA,hAs,T,hT.trans (filter_subset _ _),?_,hR⟩
  calc d^m ≤ _ := hW
       _ ≤ 2*B*K*(q^s*T.card) := Nat.mul_le_mul_left _ hTc
       _ = (2*B*K*q^s)*T.card := by ac_rfl
       _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [C]; omega)

open Classical in
/-- Edge count of a bipartite relation on the two given sides. -/
def volume (R : α → β → Prop) (X : Finset α) (Y : Finset β) := ∑ x ∈ X, (Y.bipartiteAbove R x).card
open Classical in
lemma volume_flip (R : α → β → Prop) (X : Finset α) (Y : Finset β) :
    volume R X Y = ∑ y ∈ Y, (X.bipartiteBelow R y).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R

open Classical in
/-- Delete vertices of small degree until a nonempty core remains. -/
lemma min_core (R : α → β → Prop) (M : ℕ) (X : Finset α) (Y : Finset β)
    (hd : M*(X.card+Y.card) < volume R X Y) :
    ∃ U ⊆ X, ∃ W ⊆ Y, U.Nonempty ∧ W.Nonempty ∧
      (∀ x ∈ U, M ≤ (W.bipartiteAbove R x).card) ∧ (∀ y ∈ W, M ≤ (U.bipartiteBelow R y).card) := by
  by_cases hx : ∀ x ∈ X, M ≤ (Y.bipartiteAbove R x).card
  · by_cases hy : ∀ y ∈ Y, M ≤ (X.bipartiteBelow R y).card
    · refine ⟨X,Subset.rfl,Y,Subset.rfl,?_,?_,hx,hy⟩
      · apply nonempty_iff_ne_empty.mpr; rintro rfl; simp [volume] at hd
      · apply nonempty_iff_ne_empty.mpr; rintro rfl; simp [volume_flip] at hd
    · push Not at hy; obtain ⟨y,hy,hd'⟩ := hy
      have hs := Y.sum_erase_add (fun y => (X.bipartiteBelow R y).card) hy
      have hc := card_erase_add_one hy
      obtain ⟨U,hU,W,hW,hcore⟩ := min_core R M X (Y.erase y) (by
        rw [volume_flip] at hd ⊢; rw [← hs,← hc,← Nat.add_assoc X.card,Nat.mul_succ] at hd; omega)
      exact ⟨U,hU,W,hW.trans (erase_subset _ _),hcore⟩
  · push Not at hx; obtain ⟨x,hx,hd'⟩ := hx
    have hs := X.sum_erase_add (fun x => (Y.bipartiteAbove R x).card) hx
    have hc := card_erase_add_one hx
    obtain ⟨U,hU,W,hW,hcore⟩ := min_core R M (X.erase x) Y (by
      dsimp [volume] at hd ⊢; rw [← hs,← hc,show (X.erase x).card+1+Y.card = ((X.erase x).card+Y.card)+1 by omega,Nat.mul_succ] at hd; omega)
    exact ⟨U,hU.trans (erase_subset _ _),W,hW,hcore⟩
termination_by X.card+Y.card
decreasing_by all_goals have := card_erase_add_one ‹_ ∈ _›; omega
end
end ET.LinkProof
