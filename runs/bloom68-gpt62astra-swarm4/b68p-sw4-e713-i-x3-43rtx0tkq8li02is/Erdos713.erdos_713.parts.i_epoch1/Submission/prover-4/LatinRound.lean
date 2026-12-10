import Submission.LatinEval
import Submission.LatinInvol

/-! Finite group rounding for an almost-Latin system of permutations. -/
namespace Erdos713.Latin
open Finset
variable {X : Type*} [Fintype X] [Nonempty X]
local notation "n" => Fintype.card X
local notation "P" => Equiv.Perm X

/-- Maximal separated pack in a finite set for the Hamming metric. -/
private theorem pack (D : Finset P) : ∃ R ⊆ D,
    (∀ g ∈ R, ∀ h ∈ R, g ≠ h → n ≤ 2 * dh g h) ∧
    ∀ g ∈ D, ∃ h ∈ R, 2 * dh g h < n := by
  classical
  let sep (s : Finset P) : Prop := ∀ g ∈ s, ∀ h ∈ s, g ≠ h → n ≤ 2 * dh g h
  let pool := D.powerset.filter sep
  have he : ∅ ∈ pool := by simp [pool,sep]
  obtain ⟨R, hR, hmax⟩ := pool.exists_max_image Finset.card ⟨_, he⟩
  have hRD : R ⊆ D := mem_powerset.mp (mem_filter.mp hR).1
  have hsep := (mem_filter.mp hR).2
  have hn : 0 < n := Fintype.card_pos
  refine ⟨R, hRD, hsep, ?_⟩
  intro g hg
  by_contra! hfar
  have hnot : g ∉ R := fun h ↦ by simpa [dh_refl, hn.ne'] using hfar g h
  have hsepi : sep (insert g R) := by
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with H | hb
    · exact (hab H.symm).elim
    · exact hfar b hb
    · subst b; rw [dh_comm]; exact hfar a ha
    · exact hsep a ha b hb hab
  have hi : insert g R ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hg hRD),hsepi⟩
  simpa [card_insert_of_notMem hnot] using hmax _ hi

/-- Rounding theorem: in an almost-regular action the size of a clean alphabet
is bounded by the elementary-two group it generates, up to constant distortion. -/
theorem round_system (p : X → P) (q : P) (S : Finset X) (hS : 99*n ≤ 100*S.card)
    (hs : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 3*n ≤ 4*dh (p s) (p t))
    (hi : ∀ s ∈ S, 10000*dh (p s*p s) 1 ≤ n)
    (hc : ∀ s ∈ S, 1000000*cost p q (p s) ≤ n^2) :
    ∃ e : ℕ, 9*n ≤ 10*2^e ∧ 9*2^e ≤ 10*n := by
  classical
  let D := (S ×ˢ S).image fun t : X × X ↦ p t.1 * (p t.2)⁻¹
  have hDcost (a : P) (ha : a ∈ D) : 1000000*cost p q a ≤ 2*n^2 := by
    obtain ⟨⟨x,y⟩, h, rfl⟩ := mem_image.mp ha
    obtain ⟨hx,hy⟩ := mem_product.mp h
    have H := cost_mul_le p q (p x) (p y)⁻¹
    rw [cost_inv] at H
    have h1 := hc x hx
    have h2 := hc y hy
    dsimp
    omega
  obtain ⟨R, hRD, hsep, hcov⟩ := pack D
  have Rcost (a : R) := hDcost a (hRD a.prop)
  have hbound := upperPacking p q R (fun a ha ↦ (hDcost a (hRD ha)).trans (by omega)) hsep
  let Low (g : P) : Prop := 1000000*cost p q g ≤ 4*n^2
  have round (g : P) (hg : Low g) : ∃ a : R, 25*dh g a.val ≤ n := by
    obtain ⟨s, hs', t, ht, hst⟩ := nearPair p q S g hS hg
    let w := p s * (p t)⁻¹
    have hw : w ∈ D := mem_image.mpr ⟨(s,t), mem_product.mpr ⟨hs',ht⟩,rfl⟩
    obtain ⟨v,hv,hd⟩ := hcov w hw
    have hwc := hDcost w hw
    have hvc := hDcost v (hRD hv)
    have H := dichotomy p q S w v hS hs (by omega) (by omega) hd
    have T := dh_tri g w v
    change 100 * dh g w ≤ n at hst
    exact ⟨⟨v,hv⟩,by dsimp; omega⟩
  let near (g : P) (hg : Low g) : R := (round g hg).choose
  have near_spec (g : P) (hg : Low g) : 25 * dh g (near g hg).val ≤ n := (round g hg).choose_spec
  have hn : 0 < n := Fintype.card_pos
  have heq (a b : R) (hd : 2*dh a.val b.val < n) : a = b := by
    apply Subtype.ext
    by_contra h
    exact Nat.not_le_of_lt hd (hsep a a.prop b b.prop h)
  have eL : Low 1 := by simp [Low]
  have mL (a b : R) : Low (a.val*b.val) := by
    have h1 := Rcost a
    have h2 := Rcost b
    have h3 := cost_mul_le p q a.val b.val
    unfold Low; omega
  have iL (a : R) : Low a.val⁻¹ := by
    unfold Low; rw [cost_inv]; have H := Rcost a; omega
  let : One R := ⟨near _ eL⟩
  let : Mul R := ⟨fun a b ↦ near _ (mL a b)⟩
  let : Inv R := ⟨fun a ↦ near _ (iL a)⟩
  have en : 25*dh (1:P) (1:R).val ≤ n := near_spec _ eL
  have mn (a b : R) : 25*dh (a.val*b.val) (a*b).val ≤ n := near_spec _ (mL a b)
  have inn (a : R) : 25*dh (a.val⁻¹) (a⁻¹).val ≤ n := near_spec _ (iL a)
  have assocR (a b c : R) : (a*b)*c = a*(b*c) := by
    apply heq
    have h₁ := mn (a*b) c
    have h₂ := mn a (b*c)
    have h₃ := mn a b
    have h₄ := mn b c
    have t₁ := dh_tri ((a*b)*c).val ((a*b).val*c.val) ((a.val*b.val)*c.val)
    rw [dh_comm ((a*b)*c).val ((a*b).val*c.val), dh_right, dh_comm (a*b).val (a.val*b.val)] at t₁
    have t₂ := dh_tri (a.val*(b.val*c.val)) (a.val*(b*c).val) (a*(b*c)).val
    rw [dh_left] at t₂
    have t₃ := dh_tri ((a*b)*c).val (a.val*(b.val*c.val)) (a*(b*c)).val
    rw [mul_assoc] at t₁
    omega
  have oneR (a : R) : 1*a = a := by
    apply heq
    have h₁ := mn 1 a
    have t₁ := dh_tri (1*a).val ((1:R).val*a.val) a.val
    rw [dh_comm (1*a).val ((1:R).val*a.val)] at t₁
    have h₂ : dh ((1:R).val*a.val) a.val = dh 1 (1:R).val := by
      conv_lhs => arg 2; rw [← one_mul a.val]
      rw [dh_right, dh_comm]
    rw [h₂] at t₁
    omega
  have invR (a : R) : a⁻¹*a = 1 := by
    apply heq
    have h₁ := mn a⁻¹ a
    have h₂ := inn a
    have h₃ : dh ((a⁻¹).val*a.val) 1 = dh a.val⁻¹ (a⁻¹).val := by
      conv_lhs => arg 2; rw [← inv_mul_cancel a.val]
      rw [dh_right, dh_comm]
    have t₁ := dh_tri (a⁻¹*a).val ((a⁻¹).val*a.val) 1
    rw [dh_comm (a⁻¹*a).val ((a⁻¹).val*a.val), h₃] at t₁
    have t₂ := dh_tri (a⁻¹*a).val 1 (1:R).val
    omega
  let : Group R := Group.ofLeftAxioms assocR oneR invR
  have lowS (s:S) : Low (p s) := by have H := hc s s.prop; unfold Low; omega
  let label (s : S) : R := near (p s) (lowS s)
  have hlab (s : S) : 25*dh (p s) (label s).val ≤ n := near_spec (p s) (lowS s)
  have sq (s : S) : label s * label s = 1 := by
    apply heq
    have h := mn (label s) (label s)
    have H := hi s s.prop
    have hL := hlab s
    have T := dh_mul_le (p s) (p s) (label s).val (label s).val
    have t₁ := dh_tri (label s*label s:R).val ((label s).val*(label s).val) (p s * p s)
    rw [dh_comm (label s*label s:R).val ((label s).val*(label s).val), dh_comm ((label s).val*(label s).val) (p s*p s)] at t₁
    have t₂ := dh_tri (p s * p s) 1 (1:R).val
    have t₃ := dh_tri (label s*label s:R).val (p s * p s) (1:R).val
    omega
  have label_inj : Function.Injective label := by
    intro s t he
    apply Subtype.ext
    by_contra h
    have H := hs s s.prop t t.prop h
    have sL := hlab s
    have tL := hlab t
    have T := dh_tri (p s) (label s).val (p t)
    rw [he, dh_comm (label t).val (p t)] at T
    rw [he] at sL
    omega
  let B := univ.filter fun a : R ↦ a*a = 1
  have hb : S.card ≤ B.card := by
    let f (s : S) : B := ⟨label s, mem_filter.mpr ⟨mem_univ _, sq s⟩⟩
    have hf : Function.Injective f := fun _ _ e ↦ label_inj (congrArg Subtype.val e)
    simpa using Fintype.card_le_of_injective f hf
  obtain ⟨e,he⟩ := power_two_of_many_involutions (G := R) (by change 3*Fintype.card R < 4*B.card; rw [Fintype.card_coe]; omega)
  rw [Fintype.card_coe] at he
  have hBR : B.card ≤ R.card := by simpa [B] using B.card_le_univ
  exact ⟨e,by omega,by omega⟩

end Erdos713.Latin
