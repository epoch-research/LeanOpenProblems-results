import Submission.ThreeForms
import Submission.TriLoad

/-! # Finite all-pairs gauge obstruction on proper split-unit diagrams -/

namespace Erdos104.TriForbidden
open Finset GaugeLayer TwoHigh TriLoad
universe u v w

/-- Three shared sites force the two carriers to agree, so *every* site of each retained
triple belongs to the same normalized unit form. Hence no two centers survive. -/
theorem cap {F I E : Type*} [Field F] [Fintype I] [Fintype E] (D : Diagram F I E)
    {m K : ℕ} {J : Finset E} (pairCap : D.PairCap K)
    (proper : Set.InjOn (fun e ↦ (D.Z e,D.W e)) J) (s : Result D m J) :
    Fintype.card I ≤ 2*K*m := by
  classical
  let n := Fintype.card I
  by_contra! hn
  change 2*K*m < n at hn
  let A := s.marks.image (fun e ↦ D.site e s.a)
  have hsub : s.marks.image (edge D s.a s.b) ⊆ A ×ˢ univ := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image.mpr ⟨e,he,rfl⟩,mem_univ _⟩
  have hs : s.marks.card ≤ K*(A.card*n) := by
    have hi := card_le_card hsub
    rw [card_product,card_univ] at hi
    exact (project D pairCap s.ab s.marks).trans (Nat.mul_le_mul_left _ hi)
  have ha : 3 ≤ A.card := by
    by_contra! hA
    have hc : n^2 ≤ (2*K*m)*n := calc
      n^2 ≤ m*s.marks.card := s.many
      _ ≤ m*(K*(A.card*n)) := Nat.mul_le_mul_left _ hs
      _ ≤ m*(K*(2*n)) := by gcongr; omega
      _ = _ := by ring
    exact hc.not_gt (by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hn (by omega))
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin 3) (β:=A) (by simpa using ha)
  let f (i : Fin 3) : I := (a i).val
  have hf : Function.Injective f := Subtype.val_injective.comp a.injective
  have hpair (i : Fin 3) : tagged D s.L (f i) ∧ tagged D s.V (f i) := by
    obtain ⟨e,he,hei⟩ := mem_image.mp (a i).prop
    change tagged D s.L (a i).val ∧ tagged D s.V (a i).val
    rw [←hei]; exact ⟨(s.first e he).1,(s.second e he).1⟩
  obtain ⟨t,ht⟩ := ThreeForms.proportional (D.z ∘ f) (D.w ∘ f) (D.z_inj.comp hf) (D.w_inj.comp hf)
    s.L s.V s.Lne (fun i ↦ (hpair i).1) (fun i ↦ (hpair i).2)
  have hne : t≠0 := by intro hz; exact s.Vne (by simpa [hz] using ht.symm)
  have allOn (e) (he : e∈s.marks) (i) : tagged D s.L (D.site e i) := by
    have exhaust : ∀ (a b c i : Fin 3), a≠b → a≠c → b≠c → i=a ∨ i=b ∨ i=c := by decide
    rcases exhaust _ _ _ i s.ab s.ac s.bc with rfl|rfl|rfl
    · exact (s.first e he).1
    · exact (s.first e he).2
    · have hv := (s.second e he).2
      unfold tagged at hv
      rw [←ht,ThreeForms.quad_smul] at hv
      exact (mul_eq_zero.mp hv).resolve_left hne
  have h1 : s.marks.card ≤ 1 := card_le_one.mpr fun e he j hj ↦
    proper (s.sub he) (s.sub hj) (ThreeForms.same_center D _ s.Lne (allOn e he) (allOn j hj))
  have hA : A.card ≤ s.marks.card := card_image_le
  omega

/-- The entire finite obstruction. There is a single requested gain accuracy and size
threshold, chosen using `d,K,R` *before* the function field, gauges or marks exist. -/
theorem all_pairs (d K R : ℕ) (hd : 0 < d) : ∃ m : ℕ, 0 < m ∧ ∃ N : ℕ,
    ∀ {F : Type u} {I : Type v} {E : Type w} [Field F] [CharZero F] [Fintype I] [Fintype E]
      (D : Diagram F I E) (J : Finset E) (γ : I → Fˣ) (h : F → ℤ) (H : ℤ),
      HeightCut.Rules h → D.PairCap K → Set.InjOn (fun e ↦ (D.Z e,D.W e)) J →
      Fintype.card I^2 ≤ d*J.card → (∀ e∈J, ∃ a b, a≠b ∧ High D h H R e a b) →
      (∀ e∈J, ∀ a b, a≠b → small D γ h H m e a b) → Fintype.card I < N := by
  obtain ⟨m,hm,hD⟩ := TriLoad.double.{u,v,w} d K R hd
  refine ⟨m,hm,max m (2*K*m+1),?_⟩
  intro F I E _ _ _ _ D J γ h H rh hK inj dense high low
  by_contra! hn
  obtain ⟨s⟩ := hD D J γ h H rh hK dense ((le_max_left _ _).trans hn) high low
  have hb := cap D hK inj s
  have hn' := (le_max_right _ _).trans hn
  omega

end Erdos104.TriForbidden
