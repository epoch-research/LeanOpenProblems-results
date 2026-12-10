import Submission.ShadowMomentSampling

/-! Finite two-colour Ramsey focusing and the local compatible-sample estimate. -/
namespace Shadow713.Marked
open Finset Function
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

private def Mono {X : Type*} (r : ℕ) (c : Finset X → Bool) (p : Bool) (s : Finset X) :=
  ∀ u ⊆ s, u.card = r → c u = p

private def Ram (r a b N : ℕ) := ∀ (X : Type) (S : Finset X), N ≤ S.card → ∀ c : Finset X → Bool,
  (∃ s ⊆ S, a ≤ s.card ∧ Mono r c true s) ∨ (∃ s ⊆ S, b ≤ s.card ∧ Mono r c false s)

private theorem mono_join {X : Type*} {r : ℕ} {v : X} {s : Finset X} {c : Finset X → Bool} {p : Bool}
    (h : Mono (r+1) c p s) (h' : Mono r (fun u ↦ c (insert v u)) p s) : Mono (r+1) c p (insert v s) := by
  intro u hu hcard
  by_cases hv : v ∈ u
  · rw [← insert_erase hv]; apply h'
    · intro x hx; exact (mem_insert.mp (hu (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
    · rw [card_erase_of_mem hv,hcard]; omega
  · exact h u (fun x hx ↦ (mem_insert.mp (hu hx)).resolve_left fun e ↦ hv (e ▸ hx)) hcard

private theorem ram_exists (r a b : ℕ) : ∃ N, Ram r a b N := by
  induction r generalizing a b with
  | zero =>
    refine ⟨max a b,fun X S hs c ↦ ?_⟩
    cases he : c ∅ with
    | false => exact Or.inr ⟨S,Subset.rfl,(le_max_right ..).trans hs,fun u _ hu ↦ (card_eq_zero.mp hu) ▸ he⟩
    | true => exact Or.inl ⟨S,Subset.rfl,(le_max_left ..).trans hs,fun u _ hu ↦ (card_eq_zero.mp hu) ▸ he⟩
  | succ r ih =>
    induction a generalizing b with
    | zero => exact ⟨0,fun _ _ _ _ ↦ Or.inl ⟨∅,empty_subset _,by simp,by simp [Mono]⟩⟩
    | succ a ia =>
      induction b with
      | zero => exact ⟨0,fun _ _ _ _ ↦ Or.inr ⟨∅,empty_subset _,by simp,by simp [Mono]⟩⟩
      | succ b ib =>
        obtain ⟨A,hA⟩ := ia (b+1)
        obtain ⟨B,hB⟩ := ib
        obtain ⟨N,hN⟩ := ih A B
        refine ⟨N+1,fun X S hs c ↦ ?_⟩
        obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < S.card)
        have hs' : N ≤ (S.erase v).card := by rw [card_erase_of_mem hv]; omega
        rcases hN X _ hs' (fun u ↦ c (insert v u)) with ⟨s,hs,hn,hp⟩|⟨s,hs,hn,hp⟩
        · have hsub := hs.trans (erase_subset v S)
          rcases hA X s hn c with ⟨t,ht,hc,hm⟩|⟨t,ht,hc,hm⟩
          · have hvt : v ∉ t := fun h ↦ notMem_erase v S (hs (ht h))
            exact Or.inl ⟨insert v t,insert_subset hv (ht.trans hsub),by simpa [card_insert_of_notMem hvt] using Nat.succ_le_succ hc,
              mono_join hm (fun u hu ↦ hp u (hu.trans ht))⟩
          · exact Or.inr ⟨t,ht.trans hsub,hc,hm⟩
        · have hsub := hs.trans (erase_subset v S)
          rcases hB X s hn c with ⟨t,ht,hc,hm⟩|⟨t,ht,hc,hm⟩
          · exact Or.inl ⟨t,ht.trans hsub,hc,hm⟩
          · have hvt : v ∉ t := fun h ↦ notMem_erase v S (hs (ht h))
            exact Or.inr ⟨insert v t,insert_subset hv (ht.trans hsub),by simpa [card_insert_of_notMem hvt] using Nat.succ_le_succ hc,
              mono_join hm (fun u hu ↦ hp u (hu.trans ht))⟩

/-- A single constant, independent of the set of sampled entries. -/
theorem triple_ramsey : ∃ b : ℕ, ∀ c : Finset (Fin b) → Bool, ∃ (f : Fin 7 ↪ Fin b) (p : Bool),
    ∀ u ⊆ univ.image f, u.card = 3 → c u = p := by
  obtain ⟨b,hb⟩ := ram_exists 3 7 7
  refine ⟨b,fun c ↦ ?_⟩
  have aux (p : Bool) (s : Finset (Fin b)) (hs : 7 ≤ s.card) (hm : Mono 3 c p s) :
      ∃ (f : Fin 7 ↪ Fin b) (p : Bool), ∀ u ⊆ univ.image f, u.card = 3 → c u = p := by
    let e : Fin 7 ↪ s := (Fin.castLEEmb hs).trans s.equivFin.symm.toEmbedding
    refine ⟨e.trans (Function.Embedding.subtype _),p,fun u hu ↦ hm u (hu.trans ?_)⟩
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact (e i).property
  rcases hb _ univ (by simp) c with ⟨s,_,hs,hm⟩|⟨s,_,hs,hm⟩ <;> exact aux _ s hs hm

open Moment

/-- A sample either uses an incompatible ordered pair or exposes a charged
triple. Expressing the loss in cubic mass avoids rounding small block sizes. -/
theorem sample_cubic {X : Type*} (A : Finset X) (bad : Finset (X × X)) (hit : Finset (Finset X))
    (hh : ∀ u ∈ hit, u.card ≤ 3) (b : ℕ)
    (h : ∀ f : Fin b → A, (∃ i j, i ≠ j ∧ ((f i).val,(f j).val) ∈ bad) ∨
      ∃ u ∈ hit, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (f i).val ∈ u ∧ (f j).val ∈ u ∧ (f k).val ∈ u) :
    (A.card : ℝ)^3 ≤ (b:ℝ)^2 * bad.card * A.card + 27*(b:ℝ)^3 * hit.card := by
  by_cases hem : A.card = 0
  · simp [hem]; positivity
  have hpos : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hem
  let : Nonempty A := A.card_pos.mp (Nat.pos_of_ne_zero hem) |>.to_subtype
  have hv (U : Finset X) : prob (fun x : A ↦ x.val ∈ U) ≤ U.card / (A.card : ℝ) := by
    classical
    rw [prob_eq,Fintype.card_coe]; gcongr
    apply card_le_card_of_injOn (fun a : A ↦ a.val) _ Subtype.val_injective.injOn
    intro a ha; simpa using ha
  have he (x : X) : prob (fun y : A ↦ y.val = x) ≤ 1 / (A.card : ℝ) := by simpa using hv {x}
  let E (a : (Fin b × Fin b) × (X × X)) (f : Fin b → A) :=
    a.1.1 ≠ a.1.2 ∧ (f a.1.1).val = a.2.1 ∧ (f a.1.2).val = a.2.2
  have hE (a) : prob (E a) ≤ (1 / (A.card : ℝ))^2 := by
    by_cases hij : a.1.1 = a.1.2
    · simp [E,hij,prob_eq]
    refine (prob_mono (fun f (hf : E a f) ↦ hf.2)).trans ?_
    rw [prob_two hij (fun x : A ↦ x.val = a.2.1) (fun x : A ↦ x.val = a.2.2),sq]; gcongr <;> first | exact prob_nonneg _ | exact he _
  let F (a : (Fin b × Fin b × Fin b) × Finset X) (f : Fin b → A) :=
    let i := a.1.1; let j := a.1.2.1; let k := a.1.2.2
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (f i).val ∈ a.2 ∧ (f j).val ∈ a.2 ∧ (f k).val ∈ a.2
  have hF (a) (ha : a.2 ∈ hit) : prob (F a) ≤ (3 / (A.card : ℝ))^3 := by
    by_cases h1 : a.1.1 = a.1.2.1
    · simp [F,h1,prob_eq]; positivity
    by_cases h2 : a.1.1 = a.1.2.2
    · simp [F,h2,prob_eq]; positivity
    by_cases h3 : a.1.2.1 = a.1.2.2
    · simp [F,h3,prob_eq]; positivity
    refine (prob_mono (fun f (hf : F a f) ↦ hf.2.2.2)).trans ?_
    rw [prob_three _ _ _ h1 h2 h3 (fun x : A ↦ x.val ∈ a.2) (fun x : A ↦ x.val ∈ a.2) (fun x : A ↦ x.val ∈ a.2),show (3 / (A.card : ℝ))^3 = (3 / A.card)*(3 / A.card)*(3 / A.card) by ring]
    have hy : prob (fun x : A ↦ x.val ∈ a.2) ≤ 3/(A.card:ℝ) := (hv _).trans <| by gcongr; exact_mod_cast hh _ ha
    gcongr <;> exact prob_nonneg _
  let P (f : Fin b → A) := ∃ i j, i ≠ j ∧ ((f i).val,(f j).val) ∈ bad
  let Q (f : Fin b → A) := ∃ u ∈ hit, ∃ i j k, F ((i,j,k),u) f
  have hp := prob_union_bound (P := P) (univ ×ˢ bad) E (by
    rintro f ⟨i,j,hij,hm⟩; exact ⟨((i,j),_),mem_product.mpr ⟨mem_univ _,hm⟩,hij,rfl,rfl⟩)
  have hq := prob_union_bound (P := Q) (univ ×ˢ hit) F (by
    rintro f ⟨u,hu,i,j,k,hf⟩; exact ⟨((i,j,k),u),mem_product.mpr ⟨mem_univ _,hu⟩,hf⟩)
  have hp' := hp.trans (sum_le_sum fun a _ ↦ hE a)
  have hq' := hq.trans (sum_le_sum fun a ha ↦ hF a (mem_product.mp ha).2)
  have hz := prob_split (P := fun _ : Fin b → A ↦ True) (Q := P) (R := Q) (fun f _ ↦ h f)
  have hone : prob (fun _ : Fin b → A ↦ True) = 1 := by simpa only [prob,bit,if_true] using avg_const (X := Fin b → A) 1
  rw [hone] at hz
  have ht := hz.trans (add_le_add hp' hq')
  simp only [sum_const,card_product,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at ht
  field_simp [hpos.ne'] at ht
  linarith only [ht]

end
end Shadow713.Marked
