import FormalConjecturesUtil

/-! # Sparse perturbations of a fixed binary coloring -/

open Finset

namespace Erdos138.Sparse

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- Flip the bit at a site if the independent label at that site is zero. -/
def mixBit {q : ℕ} (b : β → Bool) (σ : β → Fin q) (x : β) : Bool :=
  Bool.xor (b x) ((σ x).val == 0)

/-- All perturbation tables whose resulting coloring is constant with value `c` on `T`. -/
noncomputable def constTabs (q : ℕ) (b : β → Bool) (T : Finset β) (c : Bool) : Finset (β → Fin q) :=
  open scoped Classical in univ.filter fun σ => ∀ x ∈ T, mixBit b σ x = c

/-- Tables whose resulting coloring is monochromatic on `T`. -/
noncomputable def monoTabs (q : ℕ) (b : β → Bool) (T : Finset β) : Finset (β → Fin q) :=
  constTabs q b T false ∪ constTabs q b T true

/-- Avoid every monochromatic set in a family of templates. -/
noncomputable def goodTabs (q : ℕ) (b : β → Bool) (F : Finset (Finset β)) : Finset (β → Fin q) :=
  univ \ F.biUnion (monoTabs q b)

@[simp] theorem mem_monoTabs_iff {q : ℕ} (b : β → Bool) (T : Finset β) (σ : β → Fin q) :
    σ ∈ monoTabs q b T ↔ ∃ c : Bool, ∀ x ∈ T, mixBit b σ x = c := by
  classical
  simp only [monoTabs, constTabs, mem_union, mem_filter, mem_univ, true_and, Bool.exists_bool]

@[simp] theorem mem_goodTabs_iff {q : ℕ} (b : β → Bool) (F : Finset (Finset β)) (σ : β → Fin q) :
    σ ∈ goodTabs q b F ↔ ∀ t ∈ F, ∀ c : Bool, ∃ x ∈ t, mixBit b σ x ≠ c := by
  classical
  simp [goodTabs]

theorem card_constTabs_le {q : ℕ} (hq : 2 ≤ q) (b : β → Bool) (T : Finset β) (c : Bool) :
    ((constTabs q b T c).card : ℝ) ≤ (1 - 1/(q:ℝ))^T.card * (Fintype.card (β → Fin q) : ℝ) := by
  classical
  let z : Fin q := ⟨0, by omega⟩
  let S (x : β) : Finset (Fin q) := if x ∈ T then (if b x = c then univ.erase z else {z}) else univ
  have hs : constTabs q b T c = Fintype.piFinset S := by
    ext σ
    simp only [constTabs, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h x
      by_cases hx : x ∈ T
      · have h' := h x hx
        by_cases hz : σ x = z
        · have hv : (σ x).val = 0 := by rw [hz]
          cases hb : b x <;> cases c <;> simp_all [mixBit,S]
        · have hv : (σ x).val ≠ 0 := by intro h; apply hz; exact Fin.ext h
          cases hb : b x <;> cases c <;> simp_all [mixBit,S]
      · simp [S,hx]
    · intro h x hx
      have h' := h x
      by_cases hz : σ x = z
      · have hv : (σ x).val = 0 := by rw [hz]
        cases hb : b x <;> cases c <;> simp_all [mixBit,S]
      · have hv : (σ x).val ≠ 0 := by intro h; apply hz; exact Fin.ext h
        cases hb : b x <;> cases c <;> simp_all [mixBit,S]
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0:ℝ) < q := by linarith
  have hd : (1 - 1/(q:ℝ)) * q = q - 1 := by field_simp
  have hpoint (x : β) : ((S x).card : ℝ) ≤ (if x ∈ T then (1 - 1/(q:ℝ)) else 1) * q := by
    by_cases hx : x ∈ T
    · rw [if_pos hx, hd]
      by_cases hb : b x = c
      · simp [S,hx,hb,Finset.card_erase_of_mem (mem_univ z),Nat.cast_sub (by omega : 1 ≤ q)]
      · simp [S,hx,hb]; linarith
    · simp [S,hx]
  calc
    ((constTabs q b T c).card : ℝ) = ∏ x, ((S x).card : ℝ) := by simp [hs]
    _ ≤ ∏ x, (if x ∈ T then (1 - 1/(q:ℝ)) else 1) * (q:ℝ) :=
      Finset.prod_le_prod (by intros; positivity) (fun x _ => hpoint x)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem]
      simp

theorem card_monoTabs_le {q : ℕ} (hq : 2 ≤ q) (b : β → Bool) (T : Finset β) :
    ((monoTabs q b T).card : ℝ) ≤ 2 * (1 - 1/(q:ℝ))^T.card * (Fintype.card (β → Fin q) : ℝ) := by
  have hu : (monoTabs q b T).card ≤ (constTabs q b T false).card + (constTabs q b T true).card :=
    Finset.card_union_le _ _
  have hur : ((monoTabs q b T).card : ℝ) ≤ (constTabs q b T false).card + (constTabs q b T true).card := by
    exact_mod_cast hu
  linarith [card_constTabs_le hq b T false, card_constTabs_le hq b T true]

theorem card_goodTabs_ge_half {q L : ℕ} (hq : 2 ≤ q) (b : β → Bool) (F : Finset (Finset β))
    (hL : ∀ t ∈ F, L ≤ t.card) (hsmall : 2 * (F.card:ℝ) * (1 - 1/(q:ℝ))^L ≤ 1/2) :
    (Fintype.card (β → Fin q) : ℝ) / 2 ≤ ((goodTabs q b F).card : ℝ) := by
  classical
  let H := F.biUnion (monoTabs q b)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have h0 : 0 ≤ 1 - 1/(q:ℝ) := by exact sub_nonneg.mpr ((div_le_one₀ (by positivity : (0:ℝ) < q)).mpr hq1)
  have h1 : 1 - 1/(q:ℝ) ≤ 1 := by linarith [show 0 ≤ 1/(q:ℝ) by positivity]
  have hbound : (H.card:ℝ) ≤ (Fintype.card (β → Fin q):ℝ)/2 := by
    calc (H.card:ℝ) ≤ ∑ t ∈ F, ((monoTabs q b t).card:ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s:=F) (t:=monoTabs q b))
         _ ≤ ∑ _t ∈ F, 2 * (1 - 1/(q:ℝ))^L * (Fintype.card (β → Fin q) : ℝ) := by
           refine Finset.sum_le_sum fun t ht => (card_monoTabs_le hq b t).trans ?_
           exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
             (pow_le_pow_of_le_one h0 h1 (hL _ ht)) (by positivity)) (by positivity)
         _ = (2 * (F.card:ℝ) * (1 - 1/(q:ℝ))^L) * (Fintype.card (β → Fin q) : ℝ) := by simp; ring
         _ ≤ _ := by simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (Fintype.card (β → Fin q):ℝ))
  have hel : (goodTabs q b F).card + H.card = Fintype.card (β → Fin q) := by
    simpa [goodTabs,H] using Finset.card_sdiff_add_card_eq_card (subset_univ H)
  have hel' : ((goodTabs q b F).card:ℝ) + H.card = Fintype.card (β → Fin q) := by exact_mod_cast hel
  linarith

end Erdos138.Sparse
