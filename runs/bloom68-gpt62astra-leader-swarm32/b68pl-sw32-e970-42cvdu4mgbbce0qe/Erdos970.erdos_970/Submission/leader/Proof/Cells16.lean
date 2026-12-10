import Submission.Proof.Catalog16

/-!
# Arithmetic and price constraints for a concrete family of colored sampled cells

All estimates are on the actual natural-prime cell sets defined in `Catalog16`.
The period bound is multiplicative over disjoint cells; the discrepancy cap
for the diluted histogram only depends on the number of slots, even when
there are repeated slots or some colored cells are empty.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Cells16
open Finset
open Catalog16 (cell)

theorem mem_cell (P S : Finset ℕ) (c : P→ℕ) (r : List ℕ) (χ : P→Fin r.length)
    (i : Fin r.length) {q : ℕ} : q∈cell P S c r χ i ↔
      ∃ hq : q∈P,q∈S ∧ χ ⟨q,hq⟩=i ∧ c ⟨q,hq⟩=r.get i := by
  classical
  constructor
  · intro hp
    obtain ⟨⟨z,hz⟩,hz',rfl⟩ := mem_image.mp hp
    exact ⟨hz,(mem_filter.mp hz').2⟩
  · rintro ⟨hq,hp⟩
    exact mem_image.mpr ⟨⟨q,hq⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

/-- Complete period of the colored prime tests divides the full sampled prime
product (no `m`-fold power of the sample period). For numerical `≤` one also
assumes that the full period is positive. -/
theorem cell_period (P S : Finset ℕ) (c : P→ℕ) (r : List ℕ) (χ : P→Fin r.length) :
    (∏i, ∏p∈cell P S c r χ i,p) ∣ ∏p∈S,p := by
  classical
  have dis : (↑(univ : Finset (Fin r.length)) : Set _).PairwiseDisjoint (cell P S c r χ) :=
    fun i _ j _ hi ↦ Catalog16.cell_disjoint P S c r χ i j hi
  rw [←prod_biUnion dis]
  apply prod_dvd_prod_of_subset
  exact biUnion_subset.mpr (fun i _ ↦ (Catalog16.cell_sub P S c r χ i).trans inter_subset_right)

/-- One cell's actual Euler mass is dominated by the complete sampled cost
bin. This is uniform in every coloring with no balanced-color requirement. -/
theorem cell_density (P S : Finset ℕ) (c : P→ℕ) (r : List ℕ) (χ : P→Fin r.length)
    (i : Fin r.length) :
    (∑p∈cell P S c r χ i,1/(p:ℝ)) ≤
      Center16.bin c (Catalog16.mark P S (fun p ↦ 1/(p:ℝ))) (r.get i) := by
  classical
  unfold cell Center16.bin Catalog16.mark
  rw [sum_image Subtype.val_injective.injOn, sum_filter]
  apply sum_le_sum
  intro p _
  by_cases hs : (p:ℕ)∈S <;> by_cases hc : c p=r.get i <;> by_cases hk : χ p=i <;> simp only [hs,hc,hk,if_true,if_false,and_true,and_false,le_refl]
  all_goals positivity

/-- Relative weight product of a sampled cost pattern. -/
noncomputable def mass (r : List ℕ) (h : ℕ→ℝ) : ℝ := (r.map h).prod

theorem mass_ofFn (r : List ℕ) (h : ℕ→ℝ) : (∏i : Fin r.length,h (r.get i))=mass r h := by
  unfold mass
  rw [←List.prod_ofFn]
  change (List.ofFn (h ∘ r.get)).prod=_
  rw [←List.map_ofFn, List.ofFn_get]

/-- Uniform cost of color transfer on patterns having at most `m` slots. -/
theorem factor_upper (r : List ℕ) (m : ℕ) (hr : r.length ≤ m) :
    Adapter16.factor r ≤ (m+1:ℝ)^m := by
  have hm : 1≤(Adapter16.mult r:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Adapter16.mult_pos r).ne'
  calc
    Adapter16.factor r ≤ (r.length:ℝ)^r.length := div_le_self (by positivity) hm
    _ ≤ (m+1:ℝ)^r.length := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr.trans (Nat.le_succ m)) _
    _ ≤ _ := pow_le_pow_right₀ (by have := Nat.cast_nonneg (α:=ℝ) m; linarith) hr

/-- Convert a raw, centered fixed-color moment cap into a power-saving bound
on the size of the actual uncolored catalog. Compared to a full-bin threshold
`NH/w^b`, the normalization `H` cancels completely. The only inequality left
on parameters, `(m+1)^m · w^b · w^(a/k) ≤ w^η`, has no arithmetic data. -/
theorem priced_catalog (P S : Finset ℕ) {T : ℕ} [NeZero T] (c : P→ℕ)
    (l : List P) (r : List ℕ) [Nonempty (Fin r.length)] (hl : l.Nodup)
    (hfull : ∀p,p∈l) (ho : l.Pairwise (fun p q ↦ c q≤c p)) (hr : r.Pairwise (·≥·))
    (J : Fin T→Finset ℕ) (u : Fin T→ℕ→ℝ) (F : Fin T→ℕ→ℕ→Prop)
    [∀i j p,Decidable (F i j p)] (k m : ℕ) (K D HN C : ℝ) (hm : r.length ≤ m)
    (hK : 0 < K) (hC : 0<C) (hD : 0<D) (hHN : 0<HN)
    (hp : (m+1:ℝ)^m * D * C ≤ K)
    (h : ∀ χ : P → Fin r.length, Color16.ave (fun x ↦ |∑j∈J x, u x j*
      ((∏i : Fin r.length, ∑p∈cell P S c r χ i, if F x j p then (1:ℝ) else 0) -
       ∏i : Fin r.length, ∑p∈cell P S c r χ i, 1/(p:ℝ))|^(k+1)) ≤ (HN/K)^(k+1)) :
    ((univ.filter (fun x ↦ HN/D ≤ |Catalog16.defect c l r (J x) (u x)
      (fun j ↦ Catalog16.mark P S (fun p ↦ if F x j p then 1 else 0))
      (Catalog16.mark P S (fun p ↦ 1/(p:ℝ)))|)).card:ℝ) ≤ T/C^(k+1) := by
  classical
  let s := (univ.filter (fun x ↦ HN/D ≤ |Catalog16.defect c l r (J x) (u x)
      (fun j ↦ Catalog16.mark P S (fun p ↦ if F x j p then 1 else 0))
      (Catalog16.mark P S (fun p ↦ 1/(p:ℝ)))|)).card
  have hcount := Catalog16.catalog_from_cells P S c l r hl hfull ho hr J u F k _ (HN/D)
    (div_nonneg hHN.le hD.le) h
  change (s:ℝ)*(HN/D)^(k+1) ≤ (T:ℝ)*_*(HN/K)^(k+1) at hcount
  have hc0 : 0 ≤ Adapter16.factor r := by unfold Adapter16.factor; positivity
  have hfrac : Adapter16.factor r * (HN/K) ≤ (HN/D)/C := by
    calc
      _ = (Adapter16.factor r*D*C)/K * ((HN/D)/C) := by field_simp
      _ ≤ 1*((HN/D)/C) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_one hK]
        exact le_trans (by gcongr; exact factor_upper r m hm) hp
      _ = _ := one_mul _
  have hb : (s:ℝ)*(HN/D)^(k+1) ≤ T*((HN/D)/C)^(k+1) := by
    refine hcount.trans ?_
    rw [mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hc0 (by positivity)) hfrac _) (by positivity)
  change (s:ℝ) ≤ (T:ℝ)/C^(k+1)
  have hc : 0 < (HN/D)^(k+1) := by positivity
  apply (mul_le_mul_iff_left₀ hc).mp
  exact hb.trans_eq (by rw [div_pow]; ring)

end Erdos970.Cells16
