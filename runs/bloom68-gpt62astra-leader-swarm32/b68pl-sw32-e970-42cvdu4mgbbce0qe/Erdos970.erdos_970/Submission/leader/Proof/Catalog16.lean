import Submission.Proof.Center16

/-!
# From fixed-color row estimates to actual pattern catalogs

This module uses one concrete filtered prime set per slot of a color pattern,
one actual affine-hit predicate at each prime, and the reciprocals *in the same
sets* for centering. The resulting catalog counts the uncolored elementary
symmetric statistic. Separately, a genuine survivor discrepancy forces either
a discrepancy of the tiny core or a nonempty histogram pattern of the tested cost.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Catalog16
open Finset

noncomputable def defect (c : P → ℕ) (l : List P) (r : List ℕ)
    (J : Finset ι) (w : ι→ℝ) (z : ι→P→ℝ) (g : P→ℝ) : ℝ :=
  ∑ j∈J,w j*(Pattern16.hist c (z j) l r-Pattern16.hist c g l r)

private theorem defect_eq (c : P → ℕ) (l : List P) (r : List ℕ)
    (J : Finset ι) (w : ι→ℝ) (z : ι→P→ℝ) (g : P→ℝ) :
    defect c l r J w z g = (∑j∈J,w j*Pattern16.hist c (z j) l r) -
      (∑j∈J,w j)*Pattern16.hist c g l r := by
  simp [defect,mul_sub,sum_sub_distrib,sum_mul]

/-- A `hist_moment` adapter with the within-slot model explicitly subtracted;
rows and the signed weights may depend on the observation. -/
theorem centered [Fintype P] [DecidableEq P] [Fintype Ω] [Nonempty Ω]
    (c : P → ℕ) (l : List P) (r : List ℕ) [Nonempty (Fin r.length)]
    (hl : l.Nodup) (hfull : ∀p,p∈l) (ho : l.Pairwise (fun p q ↦ c q ≤ c p))
    (hr : r.Pairwise (·≥·)) (J : Ω → Finset ι) (w : Ω → ι → ℝ)
    (z : Ω → ι → P → ℝ) (g : P → ℝ) (k : ℕ) (M : ℝ)
    (h : ∀ χ : P → Fin r.length, Color16.ave (fun x ↦ |∑ j∈J x, w x j*
      (Color16.rainbow (Adapter16.weight c (z x j) r) χ -
        Color16.rainbow (Adapter16.weight c g r) χ)|^(k+1)) ≤ M) :
    Color16.ave (fun x ↦ |defect c l r (J x) (w x) (z x) g|^(k+1)) ≤
      (Adapter16.factor r)^(k+1)*M := by
  classical
  let J' (x : Ω) := J x ×ˢ (univ : Finset Bool)
  let w' (x : Ω) (q : ι × Bool) := if q.2 then w x q.1 else -w x q.1
  let z' (x : Ω) (q : ι × Bool) := if q.2 then z x q.1 else g
  have expand (x : Ω) (f : (P→ℝ)→ℝ) :
      (∑ q∈J' x,w' x q*f (z' x q)) = ∑ j∈J x,w x j*(f (z x j)-f g) := by
    rw [sum_product]
    apply sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    simp [w',z']; ring
  have h' (χ : P → Fin r.length) := calc
    Color16.ave (fun x ↦ |∑q∈J' x,w' x q*Color16.rainbow (Adapter16.weight c (z' x q) r) χ|^(k+1)) = _ :=
      congrArg Color16.ave (funext (fun x ↦ congrArg (fun a : ℝ ↦ |a|^(k+1))
        (expand x (fun t ↦ Color16.rainbow (Adapter16.weight c t r) χ))))
    _ ≤ M := h χ
  have out := Adapter16.hist_moment c l r hl hfull ho hr J' w' z' k M h'
  convert out using 1
  apply congrArg Color16.ave
  funext x
  exact congrArg (fun a : ℝ ↦ |a|^(k+1)) (expand x (fun t ↦ Pattern16.hist c t l r)).symm

/-- Exact Markov bound; with `Ω = Fin q` the right side uses precisely `q`. -/
theorem catalog [Fintype Ω] [Nonempty Ω] (F : Ω → ℝ) (τ : ℝ) (k : ℕ) (M : ℝ)
    (hτ : 0≤τ) (h : Color16.ave (fun x ↦ |F x|^k) ≤ M) :
    ((univ.filter (fun x ↦ τ≤|F x|)).card : ℝ)*τ^k ≤ Fintype.card Ω*M := by
  classical
  let B := univ.filter (fun x ↦ τ≤|F x|)
  have hB : ∀x∈B, τ^k ≤ |F x|^k := fun _ hx ↦ pow_le_pow_left₀ hτ (mem_filter.mp hx).2 k
  have hcard : 0<(Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
  have ht := (div_le_iff₀ hcard).mp h
  calc
    _ = ∑ _x∈B, τ^k := by simp [B]
    _ ≤ ∑x∈B, |F x|^k := sum_le_sum hB
    _ ≤ ∑x, |F x|^k := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ pow_nonneg (abs_nonneg _) _)
    _ ≤ _ := by simpa only [mul_comm M] using ht

section Cells

/-- The actual natural prime labels available to one slot: ambient list, mask,
color and cost class are simultaneous restrictions, not separate averages. -/
noncomputable def cell (P S : Finset ℕ) (c : P→ℕ) (r : List ℕ) (χ : P→Fin r.length)
    (i : Fin r.length) : Finset ℕ :=
  ((univ : Finset P).filter (fun (p : P) ↦ (p:ℕ)∈S ∧ χ p=i ∧ c p=r.get i)).image Subtype.val

theorem cell_disjoint (P S : Finset ℕ) (c : P→ℕ) (r : List ℕ) (χ : P→Fin r.length)
    (i j : Fin r.length) (hij : i≠j) : Disjoint (cell P S c r χ i) (cell P S c r χ j) := by
  classical
  rw [Finset.disjoint_left]
  intro p hi hj
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
  obtain ⟨t,ht,he⟩ := mem_image.mp hj
  obtain rfl : t=s := Subtype.ext he
  exact hij (((mem_filter.mp hs).2.2.1).symm.trans (mem_filter.mp ht).2.2.1)

theorem cell_sub (P S : Finset ℕ) (c : P→ℕ) (r : List ℕ) (χ : P→Fin r.length)
    (i : Fin r.length) : cell P S c r χ i ⊆ P ∩ S := by
  intro m hm
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  exact mem_inter.mpr ⟨p.2,(mem_filter.mp hp).2.1⟩

/-- A masked prime truth/weight, kept on the full ambient prime type. -/
noncomputable def mark (P S : Finset ℕ) (a : ℕ→ℝ) (p:P) : ℝ := if (p:ℕ)∈S then a p else 0

/-- The concrete finite-color statistic is exactly a product over natural-prime
panels of the form consumed by `Panel21.color_moment`. -/
theorem cells_exact (P S : Finset ℕ) (c : P→ℕ) (r : List ℕ) (χ : P→Fin r.length)
    (a : ℕ→ℝ) :
    Color16.rainbow (Adapter16.weight c (mark P S a) r) χ =
      ∏i : Fin r.length, ∑p∈cell P S c r χ i, a p := by
  classical
  unfold Color16.rainbow
  apply prod_congr rfl
  intro i _
  unfold cell
  rw [sum_image Subtype.val_injective.injOn, sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [Adapter16.weight, mark]
  split_ifs <;> tauto

/-- Core row empirical moment to the actual sparse-pattern catalog, parametrized
by natural-prime masks and a hit predicate. `T` can be an arbitrary test period.
No hypothesis that a *full*, rather than thinned, pattern is rare is used. -/
theorem catalog_from_cells (P S : Finset ℕ) {T : ℕ} [NeZero T] (c : P → ℕ)
    (l : List P) (r : List ℕ) [Nonempty (Fin r.length)] (hl : l.Nodup)
    (hfull : ∀p,p∈l) (ho : l.Pairwise (fun p q ↦ c q≤c p)) (hr : r.Pairwise (·≥·))
    (J : Fin T → Finset ℕ) (w : Fin T → ℕ → ℝ) (H : Fin T → ℕ → ℕ → Prop)
    [∀i j p,Decidable (H i j p)] (k : ℕ) (M τ : ℝ) (hτ : 0≤τ)
    (h : ∀ χ : P → Fin r.length, Color16.ave (fun x ↦ |∑j∈J x, w x j*
      ((∏i : Fin r.length, ∑p∈cell P S c r χ i, if H x j p then (1:ℝ) else 0) -
       ∏i : Fin r.length, ∑p∈cell P S c r χ i, 1/(p:ℝ))|^(k+1)) ≤ M) :
    ((univ.filter (fun x ↦ τ ≤ |defect c l r (J x) (w x)
      (fun j ↦ mark P S (fun p ↦ if H x j p then 1 else 0)) (mark P S (fun p ↦ 1/(p:ℝ)))|)).card:ℝ)*
      τ^(k+1) ≤ T*(Adapter16.factor r)^(k+1)*M := by
  have h' := centered c l r hl hfull ho hr J w (fun x j ↦ mark P S (fun p ↦ if H x j p then (1:ℝ) else 0))
    (mark P S (fun p ↦ 1/(p:ℝ))) k M (fun χ ↦ by simpa only [cells_exact] using h χ)
  simpa only [Fintype.card_fin, mul_assoc] using catalog _ τ _ _ hτ h'

end Cells

section Survivor

private theorem hist_nil (c : P→ℕ) (z : P→ℝ) (l : List P) :
    Pattern16.hist c z l [] = 1 := by
  induction l with
  | nil => simp [Pattern16.hist]
  | cons p l ih =>
    simp only [Pattern16.hist,List.sublists'_cons,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,List.map_cons]
    simp
    simpa [Pattern16.hist] using ih

private theorem defect_nil (c : P → ℕ) (l : List P) (J : Finset ι) (w : ι→ℝ)
    (z : ι→P→ℝ) (g : P→ℝ) : defect c l [] J w z g = 0 := by
  simp [defect,hist_nil]

private theorem model_unit (g : P→ℝ) (l : List P) (hg : ∀p∈l,g p∈Set.Icc 0 1) :
    (l.map (fun p ↦ 1-g p)).prod ∈ Set.Icc 0 1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have h := ih (fun q hq ↦ hg q (List.mem_cons_of_mem _ hq))
    have hp := hg p List.mem_cons_self
    exact ⟨mul_nonneg (sub_nonneg.mpr hp.2) h.1,
      (mul_le_mul_of_nonneg_right (sub_le_self _ hp.1) h.1).trans (by simpa using h.2)⟩

/-- True error against the full multiplicative Euler model. The reference mass
`Q≥0` of the first-stage (tiny core) may be different from its actual mass;
its absolute error costs at most twice separately, assuming shelf mass ≤1. -/
theorem genuine (c : P→ℕ) (l : List P) (x t : ℕ) (J : Finset ι) (w : ι→ℝ)
    (z : ι→P→ℝ) (g : P→ℝ) (Q : ℝ)
    (ho : l.Pairwise (fun p q ↦ c q≤c p)) (ht : ∀p∈l,c p≤t)
    (hw : ∀j∈J,0≤w j) (hz : ∀j∈J,∀p∈l,z j p∈Set.Icc 0 1)
    (hg : ∀p∈l,g p∈Set.Icc 0 1) (hσ : (l.map g).sum≤1) :
    |(∑j∈J,w j*(l.map (fun p ↦ 1-z j p)).prod)-Q*(l.map (fun p ↦ 1-g p)).prod| ≤
      Q*Pattern16.width c g l x t + 2*|(∑j∈J,w j)-Q| + Pattern16.err c l x J w z g := by
  let V := (l.map (fun p ↦ 1-g p)).prod
  let S := ∑j∈J,w j*(l.map (fun p ↦ 1-z j p)).prod
  let A := ∑j∈J,w j
  let U := Pattern16.val c g l false x t
  let L := Pattern16.val c g l true x t
  let E := Pattern16.err c l x J w z g
  have hV : V∈Set.Icc 0 1 := model_unit g l hg
  have hv : L ≤ V ∧ V ≤ U := Pattern16.sandwich c g l x t ho ht hg
  have hav : A*L-E ≤ S ∧ S ≤ A*U+E := Pattern16.sampled_pattern_model c l x t J w z g ho ht hw hz
  have ha : 0 ≤ A := sum_nonneg hw
  have hl : |S-A*V| ≤ A*(U-L)+E := by
    rw [abs_le]
    constructor
    · linarith only [hav.1,mul_le_mul_of_nonneg_left hv.2 ha]
    · linarith only [hav.2,mul_le_mul_of_nonneg_left hv.1 ha]
  have hw1 : U-L ≤ 1 := Pattern16.width_short c g l x t ho ht (fun p hp ↦ (hg p hp).1) hσ
  have hw0 : 0 ≤ U-L := sub_nonneg.mpr (hv.1.trans hv.2)
  have hw2 : (A-Q)*(U-L) ≤ |A-Q| := (mul_le_mul_of_nonneg_right (le_abs_self _) hw0).trans
    ((mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)).trans_eq (mul_one _))
  have hd := abs_sub_le S (A*V) (Q*V)
  rw [← sub_mul,abs_mul,abs_of_nonneg hV.1] at hd
  change |S-Q*V| ≤ Q*(U-L)+2*|A-Q|+E
  linarith only [hd,hl,hw2,mul_le_of_le_one_right (abs_nonneg (A-Q)) hV.2]

/-- Contrapositive in the units used by a sparse sampling detector. A row whose
TRUE surviving total exceeds the available width (on either side) either has
an abnormal tiny core or a nonempty cost pattern with a large grouped defect. -/
theorem diagnose (c : P→ℕ) (l : List P) (x t : ℕ) (J : Finset ι) (w : ι→ℝ)
    (z : ι→P→ℝ) (g : P→ℝ) (Q τ ε : ℝ) (he : 0≤ε)
    (ho : l.Pairwise (fun p q ↦ c q≤c p)) (ht : ∀p∈l,c p≤t)
    (hw : ∀j∈J,0≤w j) (hz : ∀j∈J,∀p∈l,z j p∈Set.Icc 0 1)
    (hg : ∀p∈l,g p∈Set.Icc 0 1) (hσ : (l.map g).sum≤1)
    (hbad : Q*Pattern16.width c g l x t + 2*τ + (Pattern16.pats c l x).card *ε <
      |(∑j∈J,w j*(l.map (fun p ↦ 1-z j p)).prod)-Q*(l.map (fun p ↦ 1-g p)).prod|) :
    τ < |(∑j∈J,w j)-Q| ∨ ∃ r∈Pattern16.pats c l x,r≠[] ∧ ε < |defect c l r J w z g| := by
  classical
  by_contra! h
  have hb (r) (hr : r ∈ Pattern16.pats c l x) : |defect c l r J w z g|≤ε := by
    by_cases hh : r=[]
    · simpa [hh,defect_nil] using he
    · exact h.2 r hr hh
  have hmass := ((Pattern16.pats c l x).sum_le_card_nsmul
    (fun r ↦ |defect c l r J w z g|) ε hb)
  simp only [nsmul_eq_mul,defect_eq] at hmass
  have hmain := genuine c l x t J w z g Q ho ht hw hz hg hσ
  unfold Pattern16.err at hmain
  linarith only [h.1,hmass,hmain,hbad]

end Survivor
end Erdos970.Catalog16
