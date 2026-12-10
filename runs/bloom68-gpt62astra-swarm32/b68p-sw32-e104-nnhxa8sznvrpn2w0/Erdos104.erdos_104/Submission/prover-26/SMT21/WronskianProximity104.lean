import Submission.SMT21.WronskianRoth104

/-! # A fixed finite set of places cannot carry large total proximity to moving targets

Over a one-variable function field, a target space and its multiples by the hyperplanes
give a pair of almost equal-dimensional spaces. Use their Wronskian, changing the local
basis at each potentially expensive matching place. -/
open scoped WithZero BigOperators
open TauCeti TauCeti.AlgebraicGeometry Finset
namespace Erdos104.Wronskian

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (H : IsFunctionField K F)

/-- The divisor with prescribed coefficients on a finite set and zero outside it. -/
noncomputable def onPlaces (s : Finset (Place K F)) (g : Place K F → ℤ) : Divisor K F :=
  ∑ P ∈ s, Finsupp.single P (g P)

lemma onPlaces_apply [DecidableEq (Place K F)] (s : Finset (Place K F)) (g : Place K F → ℤ) (P : Place K F) :
    onPlaces s g P = if P ∈ s then g P else 0 := by
  classical
  simp [onPlaces, Finsupp.finsetSum_apply, Finsupp.single_apply]

include H in
lemma degree_onPlaces [IsAlgClosed K] (s : Finset (Place K F)) (g : Place K F → ℤ) :
    Divisor.degree (onPlaces s g) = ∑ P ∈ s, g P := by
  simp [onPlaces, map_sum, Divisor.degree_single, fun (P : Place K F) =>
    P.degree_eq_one_of_isAlgClosed_of_isFunctionField H]

/-- A common pole divisor for given generators controls the whole constant span. -/
lemma span_poles_le {n : ℕ} (u : Fin n → F) {L : Divisor K F} (hL : 0 ≤ L)
    (hu : ∀ j, poles0 H (u j) ≤ L) {x : F} (hx : x ∈ Submodule.span K (Set.range u)) :
    poles0 H x ≤ L := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
  intro P
  have hc (i : Fin n) (_ : i ∈ univ) : AtLeast P.valuation 0 (algebraMap K F (c i)) :=
    (atLeast_iff_ord ..).2 (.inr (by rw [P.ord_algebraMap]))
  have hsum := AtLeast.sum_smul (l := -(L P)) hc (fun i _ =>
    (atLeast_neg_poles H P (u i)).mono (neg_le_neg <| hu i P))
  rw [atLeast_iff_ord] at hsum
  have hLP : 0 ≤ L P := hL P
  rw [poles0_apply]
  rcases hsum with he|he
  · rw [he, P.ord_zero, neg_zero, max_self]; exact hLP
  · omega

/-- Cancel a common local scale and a constant change-of-generators factor in a Wronskian
order estimate. No residue-field coefficient bounds are involved. -/
private lemma transport_wr {n : ℕ} (P : Place K F) (D : Derivation K F F)
    {u v : Fin n → F} (h : ∀ j, u j ∈ Submodule.span K (Set.range v))
    (hu : wr D u ≠ 0) {t : F} (ht : t ≠ 0) {L : ℤ}
    (hL : AtLeast P.valuation L (wr D (fun j => t * v j))) :
    L ≤ n * P.ord t + P.ord (wr D u) := by
  obtain ⟨c,hc⟩ := wr_span_factor D u v h
  have hc' : algebraMap K F c * wr D v ≠ 0 := hc ▸ hu
  have hv := right_ne_zero_of_mul hc'
  have he := left_ne_zero_of_mul hc'
  rw [wr_scale, atLeast_iff_ord] at hL
  have hl := hL.resolve_left (mul_ne_zero (pow_ne_zero n ht) hv)
  rwa [hc, P.ord_mul he hv, P.ord_algebraMap, zero_add, ← P.ord_pow,
    ← P.ord_mul (pow_ne_zero n ht) hv] at ⊢

/-- A single Wronskian collects the selected local matches, counting at most one target
at each place. The derivative integrality/finite-pole hypotheses are supplied by FF19. -/
theorem fixed_proximity [IsAlgClosed K] (D : Derivation K F F)
    (hconst : ∀ x : F, D x = 0 → ∃ c : K, algebraMap K F c = x)
    (B : Divisor K F) (hB : 0 ≤ B)
    (hD : ∀ (P : Place K F) l x, AtLeast P.valuation l x →
      AtLeast P.valuation (l - (1+B P)) (D x))
    (hreg : ∀ P ∉ B.support, ∀ x, AtLeast P.valuation 0 x → AtLeast P.valuation 0 (D x))
    {q : ℕ} (a : Fin q → F) (S : Finset (Place K F)) :
    ∃ C : ℤ, ∀ f : F, C < height0 H f → ∀ pick : Place K F → Fin q,
      ∑ P ∈ S, max (P.ord (f - a (pick P))) 0 ≤ 3 * height0 H f + C := by
  classical
  obtain ⟨m,k,u,v,hm,hk,hu,hv,hsp⟩ := AnchorSpaces104.exists_anchor_spaces K a
  let L := (∑ i, poles0 H (u i)) + ∑ j, poles0 H (v j)
  have hL0 : 0 ≤ L := add_nonneg (sum_nonneg fun i _ => poles0_nonneg H (u i))
    (sum_nonneg fun j _ => poles0_nonneg H (v j))
  have hLu (i) : poles0 H (u i) ≤ L := le_add_of_le_of_nonneg
    (single_le_sum (fun j _ => poles0_nonneg H (u j)) (mem_univ i))
    (sum_nonneg fun j _ => poles0_nonneg H (v j))
  have hLv (j) : poles0 H (v j) ≤ L := le_add_of_nonneg_of_le
    (sum_nonneg fun i _ => poles0_nonneg H (u i))
    (single_le_sum (fun i _ => poles0_nonneg H (v i)) (mem_univ j))
  let N : ℤ := (k+m : ℕ)
  let M : Finset (Place K F) := S ∪ B.support
  let Loss : Divisor K F := onPlaces M fun P => N*N*(1+B P)
  let C : ℤ := max (2*Divisor.degree L) (N*Divisor.degree L + Divisor.degree Loss)
  refine ⟨C,?_⟩
  intro f hf pick
  let b := Fin.append v (fun j => f*u j)
  have h_bind : LinearIndependent K b := by
    apply append_indep_of_no_quot hu hv
    intro x hx y hy _ heq
    have h1 := (Divisor.strictMono_degree H).monotone (span_poles_le H v hL0 hLv hx)
    have h2 := (Divisor.strictMono_degree H).monotone (span_poles_le H u hL0 hLu hy)
    have h3 := height0_div_le H x y
    rw [← heq] at h3
    have hc1 : 2*Divisor.degree L ≤ C := le_max_left ..
    dsimp only [height0] at hf h3; omega
  have hb := wr_ne_zero_of_linearIndependent D hconst h_bind
  let E := poles0 H f + L
  let r := fun P : Place K F => max (P.ord (f - a (pick P))) 0
  let Z := onPlaces S r
  have order : (m : ℤ) • Z ≤ div0 H (wr D b) + (k+m) • E + Loss := by
    intro P
    obtain ⟨t,ht0,ht⟩ := P.exists_ne_zero_ord_eq (E P)
    have htf : AtLeast P.valuation (E P) t := (atLeast_iff_ord ..).2 (.inr ht.ge)
    have hpf : 0 ≤ poles0 H f P := poles0_nonneg H f P
    have hEntries (j) : AtLeast P.valuation 0 (t * b j) := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · change AtLeast _ _ (t * Fin.append v (fun j => f*u j) (Fin.castAdd m j))
        rw [Fin.append_left]
        refine (htf.mul (atLeast_neg_poles H P (v j))).mono ?_
        have := hLv j P; change 0 ≤ poles0 H f P + L P + -(poles0 H (v j) P); omega
      · change AtLeast _ _ (t * Fin.append v (fun j => f*u j) (Fin.natAdd k j))
        rw [Fin.append_right]
        refine (htf.mul ((atLeast_neg_poles H P f).mul (atLeast_neg_poles H P (u j)))).mono ?_
        have := hLu j P; change 0 ≤ poles0 H f P + L P + (-(poles0 H f P) + -(poles0 H (u j) P)); omega
    have hself : ∀ i, b i ∈ Submodule.span K (Set.range b) := fun i => Submodule.subset_span ⟨i,rfl⟩
    have hB' : 0 ≤ B P := hB P
    simp only [Finsupp.smul_apply, Finsupp.add_apply, zsmul_eq_mul, nsmul_eq_mul, Z, Loss,
      onPlaces_apply, div0_apply, Nat.cast_add]
    by_cases hP : P∈M
    · rw [if_pos hP]
      by_cases hr : P∈S ∧ 0 < P.ord (f-a (pick P))
      · rw [if_pos hr.1]
        let w := Fin.append v (fun j => (f-a (pick P))*u j)
        have ha : AtLeast P.valuation (r P) (f-a (pick P)) :=
          (atLeast_iff_ord ..).2 (.inr (max_eq_left hr.2.le).le)
        let levels := Fin.append (fun _ : Fin k => (0:ℤ)) (fun _ : Fin m => r P)
        have hlev : ∀ j, AtLeast P.valuation (levels j) (t*w j) := by
          refine Fin.addCases (fun j => ?_) (fun j => ?_)
          · exact (by simpa only [w,levels,Fin.append_left,b] using hEntries (Fin.castAdd m j))
          · simp only [w, levels, Fin.append_right]
            refine (htf.mul (ha.mul (atLeast_neg_poles H P (u j)))).mono ?_
            have := hLu j P; change _ ≤ poles0 H f P + L P + (r P + -(poles0 H (u j) P)); omega
        have hh := transport_wr P D (mem_span_shifted u v (a (pick P)) f (hsp _)) hb ht0
          (atLeast_wr D P.valuation (b := 1+B P) (by omega) (hD P) _ levels hlev)
        rw [Fin.sum_univ_add] at hh
        simp only [levels, Fin.append_left, Fin.append_right, sum_const_zero, sum_const,
          card_univ, Fintype.card_fin, zero_add, nsmul_eq_mul, ht, Nat.cast_add] at hh
        dsimp only [N]; push_cast; linarith
      · have hzero : (if P ∈ S then r P else 0) = 0 := by
          by_cases hp : P∈S
          · rw [if_pos hp]; exact max_eq_right (not_lt.mp fun hh => hr ⟨hp,hh⟩)
          · rw [if_neg hp]
        rw [hzero, mul_zero]
        have hh := transport_wr P D hself hb ht0 (atLeast_wr D P.valuation (b := 1+B P)
          (by omega) (hD P) _ (fun _ => 0) hEntries)
        simp only [sum_const_zero, zero_sub, ht, Nat.cast_add] at hh
        dsimp only [N]; push_cast; linarith
    · rw [if_neg hP, if_neg (fun h => hP (mem_union_left _ h)), mul_zero, add_zero]
      have hh := transport_wr P D hself hb ht0 (atLeast_wr_integral D P.valuation
        (hreg _ (fun h => hP (mem_union_right _ h))) _ hEntries)
      rw [ht, Nat.cast_add, add_comm] at hh; exact hh
  have hupp := (Divisor.strictMono_degree H).monotone order
  simp only [Z, E, Divisor.degree_add, Divisor.degree_zsmul, degree_onPlaces H, div0_degree,
    map_nsmul, nsmul_eq_mul, zero_add, Nat.cast_add] at hupp
  have hR : 0 ≤ ∑ P ∈ S, r P := sum_nonneg (fun P _ => le_max_right ..)
  have hc2 : N*Divisor.degree L + Divisor.degree Loss ≤ C := le_max_right ..
  have hc0 : 0 ≤ C := (mul_nonneg (by decide) (Divisor.degree_nonneg hL0)).trans (le_max_left ..)
  have hnh : N ≤ 3*(m:ℤ) := by dsimp [N]; exact_mod_cast (show k+m≤3*m from by omega)
  have hm' : (1:ℤ) ≤ m := by exact_mod_cast hm
  have hfpos := height0_nonneg H f
  change ∑ P ∈ S, r P ≤ 3*height0 H f + C
  by_contra! he
  change (m : ℤ)*_ ≤ (k+m)*(height0 H f + Divisor.degree L) + Divisor.degree Loss at hupp
  push_cast [N] at hc2 hnh
  nlinarith [mul_nonneg (sub_nonneg.mpr hnh) hfpos,
    mul_nonneg (sub_nonneg.mpr hm') hc0,
    mul_pos (Nat.cast_pos.mpr hm : (0 : ℤ) < (m : ℤ)) (sub_pos.mpr he)]

end Erdos104.Wronskian
