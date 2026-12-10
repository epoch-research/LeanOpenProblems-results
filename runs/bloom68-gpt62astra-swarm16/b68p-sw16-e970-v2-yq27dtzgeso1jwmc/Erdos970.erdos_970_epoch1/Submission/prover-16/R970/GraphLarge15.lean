import Submission.R970.GraphPolySwitch15
import Submission.R970.GraphPolyScore15

/-! # Upper bound on genuinely defective prime slopes of a large rational graph

An integer-slope majorization applies a raw test on *one* physical graph, then
extends each integer coordinate to a complete period with the exact same test.
The final average is over all independent CRT phases; on the actual prime
slopes their residues were not random.
-/
noncomputable section
open Finset Erdos970.GraphSlope
open scoped Erdos970.GraphSlope
namespace Erdos970.GraphPoly

theorem mean_nonneg {S : Finset Nat.Primes} {f : Word S → ℝ} (h : ∀ w, 0 ≤ f w) :
    0 ≤ mean S f := by unfold mean; exact div_nonneg (sum_nonneg (fun w _ => h w)) (by positivity)

/-- Summed integer graph estimate with the two complete-period costs. -/
theorem box_raw_le {S : Finset Nat.Primes} (F : Raw S) (hF : ∀ w, 0 ≤ F.eval w)
    (R : ℝ) (a b : ℤ) (hR : 0 < R) (hb : 0 < b) (hab : IsCoprime a b) (c : Labels) :
    (∑ k ∈ admissibleKs R a b, ∑ h ∈ fibre R a b k, F.eval (synWord S a b k h c)) ≤
      (7*R / height R a b+1) * ((2*height R a b+1) * mean S F.eval + F.cost) +
      (2*height R a b+1) * F.cost := by
  let K := height R a b
  let U := 7*R / K + 1
  let V (k : ℤ) := conditionalMean F a b k c
  let ks := admissibleKs R a b
  have hK : 0 < K := height_pos hR hb
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV (k : ℤ) : 0 ≤ V k := mean_nonneg (fun z => hF _)
  have hpos : 0 ≤ mean S F.eval := mean_nonneg hF
  have hf : 0 ≤ ⌊K⌋ := Int.floor_nonneg.mpr hK.le
  have hI : -⌊K⌋ ≤ ⌊K⌋ + 1 := by omega
  let allK := Ico (-⌊K⌋) (⌊K⌋ + 1)
  have hcI : ((allK.card : ℕ) : ℝ) ≤ 2*K+1 := by
    have hh : (allK.card : ℝ) = ((⌊K⌋ + 1 : ℤ) : ℝ) - ((-⌊K⌋ : ℤ):ℝ) := by
      exact_mod_cast Int.card_Ico_of_le _ _ hI
    rw [hh]; push_cast; linarith only [Int.floor_le K]
  have hks : ks ⊆ allK := by
    unfold allK; rw [Ico_add_one_right_eq_Icc]; exact filter_subset _ _
  have hsumV : ∑ k ∈ ks, V k ≤ (2*K+1) * mean S F.eval + F.cost := calc
    _ ≤ ∑ k ∈ allK, V k := sum_le_sum_of_subset_of_nonneg hks (fun k _ _ => hV k)
    _ ≤ ((allK.card : ℕ) : ℝ) * mean S F.eval + F.cost := by
      have := le_of_abs_le (secondError F a b c _ _ hI)
      dsimp only [allK, V]; linarith only [this]
    _ ≤ _ := by gcongr
  have hck := card_admissibleKs_le (a:=a) hR hb
  change (∑ k ∈ ks, _) ≤ U * _ + _
  calc
    _ ≤ ∑ k ∈ ks, (U * V k + F.cost) := by
      apply sum_le_sum; intro k hk
      have huk := ((mem_admissibleKs_iff hR hb).mp hk).1
      have h1 := le_of_abs_le (fibreError F (R:=R) hab huk c)
      have h2 := mul_le_mul_of_nonneg_right (card_fibre_le hR hb huk (a:=a)) (hV k)
      change _ ≤ U * V k + F.cost
      dsimp only [U, K, V] at *; linarith only [h1,h2]
    _ = U * (∑ k ∈ ks, V k) + ks.card * F.cost := by
      simp only [mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsumV hU)
      (mul_le_mul_of_nonneg_right hck F.cost_nonneg)

/-- Physical words on genuine prime slopes are contained in the synthetic
integer box with *exact* scores at the retained prime slopes. -/
theorem prime_sum_le_box {S : Finset Nat.Primes} (F : Raw S) (hF : ∀ w, 0 ≤ F.eval w)
    (R : ℝ) (a b : ℤ) (hR : 0 < R) (hb : 0 < b) (hab : IsCoprime a b) (c : Labels)
    (E : Finset ℕ) (hE : ∀ P ∈ E, P.Prime ∧ R < P ∧ (P:ℝ) ≤ 2*R ∧
       IsCoprime b (P:ℤ) ∧ ∀ p ∈ S, (p:ℕ)<P) :
    (∑ P ∈ E, F.eval (primeWord S a b P c)) ≤
      ∑ k ∈ admissibleKs R a b, ∑ h ∈ fibre R a b k, F.eval (synWord S a b k h c) := by
  classical
  let x (P : ℕ) := graphX a b P
  let k (P : ℕ) := (b * x P - a) / (P:ℤ)
  let h (P : ℕ) := ((P:ℤ)-baseP a b (k P))/b
  let coord (P : ℕ) : Σ _ : ℤ, ℤ := ⟨k P,h P⟩
  let V (s : Σ _ : ℤ, ℤ) := F.eval (synWord S a b s.1 s.2 c)
  have coords (P : ℕ) (hp : P ∈ E) : IsCoprime (k P) b ∧
      (P:ℤ) = slope a b (k P) (h P) ∧ x P = point a b (k P) (h P) :=
    graph_coordinates hab hb.ne' (graphX_dvd a (hE P hp).2.2.2.1)
  have hform (P : ℕ) (hp : P ∈ E) : primeWord S a b P c = synWord S a b (k P) (h P) c := by
    obtain ⟨hP,_,_,hbP,hsp⟩ := hE P hp
    funext p
    have h0 : (P : ZMod (p:ℕ)) ≠ 0 := fun hz => (hP.eq_one_or_self_of_dvd _
      ((ZMod.natCast_eq_zero_iff ..).mp hz)).elim p.val.property.ne_one (hsp _ p.property).ne
    let j := primeWord S a b P c p
    have hv : (x P : ZMod (p:ℕ)) + (P:ZMod (p:ℕ))*j = c p.val := by
      dsimp only [j,primeWord,x]; field_simp; ring
    have hh := (prime_graph_hit_iff (p:= (p:ℕ)) (hsp _ p.property) hP hab hb.ne' (graphX_dvd a hbP) _ j).mp hv
    exact (hit_iff_siteBin b _ _ _).mp hh
  have hsub : E.image coord ⊆ (admissibleKs R a b).sigma (fibre R a b) := by
    intro t ht; obtain ⟨P,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨hP,hl,hu,hbP,_⟩ := hE _ hp
    obtain ⟨huk,hps,hxs⟩ := coords _ hp
    obtain ⟨hx0,hxlt,_⟩ := (graphX_unique (a:=a) (b:=b) (x:=x P) (by exact_mod_cast hP.pos) hbP).2 rfl
    have hin : InBox R (P:ℝ) (x P) := ⟨hl,hu,by exact_mod_cast hx0,by exact_mod_cast hxlt⟩
    have hf : h P ∈ fibre R a b (k P) := (mem_fibre_iff hb).mpr (by
      rw [← hps,← hxs]; simpa only [Int.cast_natCast] using hin)
    exact mem_sigma.mpr ⟨(mem_admissibleKs_iff hR hb).mpr ⟨huk,_,hf⟩,hf⟩
  have inj : Set.InjOn coord (E : Set ℕ) := by
    intro P hp P' hp' he
    have he' := congrArg (fun t : Σ _ : ℤ, ℤ => slope a b t.1 t.2) he
    exact_mod_cast (coords _ hp).2.1.trans (he'.trans (coords _ hp').2.1.symm)
  calc
    _ = ∑ P ∈ E, V (coord P) := sum_congr rfl fun P hm => congrArg F.eval (hform _ hm)
    _ = ∑ t ∈ E.image coord, V t := (sum_image inj).symm
    _ ≤ ∑ t ∈ (admissibleKs R a b).sigma (fibre R a b), V t :=
      sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hF _)
    _ = _ := sum_sigma ..

/-- Raw defect-variance bound on *any* restricted set of genuine prime slopes
in the full box, with coefficient cost explicit. -/
theorem prime_variance_le {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ)
    (c : ℕ → ℝ) (r : Labels) {D : ℕ} {C : ℝ} (hA : A ⊆ Icc 1 D)
    (hd : ∀ d ∈ A, d ∣ period S) (hc : ∀ d ∈ A, |c d| ≤ C)
    {R : ℝ} {a b : ℤ} (hR : 0<R) (hb : 0<b) (hab : IsCoprime a b)
    (E : Finset ℕ) (hE : ∀ P ∈ E, P.Prime ∧ R < P ∧ (P:ℝ) ≤ 2*R ∧
       IsCoprime b (P:ℤ) ∧ ∀ p ∈ S, (p:ℕ)<P) :
    let K := height R a b
    let B := (C * A.card * ((N:ℝ)+N))^2
    let W := C^2 * N * (1+Real.log D)^3
    (∑ P ∈ E, (trialScore N s A c (primeWord S a b P r) - Radial.main N A c)^2) ≤
      (7*R/K+1) * ((2*K+1)*W+B) + (2*K+1)*B := by
  let F := rawSquared (S:=S) N s A c
  have hF (w : Word S) : 0 ≤ F.eval w := by dsimp only [F]; rw [rawSquared_eval]; positivity
  have h1 := (prime_sum_le_box F hF R a b hR hb hab r E hE).trans (box_raw_le F hF R a b hR hb hab r)
  dsimp only [F] at h1
  simp only [rawSquared_eval] at h1
  refine h1.trans ?_
  have hL := mean_rawSquared_le (S:=S) N s A c hA hd hc
  have hB := rawSquared_cost (S:=S) N s A c (fun d hm => (mem_Icc.mp (hA hm)).1) hc
  have := height_pos (a:=a) hR hb
  gcongr

#print axioms prime_variance_le
end Erdos970.GraphPoly
