import Submission.PhysicalTags
import Submission.ScalarAxis
open Polynomial Filter Complex Erdos104.PhysicalTags Erdos104.ContactCount
open Erdos104.UnitRootSpecialize Erdos104.TaggedScalar Erdos104.TaggedDegree Erdos104.ScalarAxis
namespace Erdos104.PhysicalDictionary
noncomputable section
variable {k L : Type*} [Field k] [Field L] [Algebra ℂ L]
lemma face (f : k[X][X]) : f.leadingCoeff.natDegree ≤ xDegree f := by
  have hc (p : k[X][X]) (i j : ℕ) : ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => simp [hf,hg]
    | monomial n a =>
      rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow,coeff_monomial]
      split <;> simp_all [eq_comm]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  change (f.coeff f.natDegree).coeff n = 0
  rw [← hc,coeff_eq_zero_of_natDegree_lt (show (Bivariate.swap f).natDegree < n from hn),coeff_zero]
open Classical in
def bad (f : ℂ[X][X]) : Finset ℂ := f.leadingCoeff.roots.toFinset ∪ (Bivariate.swap f).leadingCoeff.roots.toFinset.image (star : ℂ → ℂ)
lemma card_bad (f : ℂ[X][X]) : (bad f).card ≤ 2*(Bivariate.equivMvPolynomial ℂ f).totalDegree := by
  classical
  rw [bad,two_mul]
  apply (Finset.card_union_le ..).trans <| Nat.add_le_add
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((face f).trans (degrees _).1)))
    (Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)))
  exact (face (Bivariate.swap f)).trans (by unfold xDegree; rw [Bivariate.swap_swap_apply]; exact (degrees f).2)
lemma good {f : ℂ[X][X]} (hf : f ≠ 0) {q : ℂ} (notbad : q ∉ bad f) :
    aeval q f.leadingCoeff ≠ 0 ∧ aeval (star q) (Bivariate.swap f).leadingCoeff ≠ 0 := by
  constructor
  · intro hh; apply notbad; exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
      ((mem_roots (leadingCoeff_ne_zero.mpr hf)).mpr (by simpa using hh)))
  · intro hh; apply notbad
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨star q,Multiset.mem_toFinset.mpr
      ((mem_roots (leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hf))).mpr
        (by simpa using hh)),star_star _⟩)
lemma contact_physical (f : ℂ[X][X]) {q p : ℂ} (h : (p-q)*star (p-q) = 1)
    (hp : UnaryCurve.OnCurve f p (star p)) : Contact f q (star q) (p-q) := by
  have hne : p-q ≠ 0 := left_ne_zero_of_mul (h ▸ one_ne_zero)
  have hi : (p-q)⁻¹ = star (p-q) := inv_eq_of_mul_eq_one_right h
  exact ⟨hne,by simpa [hi,star_sub] using hp⟩
lemma read_physical (t : ℝ) {q p : ℂ} (h : (p-q)*star (p-q) = 1) :
    lin (a t) (b t) (q+(p-q)) (star q+(p-q)⁻¹) = ((p.re+t*p.im : ℝ):ℂ) := by
  have hi : (p-q)⁻¹ = star (p-q) := inv_eq_of_mul_eq_one_right h
  simpa only [val,add_sub_cancel,hi,star_sub] using val_physical t p
theorem eventually_dictionary (f : Fin 3 → ℂ[X][X]) (hf : ∀ i, Irreducible (f i))
    (positive : ∀ i, 0 < (f i).natDegree) {D : ℕ} (hd : ∀ i, (Bivariate.equivMvPolynomial ℂ (f i)).totalDegree ≤ D)
    {Q R : L} (hi : AlgebraicIndependent ℂ ![Q,R]) (splits : ∀ i, (W (f i) Q R).Splits) :
    Finite (Tag f Q R) ∧ Nat.card (Tag f Q R) ≤ (2*D)^3 ∧
    ∃ B : Finset ℂ, B.card ≤ 6*D ∧ ∀ᶠ t in cofinite,
      ∃ eq : (y : Tag f Q R) → Equation ℂ (TaggedScalar.read (fun _ ↦ a t) (fun _ ↦ b t) Q R y.val) D,
        ∀ q : ℂ, q ∉ B → ∀ p : Fin 3 → ℂ, Function.Injective p →
          (∀ i, (p i-q)*star (p i-q)=1) → (∀ i, UnaryCurve.OnCurve (f i) (p i) (star (p i))) →
          ∃ y : Tag f Q R, MvPolynomial.eval (fun i ↦ (( (p i).re + t*(p i).im : ℝ):ℂ)) (eq y).H = 0 := by
  classical
  have hfn i := (hf i).ne_zero
  have hT : Finite (Tag f Q R) := tag_finite f hfn (hi.transcendental 0)
  let B := Finset.univ.biUnion (fun i ↦ bad (f i))
  refine ⟨hT,tag_count f hfn (hi.transcendental 0) hd,B,?_,?_⟩
  · calc
      _ ≤ ∑ i, (bad (f i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin 3, 2*D := Finset.sum_le_sum (fun i _ ↦ (card_bad _).trans (Nat.mul_le_mul_left 2 (hd i)))
      _ = _ := by simp; ring
  have hh : ∀ᶠ t in cofinite, ∀ y : Tag f Q R, ∀ i,
      Transcendental ℂ (val t (Q+y.val i) (R+(y.val i)⁻¹)) := by
    apply eventually_all.mpr; intro y; apply eventually_all.mpr; intro i
    exact transcendental_generic _ _ (.inl ((independent_site_offset (hf i) (positive i) hi (y.2.2 i)).transcendental 0))
  filter_upwards [hh] with t ht
  let ts := TaggedScalar.read (fun _ ↦ a t) (fun _ ↦ b t) Q R
  have choice (y : Tag f Q R) : Nonempty (Equation ℂ (ts y.val) D) := tag f hfn hd _ _ (fun _ ↦ b_ne _) _ _ hi y.1 y.2.1 y.2.2 (ht y)
  let eq := fun y ↦ Classical.choice (choice y)
  refine ⟨eq,fun q hq p hp hu hc ↦ ?_⟩
  have ok i := good (hf i).ne_zero (q := q) (by intro hx; apply hq; exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
  let x := fun i ↦ p i - q
  have hxi : Function.Injective x := fun _ _ h ↦ hp (sub_left_inj.mp h)
  obtain ⟨y,h⟩ := PhysicalTags.specialize f hfn (fun _ ↦ a t) (fun _ ↦ b t) hi splits (fun i ↦ (ok i).1)
    (fun i ↦ (ok i).2) x hxi (fun i ↦ contact_physical _ (hu i) (hc i))
  have hr : TaggedScalar.read (fun _ ↦ a t) (fun _ ↦ b t) q (star q) x = fun i ↦ (( (p i).re+t*(p i).im : ℝ):ℂ) := funext fun i ↦ read_physical t (hu i)
  refine ⟨y,?_⟩
  rw [← hr]; exact h _ (eq y).vanish
end
end Erdos104.PhysicalDictionary
