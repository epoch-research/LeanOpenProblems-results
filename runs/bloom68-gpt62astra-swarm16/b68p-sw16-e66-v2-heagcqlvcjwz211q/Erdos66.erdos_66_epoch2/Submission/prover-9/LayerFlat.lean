import Submission.TagFlat
import Submission.LayerDef
import Submission.LabelMean
import Submission.E66Layer
/-! # Flat row bound for the concrete tagged parabola layer -/
namespace Erdos66.LayerFlat
open Finset ShiftSmooth

variable {p : ℕ} [Fact p.Prime] {C : Type*}

def planSet (a : ZMod p) : Finset (ZMod p × ZMod p) :=
  univ.image fun x : ZMod p ↦ (x, x^2/a)

@[simp] lemma mem_planSet (a : ZMod p) (x y : ZMod p) : (x,y)∈planSet a ↔ y=x^2/a := by
  simp [planSet,eq_comm]

lemma card_roots_planSet (a b U V : ZMod p) : (roots (planSet a) (planSet b) U V).card =
    Aux.curveCount a b U V := by
  have heq : roots (planSet a) (planSet b) U V =
      (univ.filter fun x : ZMod p ↦ x^2/a+(U-x)^2/b=V).image (fun x ↦ (x,x^2/a)) := by
    ext ⟨x,y⟩
    simp [roots]
    constructor
    · rintro ⟨rfl,hy⟩; exact ⟨by linear_combination -hy, rfl⟩
    · rintro ⟨hy,rfl⟩; exact ⟨rfl, by linear_combination -hy⟩
  rw [heq,card_image_of_injective _ (fun x y h ↦ congrArg Prod.fst h)]
  rfl

lemma curve_two (hF : ringChar (ZMod p) ≠ 2) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a+b ≠ 0) (u v : ZMod p) : Aux.curveCount a b u v ≤ 2 := by
  have h := Aux.curveCount_eq hF ha hb hab u v
  rcases quadraticChar_dichotomy ha with ha|ha <;> rcases quadraticChar_dichotomy hb with hb|hb <;>
    rcases quadraticChar_isQuadratic _ ((a+b)*v-u^2) with hs|hs|hs <;> simp [ha,hb,hs] at h <;> omega

lemma sum_labelMean_fiber {M : Type*} [AddCommMonoid M] (T s : ℕ) (f : ℕ → ℕ → M) :
    ∑ i ∈ shiftRange T s, f i (s-i) = ∑ q ∈ LabelMean.fiber T s, f q.1 q.2 := by
  apply sum_nbij' (fun i ↦ (i,s-i)) Prod.fst
  · intro i hi
    simp only [LabelMean.fiber,mem_filter,mem_product,mem_range]
    rcases mem_shiftRange.mp hi with ⟨h1,h2,h3⟩
    exact ⟨⟨h1,h3⟩,by omega⟩
  · rintro ⟨i,j⟩ h
    simp only [LabelMean.fiber,mem_filter,mem_product,mem_range] at h
    simp only [mem_shiftRange]; omega
  · intro; simp
  · rintro ⟨i,j⟩ h
    simp only [LabelMean.fiber,mem_filter,mem_product,mem_range] at h
    simp only [Prod.mk.injEq,true_and]; omega
  · simp

lemma label_count_error {T : ℕ} (a : ℕ → ZMod p) (σ : ℕ → ℤ) (hodd : ringChar (ZMod p) ≠ 2)
    (hzero : ∀ i<T, a i ≠ 0) (hs : ∀ i<T, ∀ j<T, a i+a j≠0)
    (hsame : ∀ i<T, ∀ j<T, ∀ i'<T, ∀ j'<T, i+j=i'+j' → a i+a j = a i'+a j')
    (hχ : ∀ i<T, quadraticChar _ (a i)=σ i) {E : ℝ} (hE : 0 ≤ E)
    (hσ : ∀ s<2*T, (|Signs.full σ T s|:ℝ) ≤ E) (s : ℕ) (U V : ZMod p) :
    |(∑ i ∈ shiftRange T s, ((roots (planSet (a i)) (planSet (a (s-i))) U V).card:ℝ)) - (shiftRange T s).card| ≤ E := by
  by_cases hne : (shiftRange T s).Nonempty
  · obtain ⟨i,hi⟩ := hne
    rcases mem_shiftRange.mp hi with ⟨hiT,his,hjT⟩
    let A := a i+a (s-i)
    have hconst (l : ℕ) (hl : l<T) (r : ℕ) (hr : r<T) (h : l+r=s) : a l+a r=A :=
      hsame l hl r hr i hiT (s-i) hjT (by omega)
    have h := LabelMean.fiber_mean_err hodd a σ A U V hzero hχ hconst (hs i hiT _ hjT)
    have hsize : (shiftRange T s).card=(LabelMean.fiber T s).card := by
      simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using sum_labelMean_fiber T s (fun _ _ ↦ (1:ℕ))
    simp_rw [card_roots_planSet]
    rw [sum_labelMean_fiber T s (fun i j ↦ (Aux.curveCount (a i) (a j) U V:ℝ)),hsize]
    calc _ ≤ (|Signs.full σ T s|:ℝ) := by exact_mod_cast h
         _ ≤ E := hσ s (by omega)
  · simpa [not_nonempty_iff_eq_empty.mp hne] using hE

lemma shiftVal_eq (d l : ℕ) (x : ZMod p) : shiftVal p d l x = (x+((l*d:ℕ):ZMod p)).val := by
  simp only [shiftVal, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

lemma layer_untrim_eq {T J : ℕ} (L : PrimeCell.Layer p C (T*J*J)) (d : ℕ) (a : ℕ → ZMod p)
    (ha : ∀ r, (L.D r).a=a (tagA r)) (hx : ∀ r, (L.D r).dx=((tagX r*d:ℕ):ZMod p))
    (hy : ∀ r, (L.D r).dy=((tagY r*d:ℕ):ZMod p)) (r : Fin (T*J*J)) :
    L.untrim r = rawTagSet d (fun i ↦ planSet (a i)) r := by
  unfold PrimeCell.Layer.untrim PrimeCell.graph rawTagSet cell planSet
  simp only [image_image]
  apply image_congr
  intro x _
  simp [PrimeCell.code, pack, shiftVal_eq, ha, hx, hy]

theorem untrim_flat {T L : ℕ} (Layer : PrimeCell.Layer p C (T*L^2*L^2))
    (hT : 0<T) (hL : 0<L) (hp : 2*L^2 ≤ p) (a : ℕ → ZMod p) (σ : ℕ → ℤ)
    (ha : ∀ r, (Layer.D r).a=a (tagA r))
    (hx : ∀ r, (Layer.D r).dx=((tagX r*(p/L):ℕ):ZMod p))
    (hy : ∀ r, (Layer.D r).dy=((tagY r*(p/L):ℕ):ZMod p))
    (hodd : ringChar (ZMod p) ≠ 2)
    (hzero : ∀ i<T, a i ≠ 0) (hs : ∀ i<T, ∀ j<T, a i+a j≠0)
    (hsame : ∀ i<T, ∀ j<T, ∀ i'<T, ∀ j'<T, i+j=i'+j' → a i+a j = a i'+a j')
    (hχ : ∀ i<T, quadraticChar _ (a i)=σ i) {E : ℝ} (hE : 0 ≤ E)
    (hσ : ∀ s<2*T, (|Signs.full σ T s|:ℝ) ≤ E)
    (h : Fin (T*L^2*L^2)) (n : ℕ) (c : Fin 2) (hn : n < p^2) :
    |((∑ r : Fin (T*L^2*L^2), ∑ e, Erdos66.Layer.count p (Layer.untrim r)
      (Layer.untrim (h-r)) n c e : ℕ):ℝ) - ((T*L^2*L^2:ℕ):ℝ)| ≤
      (640/(L:ℝ)+32*E/T)*((T*L^2*L^2:ℕ):ℝ) := by
  have hh := rawTag_row_close hT hL hp (fun i ↦ planSet (a i)) hE
      (label_count_error a σ hodd hzero hs hsame hχ hE hσ)
      (fun i hi j hj U V ↦ (card_roots_planSet ..).trans_le (curve_two hodd (hzero i hi) (hzero j hj) (hs i hi j hj) U V)) h hn c
  simpa only [layer_untrim_eq Layer _ a ha hx hy, Erdos66.Layer.count, Carry.kernel, sq p] using hh
end Erdos66.LayerFlat
