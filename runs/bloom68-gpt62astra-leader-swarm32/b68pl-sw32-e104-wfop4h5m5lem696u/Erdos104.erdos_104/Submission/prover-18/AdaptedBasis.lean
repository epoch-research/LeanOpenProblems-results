import FormalConjecturesUtil

/-! # Bases adapted to a finite fibre of discrete places

Specialized `Fin e`-blocks, simultaneous approximation and the fundamental equality
produce a basis with a coordinate test for finitely many prescribed divisors on a fibre.
-/

open scoped WithZero BigOperators
open Finset Module

namespace Erdos104.PlaceBudget

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Integer order (equal to the Tau Ceti order, including its convention at zero). -/
noncomputable def ord {A : Type*} [Field A] (v : Valuation A ℤᵐ⁰) (x : A) : ℤ :=
  -WithZero.log (v x)

section
variable {A : Type*} [Field A] (v : Valuation A ℤᵐ⁰)

lemma val_exp {x : A} (hx : x≠0) : v x = WithZero.exp (-ord v x) := by
  rw [ord, neg_neg, WithZero.exp_log (v.ne_zero_iff.mpr hx)]

lemma ord_mul {a b : A} (ha : a≠0) (hb : b≠0) : ord v (a*b) = ord v a + ord v b := by
  simp only [ord, map_mul, WithZero.log_mul (v.ne_zero_iff.mpr ha) (v.ne_zero_iff.mpr hb), neg_add]

lemma ord_sum_ge {ι} (c : ι→A) (s : Finset ι) (m : ℤ)
    (hs : ∀i∈s, c i≠0 → m≤ord v (c i)) (hne : ∑i∈s, c i ≠0) :
    m≤ord v (∑i∈s, c i) := by
  have hb := v.map_sum_le (s:=s) (f:=c) (g:=WithZero.exp (-m)) (by
    intro i hi
    by_cases h : c i=0
    · simp [h]
    rw [val_exp v h, WithZero.exp_le_exp, neg_le_neg_iff]
    exact hs i hi h)
  rwa [val_exp v hne, WithZero.exp_le_exp, neg_le_neg_iff] at hb

lemma ord_sum_strict {ι} [Fintype ι] (c : ι→A) (j : ι) (hj : c j≠0)
    (hl : ∀i, i≠j → c i≠0 → ord v (c j) < ord v (c i)) :
    (∑i, c i)≠0 ∧ ord v (∑i, c i) = ord v (c j) := by
  classical
  have he : v (∑i, c i) = v (c j) := v.map_sum_eq_of_lt (s:=univ) (by simp) (by
    intro i hi
    have hij : i≠j := by simpa using hi
    by_cases hc : c i=0
    · rw [hc, map_zero]; exact zero_lt_iff.mpr (v.ne_zero_iff.mpr hj)
    rw [val_exp v hc, val_exp v hj, WithZero.exp_lt_exp, neg_lt_neg_iff]
    exact hl i hij hc)
  exact ⟨v.ne_zero_iff.mp (he ▸ v.ne_zero_iff.mpr hj), congrArg (fun a ↦ -WithZero.log a) he⟩

end

variable {W : Type*} [Fintype W] {e : W→ℕ}

/-- The only field-extension inputs at a base place.  Normalized ramification and
weak approximation can be supplied directly on genuine discrete places. -/
structure Fiber (a : Valuation F ℤᵐ⁰) (v : W→Valuation K ℤᵐ⁰) (e : W→ℕ) : Prop where
  pos : ∀w, 0 < e w
  scale : ∀w (y : F), ord (v w) (algebraMap F K y) = (e w:ℤ)*ord a y
  approx : ∀m : W→ℤ, ∃u : K, u≠0 ∧ ∀w, ord (v w) u = m w
  rank : ∑w, e w = Module.finrank F K

abbrev Idx (e : W→ℕ) := (w : W) × Fin (e w)

variable {a : Valuation F ℤᵐ⁰} {v : W→Valuation K ℤᵐ⁰}

private structure Window (v : W→Valuation K ℤᵐ⁰) (e : W→ℕ) (h : Idx e→K) (L : W→ℤ) where
  q : Idx e→ℤ
  d : Idx e→ℤ
  lo : ∀i, L i.1 ≤ d i
  hi : ∀i, d i < L i.1 + e i.1
  unique : ∀i j, i.1=j.1 → d i=d j → i=j
  diag : ∀i, (e i.1:ℤ)*q i+ord (v i.1) (h i)=d i
  off : ∀i w, i.1≠w → L w+e w≤(e w:ℤ)*q i+ord (v w) (h i)

private theorem Window.witness {h : Idx e→K} {L : W→ℤ}
    (A : Window v e h L) (P : Fiber a v e) (hh : ∀i, h i ≠ 0)
    (c : Idx e→F) (hc : ∃j,c j≠0) :
    ∃j, c j≠0 ∧ (∀i,c i≠0 → ord a (c j)-A.q j≤ord a (c i)-A.q i) ∧
      (∑i,c i • h i)≠0 ∧
      ord (v j.1) (∑i,c i • h i)=(e j.1:ℤ)*(ord a (c j)-A.q j)+A.d j := by
  classical
  let p (i : Idx e) := ord a (c i)-A.q i
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image {i | c i≠0} p (Set.toFinite _) hc
  let T : Set (Idx e) := {i | c i≠0 ∧ p i=p u ∧ i.1=u.1}
  obtain ⟨j, hj, hjmin⟩ := Set.exists_min_image T A.d (Set.toFinite _) ⟨u,hu,rfl,rfl⟩
  rcases hj with ⟨hcj, hpj, hwj⟩
  have hleast (i) (hi : c i≠0) : p j ≤ p i := hpj ▸ hmin i hi
  let term (i : Idx e) := c i • h i
  have ht (i : Idx e) : term i ≠0 ↔ c i≠0 := by simp [term, hh]
  have hct (w) (i) (hi : c i≠0) : ord (v w) (term i) =
      (e w:ℤ)*p i+((e w:ℤ)*A.q i+ord (v w) (h i)) := by
    rw [show term i=algebraMap _ _ (c i)*h i from Algebra.smul_def ..,
      ord_mul _ ((map_ne_zero _).mpr hi) (hh i), P.scale]
    dsimp [p]; ring
  have hsj := hct j.1 j hcj
  rw [A.diag] at hsj
  have hlt (i : Idx e) (hij : i≠j) (hti : term i≠0) :
      ord (v j.1) (term j) < ord (v j.1) (term i) := by
    have hci := (ht i).mp hti
    have hp := hleast i hci
    have hmul : (e j.1:ℤ)*p j ≤ (e j.1:ℤ)*p i :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    rw [hsj, hct _ i hci]
    by_cases heq : i.1=j.1
    · have hid := A.diag i
      rw [heq] at hid
      rw [hid]
      by_cases hp' : p i=p j
      · rw [hp']; apply add_lt_add_right
        refine (hjmin i ⟨hci, hp'.trans hpj, heq.trans hwj⟩).lt_of_ne ?_
        exact fun hd ↦ hij (A.unique i j heq hd.symm)
      · have hinc : p j+1 ≤ p i := by omega
        have hb := mul_le_mul_of_nonneg_left hinc (show 0≤(e j.1:ℤ) by positivity)
        have hd := A.lo i
        rw [heq] at hd
        have hjl := A.hi j
        linarith
    · have hfar := A.off i j.1 heq
      have hjl := A.hi j
      linarith
  obtain ⟨hne,hord⟩ := ord_sum_strict _ term j ((ht j).mpr hcj) hlt
  exact ⟨j,hcj,hleast,hne,hord.trans hsj⟩

def digitShift (e : W→ℕ) (L : W→ℤ) (i : Idx e) : ℤ :=
  -((((i.2:ℕ):ℤ)-L i.1) / (e i.1:ℤ))

private def digit {r : ℕ} (h : 0<r) (l : ℤ) (m : Fin r) : Fin r :=
  ⟨((((m:ℕ):ℤ)-l) % r).toNat, by
    have := Int.emod_lt_of_pos (((m:ℕ):ℤ)-l) (show 0<(r:ℤ) by exact_mod_cast h)
    omega⟩

private theorem digit_int {r} (h : 0<r) (l : ℤ) (m : Fin r) :
    ((digit h l m:ℕ):ℤ) = (((m:ℕ):ℤ)-l) % r :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast h.ne'))

private theorem digit_inj {r} (h : 0<r) (l : ℤ) : Function.Injective (digit h l) := by
  intro m n he
  have he' := congrArg (fun u : Fin r ↦ ((u:ℕ):ℤ)) he
  rw [digit_int, digit_int, Int.emod_sub_cancel_right] at he'
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast m.isLt),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast n.isLt)] at he'
  exact Fin.ext (by exact_mod_cast he')

omit [Fintype W] in
private theorem digitShift_id (he : ∀w,0<e w) (L : W→ℤ) (i : Idx e) :
    (e i.1:ℤ) * digitShift e L i + (i.2:ℕ) =
      L i.1 + ((digit (he i.1) (L i.1) i.2 : ℕ):ℤ) := by
  rw [digitShift, digit_int, mul_neg, Int.mul_ediv_self]; ring

lemma sum_digitShift (he : ∀w,0<e w) (L : W→ℤ) :
    ∑ i : Idx e, digitShift e L i = ∑w,L w := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  let d := digit (he w) (L w)
  let f := Equiv.ofBijective d (Finite.injective_iff_bijective.mp (digit_inj (he w) (L w)))
  have hs := Equiv.sum_comp f (fun i : Fin (e w) ↦ ((i:ℕ):ℤ))
  change ∑i, ((d i:ℕ):ℤ) = _ at hs
  have hut := Finset.sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun i _ ↦ digitShift_id he L (⟨w,i⟩:Idx e))
  change ∑ i : Fin (e w), ((e w:ℤ)*digitShift e L ⟨w,i⟩+(i:ℕ)) =
    ∑ i : Fin (e w), (L w+((d i:ℕ):ℤ)) at hut
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hs, add_left_inj] at hut
  exact (mul_right_inj' (show (e w:ℤ)≠0 by exact_mod_cast (he w).ne')).mp hut

/-- Simultaneous coordinates for bounded pole tests `L`: diagonal basis vectors
have orders `0,…,e_w-1`, while other blocks do not contribute to the leading term. -/
theorem Fiber.exists_adapted [FiniteDimensional F K] (P : Fiber a v e)
    {T : Type*} [Fintype T] [Nonempty T] (L : T→W→ℤ) :
    ∃b : Basis (Idx e) F K,
      (∀i, ord (v i.1) (b i)=(i.2:ℕ)) ∧
      (∀i w, i.1≠w → (e w:ℤ)≤ord (v w) (b i)) ∧
      ∀t x, (∀w,L t w≤ord (v w) x) → ∀i, b.repr x i≠0 →
        digitShift e (L t) i ≤ ord a (b.repr x i) := by
  classical
  let A (i : Idx e) (w : W) (t : T) : ℤ := L t w + e w - (e w:ℤ)*digitShift e (L t) i
  let B (i : Idx e) (w : W) : ℤ := e w + ∑t, |A i w t|
  have hB (i w t) : A i w t ≤ B i w := by
    have := Finset.single_le_sum (s:=univ) (f:=fun t ↦ |A i w t|)
      (fun t _ ↦ abs_nonneg (A i w t)) (mem_univ t)
    dsimp [B]; linarith [le_abs_self (A i w t)]
  let U (i : Idx e) (w : W) := if i.1=w then ((i.2:ℕ):ℤ) else B i w
  choose h hh hval using fun i ↦ P.approx (U i)
  have hd (i) : ord (v i.1) (h i) = (i.2:ℕ) := by simp [hval, U]
  have hoff (i w) (hi : i.1≠w) : ord (v w) (h i) = B i w := by simp [hval, U, hi]
  let Q (t:T) : Window v e h (L t) :=
    { q := digitShift e (L t)
      d := fun i ↦ L t i.1 + ((digit (P.pos i.1) (L t i.1) i.2 : ℕ):ℤ)
      lo := fun _ ↦ by simp
      hi := fun i ↦ by simp
      unique := by
        rintro ⟨w,m⟩ ⟨u,n⟩ hwu hz
        dsimp at hwu; subst u
        congr 1; apply digit_inj (P.pos w) (L t w); apply Fin.ext
        dsimp at hz
        omega
      diag := fun i ↦ (hd i) ▸ digitShift_id P.pos (L t) i
      off := fun i w hi ↦ by rw [hoff i w hi]; have hg := hB i w t; dsimp only [A] at hg; linarith }
  have hli : LinearIndependent F h := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    by_contra hi
    obtain ⟨j,_,_,hn,_⟩ := (Q (Classical.choice ‹Nonempty T›)).witness P hh c ⟨i,hi⟩
    exact hn hc
  have hcard : Fintype.card (Idx e) = Module.finrank F K := by simpa [Idx] using P.rank
  let b := basisOfLinearIndependentOfCardEqFinrank' h hli hcard
  have heq : (b : Idx e → K)=h := coe_basisOfLinearIndependentOfCardEqFinrank' ..
  refine ⟨b,fun i ↦ heq ▸ hd i,?_,?_⟩
  · intro i w hi
    rw [heq, hoff i w hi]; dsimp only [B]; simp [Finset.sum_nonneg]
  · intro t x hx i hi
    let c (j : Idx e) := b.repr x j
    obtain ⟨j,_,hle,hn,he⟩ := (Q t).witness P hh c ⟨i,hi⟩
    have he' : ∑j,c j • h j = x := by rw [← heq]; exact b.sum_repr x
    rw [he'] at he
    specialize hle i hi
    have hu := (Q t).hi j
    have hz := hx j.1
    have hn' : 0≤ord a (c j)-(Q t).q j := by
      by_contra! hneg
      have hneg' : ord a (c j)-(Q t).q j ≤ -1 := by omega
      have hb := mul_le_mul_of_nonneg_left hneg' (show 0≤(e j.1:ℤ) by positivity)
      linarith
    change digitShift e (L t) i ≤ ord a (c i)
    change ord a (c j)-digitShift e (L t) j ≤ ord a (c i)-digitShift e (L t) i at hle
    change 0≤ord a (c j)-digitShift e (L t) j at hn'
    omega

end Erdos104.PlaceBudget
