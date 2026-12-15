import Submission.ProductKernel
import Submission.Tensor

/-! Contraction of the averaged slot transition. -/
noncomputable section
namespace E821
open Finset
open scoped ComplexConjugate
namespace Law
variable {α ι : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
lemma P_sub {s t : Finset ι} (h : s ⊆ t) (q : Law α) (f : (ι → α) → ℂ) :
    (q.iid ι).P s ((q.iid ι).P t f) = (q.iid ι).P t f := by
  unfold iid; rw [P_P, union_eq_right.mpr h]
lemma P_put_sub {s t : Finset ι} (h : s ⊆ t) (q : Law (ι → α)) (f : (ι → α) → ℂ) (x y : ι → α) :
    q.P t f (put s x y) = q.P t f x := by
  simp only [P, put_union, union_eq_right.mpr h]
  congr 1; funext z; congr 1; funext i; by_cases hi : i ∈ t <;> simp [put, hi]
end Law

namespace Band
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Labels (b : Band) (ι : Type) := ι → b.Pr
abbrev labels (b : Band) (ι : Type) [Fintype ι] [DecidableEq ι] := b.law.iid ι

def charM (h : ℕ) (θ tau : ℝ) (T : Finset ι) (x : b.Labels ι) :=
  e (tau * Real.log (b.prod Tᶜ x)) * e ((h:ℝ)*θ*b.prod Tᶜ x)

def charL (B : ℕ) (θ : ℝ) (T I : Finset ι) (x : b.Labels ι) :=
  if I = ∅ then (1:ℂ) else filtFT (B^20) (rad B (b.prod I x)) (θ*b.prod (T ∪ I)ᶜ x)

omit [Fintype ι] in
lemma prod_congr {S : Finset ι} {x y : b.Labels ι} (h : ∀ i ∈ S, x i = y i) :
    b.prod S x = b.prod S y := Finset.prod_congr rfl fun i hi => by rw [h i hi]

omit [Fintype ι] in
lemma prod_put {U S : Finset ι} (h : Disjoint U S) (x y : b.Labels ι) :
    b.prod U (Law.put S x y) = b.prod U x := by
  exact b.prod_congr fun i hi => by simp [Law.put, disjoint_left.mp h hi]

omit [Fintype ι] in
lemma prod_put' {U S : Finset ι} (h : U ⊆ S) (x y : b.Labels ι) :
    b.prod U (Law.put S x y) = b.prod U y := by
  exact b.prod_congr fun i hi => by simp [Law.put, h hi]

omit [Fintype ι] in
lemma prod_mul {U V : Finset ι} (h : Disjoint U V) (x : b.Labels ι) :
    b.prod (U ∪ V) x = b.prod U x * b.prod V x := prod_union h

variable {B h n d : ℕ}

def thetaErr (B n d : ℕ) : ℝ := (((n+1)*(d+1):ℕ):ℝ)^8 * (d.factorial:ℝ)^4 / B

lemma step_rem_id {I T : Finset ι} (hI : I.Nonempty) (hi : Disjoint T I) (B h : ℕ) (θ t : ℝ)
    (f : b.Labels ι → ℂ) (x : b.Labels ι) :
    Tensor.rem b.law (b.charM h θ t) (b.charL B θ) f I T x =
    e (t * Real.log (b.prod Tᶜ x)) * ker B h θ (b.prod I x) (b.prod (T ∪ I)ᶜ x) *
      (b.labels ι).P (T ∪ I) f x := by
  have he : ((b.prod Tᶜ x:ℕ):ℝ) = b.prod I x * (b.prod (T ∪ I)ᶜ x:ℝ) := by
    rw [← Nat.cast_mul, ← prod_mul _ (show Disjoint I (T ∪ I)ᶜ from by rw [disjoint_left]; simp; tauto)]
    congr 2; ext i; grind [Finset.mem_compl,Finset.disjoint_left]
  simp only [Tensor.rem, charM, charL, if_neg hI.ne_empty, ker, he, mul_assoc]

lemma step_rem_sym {T I : Finset ι} (hI : Disjoint T I) (B h : ℕ) (θ t : ℝ)
    (f : b.Labels ι → ℂ) :
    let F := Tensor.rem b.law (b.charM h θ t) (b.charL B θ) f I T
    (b.labels ι).P T F = F := by
  intro F; funext x
  have hxy (y) : F (Law.put T x y) = F x := by
    simp only [F, Tensor.rem, charM, charL, prod_put _ (show Disjoint Tᶜ T by rw [disjoint_left]; simp),
      prod_put _ hI.symm, prod_put _ (show Disjoint (T ∪ I)ᶜ T by rw [disjoint_left]; simp; tauto),
      Law.P_put_sub (subset_union_left (s₁ := T) (s₂ := I))]
  simp only [Law.P, hxy, Law.c_const]

set_option maxHeartbeats 900000 in
lemma step_rem_proj (hok : b.RangeOK B n d) (hh : 0 < h) (hhB : h ≤ B)
    (θ t : ℝ) (I T R : Finset ι) (hi : I.card ≤ d) (ht : Disjoint T I)
    (hr : R.card ≤ d) (hr' : R.Nonempty) (hd : Disjoint R (T ∪ I)) (f : b.Labels ι → ℂ) :
    let q := b.labels ι
    let F := Tensor.rem b.law (b.charM h θ t) (b.charL B θ) f I T
    q.ms (q.P R F) ≤ thetaErr B n d * q.ms f := by
  intro q F
  have hn := q.ms_nonneg f
  have hp : 0 ≤ thetaErr B n d := by unfold thetaErr; positivity
  rcases I.eq_empty_or_nonempty with rfl|hI
  · simpa [F, Tensor.rem, charL, Law.P, Law.ms] using mul_nonneg hp hn
  let A := T ∪ I
  let C := (R ∪ A)ᶜ
  let G := q.P A f
  have idA : Aᶜ = C ∪ R := by unfold C A; grind [Finset.mem_compl,Finset.disjoint_left]
  have idT : Tᶜ = (C ∪ R) ∪ I := by rw [← idA]; unfold A; grind [Finset.mem_compl,Finset.disjoint_left]
  have hgroup (z y x : b.Labels ι) :
      b.prod Aᶜ (Law.put R (Law.put I z y) x) = b.prod C z * b.prod R x := by
    rw [idA, b.prod_mul (show Disjoint C R by unfold C; grind [Finset.mem_compl,Finset.disjoint_left]),
      b.prod_put (show Disjoint C R by unfold C; grind [Finset.mem_compl,Finset.disjoint_left]),
      b.prod_put (show Disjoint C I by unfold C A; grind [Finset.mem_compl,Finset.disjoint_left]), b.prod_put' (Subset.refl _)]
  have hR : Disjoint R I := disjoint_union_right.mp hd |>.2
  let a (z x : b.Labels ι) := e (t * Real.log ((b.prod C z:ℝ)*b.prod R x)) * G (Law.put R z x)
  have hid (z y x : b.Labels ι) : F (Law.put R (Law.put I z y) x) =
      e (t * Real.log (b.prod I y)) *
      (ker B h (θ*b.prod C z) (b.prod I y) (b.prod R x) * a z x) := by
    unfold F
    rw [b.step_rem_id hI ht]
    have he : Law.put R (Law.put I z y) x = Law.put I (Law.put R z x) y := by
      funext i
      by_cases hr : i ∈ R
      · simp [Law.put, hr, disjoint_left.mp hR hr]
      · simp [Law.put, hr]
    have hm (w : b.Labels ι) : b.prod Tᶜ w = b.prod Aᶜ w * b.prod I w := by
      rw [idT, ← idA, b.prod_mul (show Disjoint Aᶜ I by unfold A; grind [Finset.mem_compl,Finset.disjoint_left])]
    change _ * ker _ _ _ _ (b.prod Aᶜ _) * q.P A _ _ = _
    rw [hm, hgroup, b.prod_put hR.symm, b.prod_put' (Subset.refl _), he,
      Law.P_put_sub (show I ⊆ A by unfold A; grind [Finset.mem_compl,Finset.disjoint_left])]
    have hc := b.prod_pos C z
    have hx := b.prod_pos R x
    simp only [Nat.cast_mul, Real.log_mul (by positivity : (b.prod C z:ℝ) * b.prod R x ≠ 0)
      (by exact_mod_cast (b.prod_pos I y).ne' : (b.prod I y:ℝ) ≠ 0), mul_add, e_add]
    have ek : ker B h θ (b.prod I y) ((b.prod C z)*(b.prod R x)) =
        ker B h (θ*b.prod C z) (b.prod I y) (b.prod R x) := by
      simp only [ker, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm]
    rw [ek]; unfold a G; ring
  calc
    _ = q.r (fun z => q.ms (fun y => q.c (fun x =>
          ker B h (θ*b.prod C z) (b.prod I y) (b.prod R x) * a z x))) := by
      change q.r _ = _
      conv_lhs => rw [show q = Law.pi (fun _ : ι => b.law) from rfl, ← Law.r_put _ I]
      apply congrArg q.r; funext z
      apply congrArg q.r; funext y
      simp only [Law.P, hid, Law.c_mul, norm_mul, norm_e, one_mul]; rfl
    _ ≤ q.r (fun z => thetaErr B n d * q.ms (a z)) := by
      exact q.mono fun z => b.ker_ms hok hh hhB I R hI hr' hi hr (θ*b.prod C z) (a z)
    _ = thetaErr B n d * q.ms G := by
      rw [Law.r_mul]; congr 1
      simpa only [a, Law.ms, norm_mul, norm_e, one_mul] using!
        Law.r_put (fun _ : ι => b.law) R (fun x => ‖G x‖^2)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Law.ms_P_le (fun _ : ι => b.law) A f) hp

lemma step_rem_pair (hok : b.RangeOK B n d) (hh : 0 < h) (hhB : h ≤ B)
    (θ t : ℝ) (I T S : Finset ι) (hi : I.card ≤ d) (ht : Disjoint T I)
    (hs : Disjoint S I) (hct : T.card ≤ d) (he : S.card = T.card)
    (hts : T ≠ S) (f : b.Labels ι → ℂ) :
    let q := b.labels ι
    let R := Tensor.rem b.law (b.charM h θ t) (b.charL B θ) f I
    ‖q.dot (R T) (R S)‖ ≤ thetaErr B n d * q.ms f := by
  intro q R
  have hv (A D : Finset ι) (ha : Disjoint A I) (hd : Disjoint D I)
      (hc : D.card ≤ d) (he' : A.card = D.card) (hne : A ≠ D) :
      q.ms (q.P D (R A)) ≤ thetaErr B n d * q.ms f := by
    have hne' : (D \ A).Nonempty := sdiff_nonempty.mpr fun h => hne.symm (eq_of_subset_of_card_le h he'.le)
    have hp := b.step_rem_proj hok hh hhB θ t I A (D \ A) hi ha
      ((card_le_card sdiff_subset).trans hc) hne'
      (disjoint_union_right.mpr ⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset hd⟩) f
    have hiA : q.P A (R A) = R A := b.step_rem_sym ha _ _ _ _ f
    have hu : q.P D (R A) = q.P (D \ A) (R A) := by
      conv_lhs => rw [← hiA]
      conv_rhs => rw [← hiA]
      unfold q labels Law.iid
      rw [Law.P_P, Law.P_P, sdiff_union_self_eq_union]
    rwa [hu]
  have hT : q.P T (R T) = R T := b.step_rem_sym ht _ _ _ _ f
  have hS : q.P S (R S) = R S := b.step_rem_sym hs _ _ _ _ f
  have hdot : q.dot (R T) (R S) = q.dot (q.P S (R T)) (q.P T (R S)) := by
    unfold q labels Law.iid
    rw [Law.dot_P (fun _ : ι => b.law), Law.P_P]
    change _ = q.dot _ (q.P (S ∪ T) _)
    have hu : q.P (S ∪ T) (R S) = q.P T (R S) := by
      unfold q labels Law.iid
      rw [union_comm, ← Law.P_P (fun _ : ι => b.law)]
      exact congrArg (q.P T) hS
    rw [hu]; unfold q labels Law.iid; rw [← Law.dot_P (fun _ : ι => b.law)]
    exact congrArg (fun z => q.dot z (R S)) hT.symm
  rw [hdot]
  have hn := q.ms_nonneg f
  have hn' : 0 ≤ thetaErr B n d := by unfold thetaErr; positivity
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rw [sq (thetaErr _ _ _ * _)]
  exact (q.dot_cs _ _).trans (mul_le_mul (hv T S ht hs (he.le.trans hct) he.symm hts)
    (hv S T hs ht hct he hts.symm) (q.ms_nonneg _) (by positivity))

def stepLoss (B n d L l m : ℕ) :=
  2 * (1 / ((l+m).choose l:ℝ) + (2:ℝ) ^ (2*m) *
    (9 / ((L-m).choose l:ℝ) + thetaErr B n d))

lemma prod_min {A : Finset ι} (hok : b.RangeOK B n d) (hi : A.Nonempty)
    (x : b.Labels ι) : B^201 ≤ b.prod A x := by
  obtain ⟨i, hi⟩ := hi
  exact (hok.hmin _ (x i).property).trans (Nat.le_of_dvd (b.prod_pos A x) (dvd_prod_of_mem _ hi))

theorem step_bound (hok : b.RangeOK B n d) (hh : 0 < h) (hhB : h ≤ B)
    (θ t : ℝ) {l m : ℕ} (hl : 0 < l) (hm : 0 < m) (hc : l+m ≤ Fintype.card ι)
    (hld : l ≤ d) (hmd : m ≤ d) (f : b.Labels ι → ℂ) :
    (b.labels ι).ms (Tensor.step b.law (b.charM h θ t) (b.charL B θ) l m f) ≤
      stepLoss B n d (Fintype.card ι) l m * (b.labels ι).ms f := by
  refine Tensor.step_bound _ _ _ hl hm hc ?_ ?_ f (thetaErr B n d)
    (by unfold thetaErr; positivity) ?_
  · intros; simp [charM]
  · intro I _ T _ x
    unfold charL
    split
    · rw [norm_one]; norm_num
    · exact filtFT_rad hok.big (b.prod_min hok (nonempty_iff_ne_empty.mpr (by assumption)) x) _
  · intro I hi T ht S hs hts
    rw [mem_avoid] at ht hs
    exact b.step_rem_pair hok hh hhB θ t I T S (hi.trans hmd) ht.1.symm hs.1.symm
      (ht.2.le.trans hld) (hs.2.trans ht.2.symm) hts f
end Band
end E821
