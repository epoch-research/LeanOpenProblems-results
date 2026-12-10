import Submission.Proof.StartF0Aux5
import Submission.Proof.TailF0Aux5
import Submission.Proof.TinyF0Aux5

/-! # Absolute core-survivor rarity at genuine large pivot starts
The pivot length need only cover the wheel. Its arbitrary per-prime relabelings
are fixed across starts. The inner survival count is an exact finite integer count.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.LargeF0Five
open Finset Filter Core5 StartF0Aux5
noncomputable section

abbrev V (P : Finset ℕ) := mass P recp

def slots (P : Finset ℕ) (σ : Labels P) (k n : ℕ) : Finset ℕ :=
  (range n).filter (fun j => ∀ p : P,(j:ZMod p.val) ≠ σ p k)

private def extphase (P : Finset ℕ) (x : U P) (p : ℕ) : ZMod p := if h : p∈P then x ⟨p,h⟩ else 0

private lemma harmonic_bound (Q : Finset ℕ) (w : ℝ) (hw : 1 ≤ w)
    (hQ : ∀q∈Q,q.Prime ∧ (q:ℝ)≤w) : ∑ q ∈ Q,1/(q:ℝ) ≤ 1+Real.log w := by
  have h := harmonic_floor_le_one_add_log w hw
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  simp only [one_div]
  apply LE.le.trans _ h
  apply sum_le_sum_of_subset_of_nonneg (fun i hi => mem_Icc.mpr ⟨(hQ i hi).1.pos,Nat.le_floor (hQ i hi).2⟩)
  intros; positivity

private lemma fiber (Q : Finset ℕ) (hQ : ∀p∈Q,p.Prime) (n : ℕ) :
    TailF0Aux5.FiberBound n (fun (i:Q) (j:ℕ) => (j:ZMod i.val)) := by
  intro i r
  let _ : NeZero i.val := ⟨(hQ _ i.property).ne_zero⟩
  have h := (abs_le.mp (TinyF0Aux5.class_count n r.val (hQ _ i.property).pos)).2
  have eq (j : ℕ) : ((j:ZMod i.val)=r) ↔ j≡r.val [MOD i.val] := by
    rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  simp_rw [eq]
  linarith only [h]

private lemma mass_nonneg' {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime) : 0≤V Q :=
  Core5.mass_nonneg _ _ fun q h => recp_unit (hQ q h)

/-- Common exceptional-set bound for a fixed row length. Both prime omissions
and arbitrary (including affine) permutations per residue coordinate are allowed. -/
theorem fixed {c τ K : ℝ} (hc : 0<c) (hτ : 0<τ) (hK : 0 ≤ K) :
    ∀ᶠ w : ℝ in atTop, ∀ (R : Finset ℕ), (∀ p∈R,p.Prime ∧ (p:ℝ)≤w) →
    ∀ (n L m : ℕ), w^c ≤ n → den R ≤ L → ∀ σ : Labels R,
      (((Ico m (m+L)).filter (fun k => τ*n*V R ≤ |((slots R σ k n).card:ℝ)-n*V R|)).card : ℝ) ≤ L*w^(-K) := by
  classical
  obtain ⟨α,hα,_,htiny⟩ := TinyF0Aux5.eventually_tiny hc (half_pos hτ)
  obtain ⟨C,hC,hClo⟩ := TinyF0Aux5.log_mass_lower
  have hfisc := FiscF0Aux5.eventually_density_weighted (κ:=τ/2) (C:=C) (T:=0) hc hα
      (half_pos hτ) hC le_rfl hK 2
  filter_upwards [htiny,hfisc,eventually_ge_atTop (2:ℝ)] with w hw hf hw2
  intro R hR n L m hn hL σ
  let y := w^α
  have hy : 1<y := hw.1
  let P := R.filter (fun p:ℕ => (p:ℝ) ≤ y)
  let Q := R.filter (fun p:ℕ => ¬(p:ℝ) ≤ y)
  have hPR : P⊆R := filter_subset _ _
  have hQR : Q⊆R := filter_subset _ _
  have hU : P∪Q=R := filter_union_filter_not_eq ..
  have hdis : Disjoint P Q := disjoint_left.mpr (fun _ hp hq => (mem_filter.mp hq).2 (mem_filter.mp hp).2)
  have hP : ∀p∈P,p.Prime := fun p h => (hR p (hPR h)).1
  have hQ : ∀q∈Q,q.Prime := fun q h => (hR q (hQR h)).1
  have hVPQ : V P*V Q=V R := by
    rw [←hU]; exact (prod_union hdis).symm
  have hVQ := mass_nonneg' hQ
  have hw1 : 1≤w := by linarith only [hw2]
  have hC' := hClo w hw1 R hR
  have hP' : ∀p∈P,p.Prime ∧ (p:ℝ) ≤ y := fun p h => ⟨hP p h,(mem_filter.mp h).2⟩
  have hQ' : ∀q∈Q,y ≤ (q:ℝ) := fun _ h => le_of_not_ge (mem_filter.mp h).2
  let _ : ∀p:P, NeZero p.val := neZero_of_primes hP
  let _ : ∀q:Q, NeZero q.val := neZero_of_primes hQ
  let S (x : U P) := TinyF0Aux5.avoid n P (extphase P x)
  let tag (p : Q) (j:ℕ) := (j:ZMod p.val)
  let X (x : U P) (z : U Q) := TailF0Aux5.T (S x) tag z
  let F (x : U P) (z : U Q) := if τ*n*V R ≤ |X x z - n*V R| then (1:ℝ) else 0
  let E (x : U P) (z : U Q) := if (τ/2)*n*V R ≤ |X x z - (S x).card*V Q| then (1:ℝ) else 0
  have F0 (x) (z) : 0 ≤ F x z := by dsimp only [F];split <;> norm_num
  have hVQeq : (∏ i : Q,(1-(1/(i.val:ℝ)))) = V Q :=
    (Q.prod_subtype (p := (· ∈ Q)) (fun _ => Iff.rfl) (fun q => 1-1/(q:ℝ))).symm
  have mean2 (x : U P) : 2*Affine5.avg (F x) ≤ w^(-K) := by
    have hS := hw.2.2 n hn P hP' (extphase P x)
    have hnear : |(S x).card*V Q - n*V R| ≤ τ/2*n*V R := by
      rw [←hVPQ,←mul_assoc, ←sub_mul,abs_mul,abs_of_nonneg hVQ, ←mul_assoc]
      exact mul_le_mul_of_nonneg_right hS hVQ
    have hsub : Affine5.avg (F x) ≤ Affine5.avg (E x) := by
      apply RareMGF12.av_mono
      intro z
      dsimp only [F,E]
      split_ifs <;> try norm_num
      linarith only [abs_sub_le (X x z) ((S x).card*V Q) (n*V R),hnear,‹τ*n*V R ≤ _›,lt_of_not_ge ‹¬_ ≤ _›]
    have hsum : (∑ q : Q, 1/(q.val:ℝ)) ≤ 1+Real.log w := by
      rw [←Q.sum_subtype (p := (· ∈ Q)) (fun _ => Iff.rfl) (fun q => 1/(q:ℝ))]
      exact harmonic_bound _ _ hw1 (fun q h => hR q (hQR h))
    have lap := TailF0Aux5.tail_laplace (p:=fun q:Q => q.val) (n:=n) (S:=S x)
      (filter_subset _ _) tag (fiber Q hQ n) (zero_lt_one.trans hy) (fun q => hQ' _ q.property) hsum
      (τ/2*n*V R)
    rw [hVQeq] at lap
    change FiscF0Aux5.Laplace _ _ _ (Affine5.avg (E x)) at lap
    have hp0 : 0 ≤ Affine5.avg (E x) := by unfold Affine5.avg; apply div_nonneg _ (Nat.cast_nonneg _); apply sum_nonneg; intro i _; dsimp only [E]; split <;> norm_num
    exact (mul_le_mul_of_nonneg_left hsub (by norm_num : (0:ℝ) ≤ 2)).trans
      (hf _ y _ _ (V R) _ _ 2 hn le_rfl le_rfl le_rfl hC' le_rfl hp0 lap (by simp))
  let s : Labels P := fun p => σ ⟨p.val,hPR p.property⟩
  let t : Labels Q := fun q => σ ⟨q.val,hQR q.property⟩
  have hrep k : X (phase s k) (phase t k) = (slots R σ k n).card := by
    unfold X TailF0Aux5.T S TinyF0Aux5.avoid slots
    congr 2
    ext j
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨⟨hj,hp⟩,hq⟩
      refine ⟨hj,fun i => ?_⟩
      by_cases hi : (i.val:ℝ) ≤ y
      · have hip : i.val ∈ P := mem_filter.mpr ⟨i.property,hi⟩
        simpa only [extphase,dif_pos hip] using hp i.val hip
      · exact hq ⟨i.val,mem_filter.mpr ⟨i.property,hi⟩⟩
    · rintro ⟨hj,h⟩
      refine ⟨⟨hj,fun p hp => ?_⟩, fun q => h ⟨q.val,hQR q.property⟩⟩
      simpa only [extphase,dif_pos hp] using h ⟨p,hPR hp⟩
  have hL' : 0 < L := (den_pos _ fun p h => (hR p h).1).trans_le hL
  have hwheel : wheel P Q ≤ L := by simpa only [wheel,hU,den] using hL
  have htf := transfer_Ico hP hQ hdis s t m hwheel F F0 (α:= w^(-K)/2)
    (fun x => by linarith only [mean2 x])
  simp only [F,hrep,sum_boole] at htf
  have hff := (div_le_iff₀ (show (0:ℝ) < L by exact_mod_cast hL')).mp htf
  nlinarith only [hff]

/-- The slot length can depend on the entire start. The restrictions on its size
are imposed in the bad-set filter, not as restrictions on the other starts. -/
theorem varying {c τ K J : ℝ} (hc : 0<c) (hτ : 0<τ) (hK : 0≤K) (hJ : 0≤J) :
    ∀ᶠ w : ℝ in atTop, ∀ (R : Finset ℕ), (∀ p∈R,p.Prime ∧ (p:ℝ)≤w) →
    ∀ (n : ℕ → ℕ) (L m : ℕ), den R ≤ L → ∀ σ : Labels R,
      (((Ico m (m+L)).filter (fun k => w^c ≤ n k ∧ (n k:ℝ) ≤ w^J ∧
        τ*n k*V R ≤ |((slots R σ k (n k)).card:ℝ)-n k*V R|)).card : ℝ) ≤ L*w^(-K) := by
  classical
  filter_upwards [fixed hc hτ (add_nonneg hK hJ),eventually_gt_atTop (1:ℝ)] with w h hw
  intro R hR n L m hL σ
  let D := Icc ⌈w^c⌉₊ ⌊w^J⌋₊
  let I := Ico m (m+L)
  let B (a : ℕ) := I.filter fun k => τ*a*V R ≤ |((slots R σ k a).card:ℝ)-a*V R|
  let S := I.filter fun k => w^c ≤ n k ∧ (n k:ℝ) ≤ w^J ∧
        τ*n k*V R ≤ |((slots R σ k (n k)).card:ℝ)-n k*V R|
  change (S.card:ℝ) ≤ _
  have hD : (D.card:ℝ) ≤ w^J := by
    have ha := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans hw) c)
    have hh : D.card ≤ ⌊w^J⌋₊ := by rw [Nat.card_Icc];omega
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (Real.rpow_nonneg (zero_lt_one.trans hw).le _))
  have hS : S ⊆ D.biUnion B := by
    intro k hk
    obtain ⟨hi,hl,hu,ht⟩ := mem_filter.mp hk
    exact mem_biUnion.mpr ⟨n k,mem_Icc.mpr ⟨Nat.ceil_le.mpr hl,Nat.le_floor hu⟩,mem_filter.mpr ⟨hi,ht⟩⟩
  calc _ ≤ ((∑ a ∈ D,(B a).card : ℕ) : ℝ) := Nat.cast_le.mpr <| (card_le_card hS).trans card_biUnion_le
       _ ≤ ∑ _a ∈ D,(L:ℝ)*w^(-(K+J)) := by
         rw [Nat.cast_sum]
         exact sum_le_sum fun a ha => h R hR a L m (Nat.ceil_le.mp (mem_Icc.mp ha).1) hL σ
       _ = D.card*((L:ℝ)*w^(-(K+J))) := by simp
       _ ≤ w^J*((L:ℝ)*w^(-(K+J))) := mul_le_mul_of_nonneg_right hD (by positivity)
       _ = _ := by rw [mul_left_comm,←Real.rpow_add (zero_lt_one.trans hw)];congr 2;ring

/-- The actual pivot child with first index `k`, parent constant `A`, coprime
stride `d`, and pivot `q`: slot `j` equals `A + d(k + qj)` at every prime. -/
def child (P : Finset ℕ) (r : ℕ → ℤ) (A : ℤ) (d q k n : ℕ) : Finset ℕ :=
  (range n).filter fun j => ∀ p∈P, ¬ A + (d:ℤ)*((k:ℤ)+q*j) ≡ r p [ZMOD p]

private def permChild {p : ℕ} (d q : (ZMod p)ˣ) (b : ZMod p) : Equiv.Perm (ZMod p) :=
  (Equiv.neg _).trans ((Equiv.addRight ((d⁻¹: (ZMod p)ˣ)*b)).trans q⁻¹.mulLeft)

private lemma perm_iff {p : ℕ} (d q : (ZMod p)ˣ) (b k j : ZMod p) :
    j = permChild d q b k ↔ (d:ZMod p)*(k+q*j)=b := by
  change j = (↑q⁻¹:ZMod p)*(-k+(↑d⁻¹:ZMod p)*b) ↔ _
  constructor
  · rintro rfl
    simp only [Units.mul_inv_cancel_left]; ring_nf; simp
  · intro hh
    rw [←hh,Units.inv_mul_cancel_left]; simp only [neg_add_cancel_left,Units.inv_mul_cancel_left]

lemma child_rep {P : Finset ℕ} (r : ℕ → ℤ) (A : ℤ) (d q : ℕ)
    (hd : ∀p∈P,d.Coprime p) (hq : ∀p∈P,q.Coprime p) :
    ∃ σ : Labels P,∀ k n,child P r A d q k n = slots P σ k n := by
  let ds (p:P) := ZMod.unitOfCoprime d (hd p.val p.property)
  let qs (p:P) := ZMod.unitOfCoprime q (hq p.val p.property)
  refine ⟨fun p => permChild (ds p) (qs p) ((r p.val:ZMod p.val) - (A:ZMod p.val)),?_⟩
  intro k n
  ext j
  simp only [child,slots,mem_filter,and_congr_right_iff]
  intro _
  rw [Subtype.forall]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_natCast,
    Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ne_eq,perm_iff]
  change ¬ (A:ZMod p) + (d:ZMod p) * (k + (q:ZMod p)*j) = r p ↔ ¬(d:ZMod p)*(k+(q:ZMod p)*j) =
    (r p : ZMod p)-A
  exact not_congr <| by constructor <;> intro h <;> linear_combination h

theorem child_rarity {c τ K J : ℝ} (hc : 0<c) (hτ : 0<τ) (hK : 0≤K) (hJ : 0≤J) :
    ∀ᶠ w : ℝ in atTop, ∀ (P : Finset ℕ), (∀ p∈P,p.Prime ∧ (p:ℝ)≤w) →
    ∀ (r : ℕ → ℤ) (A : ℤ) (d q m L : ℕ), (∀ p∈P,d.Coprime p ∧ q.Coprime p) → den P ≤ L →
    ∀ n : ℕ → ℕ, (((Ico m (m+L)).filter (fun k => w^c ≤ n k ∧ (n k:ℝ) ≤ w^J ∧
      τ*n k*V P ≤ |((child P r A d q k (n k)).card:ℝ)-n k*V P|)).card : ℝ) ≤ L*w^(-K) := by
  filter_upwards [varying hc hτ hK hJ] with w hw
  intro P hP r A d q m L hdq hL n
  obtain ⟨σ,hσ⟩ := child_rep r A d q (P:=P) (fun p h => (hdq p h).1) (fun p h => (hdq p h).2)
  simpa only [hσ] using hw P hP n L m hL σ
end
end Erdos970.LargeF0Five
