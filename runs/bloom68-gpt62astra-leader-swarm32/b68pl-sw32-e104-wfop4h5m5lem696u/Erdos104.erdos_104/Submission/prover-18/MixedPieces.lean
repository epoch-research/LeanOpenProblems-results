import Submission.PlaceOver
import Submission.ScalarContacts

/-!
# Hereditary mixed-place reduction to ordered geometric mark families

The ambient field of each tested place is replaced by an algebraically closed valued
field with the correct residue. Sorting, flipping both coordinate sides if necessary, and
tricoloring the actual sites give three disjoint role rosters with one prescribed inequality
between spoke profiles. All restrictions count true original marks.
-/
noncomputable section
namespace Erdos104.GaugeLayer
open TauCeti Finset Erdos104.PlaceOver
attribute [local instance] Classical.propDecidable Classical.decEq

namespace Diagram
variable {F L I E : Type*} [Field F] [Field L] (D : Diagram F I E)

/-- Apply a genuine field embedding to all scalar coordinates; the site and center labels do
not change and all old hits stay true. -/
def mapCoeffs (φ : F →+* L) : Diagram L I E := {
  z := φ ∘ D.z, w := φ ∘ D.w, z_inj := φ.injective.comp D.z_inj, w_inj := φ.injective.comp D.w_inj,
  Z := φ ∘ D.Z, W := φ ∘ D.W, site := D.site, site_inj := D.site_inj,
  inc := fun e a => by simpa only [Function.comp_apply,←map_sub,←map_mul,D.inc,map_one] }

variable {k : Type*} [Field k] [Algebra k F]

abbrev geom := D.mapCoeffs (algebraMap F (AlgebraicClosure F))

private abbrev Key := Bool × Fin 3 × Fin 3 × Fin 3

private lemma sort_lt {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    (e : E) (a b : Fin 3) (hab : v (D.u e a) < v (D.u e b)) :
    ∃ i : Key, (D.oriented i.1).Sorted v e i.2.1 i.2.2.1 i.2.2.2 := by
  have hab' : a ≠ b := by intro h; simp [h] at hab
  obtain ⟨c,hac,hbc⟩ : ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by fin_cases a <;> fin_cases b <;> decide
  rcases lt_trichotomy (v (D.u e c)) (v (D.u e a)) with h | h | h
  · exact ⟨⟨false,c,a,b⟩, Ne.symm hac,Ne.symm hbc,hab',h,hab.le⟩
  · refine ⟨⟨true,b,a,c⟩, Ne.symm hab',hbc,hac,?_,?_⟩
    · have hv (i : Fin 3) : v (D.flip.u e i) = (v (D.u e i))⁻¹ := by
        rw [show D.flip.u e i = (D.u e i)⁻¹ from (inv_eq_of_mul_eq_one_right (D.inc e i)).symm, map_inv₀]
      change v (D.flip.u e b) < v (D.flip.u e a)
      rw [hv,hv,inv_lt_inv₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (D.u_ne _ _)))
        (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (D.u_ne _ _)))]
      exact hab
    · change v (D.flip.u e a) ≤ v (D.flip.u e c)
      have hv (i : Fin 3) : v (D.flip.u e i) = (v (D.u e i))⁻¹ := by
        rw [show D.flip.u e i = (D.u e i)⁻¹ from (inv_eq_of_mul_eq_one_right (D.inc e i)).symm, map_inv₀]
      rw [hv,hv,h]
  · by_cases h' : v (D.u e b) ≤ v (D.u e c)
    · exact ⟨⟨false,a,b,c⟩,hab',hac,hbc,hab,h'⟩
    · exact ⟨⟨false,a,c,b⟩,hac,hab',Ne.symm hbc,h,(lt_of_not_ge h').le⟩

/-- Each original mixed event belongs to an ordered geometric piece, including when the
lowest old value is repeated. In that case flipping both sides turns it into a repeated
upper value, with a single strict minimum. -/
theorem sorted_of_mixed (v : Place k F) (e : E) (he : D.Mixed (placeOrder v) e) :
    ∃ (b : Bool) (a c d : Fin 3), (D.geom.oriented b).Sorted (geometric v).O.valuation e a c d := by
  obtain ⟨a,b,hab⟩ := he
  let ψ := algebraMap F (AlgebraicClosure F)
  have hv (i : Fin 3) : D.geom.u e i = ψ (D.u e i) := (map_sub ψ _ _).symm
  have hn : (geometric v).O.valuation (D.geom.u e a) ≠ (geometric v).O.valuation (D.geom.u e b) := by
    rw [hv,hv]; exact ((geometric v).ord_ne_iff (D.u_ne _ _) (D.u_ne _ _)).mp hab
  have hgo := D.geom.sort_lt (geometric v).O.valuation e
  obtain ⟨⟨q,a,c,d⟩,h⟩ := hn.lt_or_gt.elim (hgo a b) (hgo b a)
  exact ⟨q,a,c,d,h⟩

variable [Fintype I] [Fintype E]

private lemma colors_per_edge (e : E) :
    27*(univ.filter (fun f => D.ProperColor f e)).card = Fintype.card (I→Fin 3) := by
  classical
  let T := univ.image (D.site e)
  let g := Function.invFun (D.site e)
  have hgf : Function.LeftInverse g (D.site e) := Function.leftInverse_invFun (D.site_inj _)
  let bank (i : I) : Finset (Fin 3) := if i ∈ T then {g i} else univ
  have hh : (univ.filter (fun f => D.ProperColor f e)) = Fintype.piFinset bank := by
    ext f; simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i; by_cases hi : i ∈ T
      · obtain ⟨a,_,rfl⟩ := mem_image.mp hi
        simp only [bank,hi,if_true,mem_singleton]; rw [hgf,h]
      · simp [bank,hi]
    · intro h a
      have hi : D.site e a ∈ T := mem_image_of_mem _ (mem_univ _)
      simpa [bank,hi,hgf a] using h (D.site e a)
  rw [hh,Fintype.card_piFinset,Fintype.card_fun,Fintype.card_fin]
  have hT : T.card = 3 := by simp [T,card_image_of_injective _ (D.site_inj _)]
  have h₁ (i : I) : (bank i).card = if i ∈ T then 1 else 3 := by by_cases h : i ∈ T <;> simp [bank,h]
  simp only [h₁,prod_ite,prod_const_one,one_mul,prod_const]
  have hcomp : (univ.filter fun i => i ∉ T) = Tᶜ := by ext; simp
  rw [hcomp,card_compl,hT,← show 3^3=27 by decide,←pow_add]
  congr 1; have h := T.card_le_univ; omega

/-- No assumption that the incoming three slot rosters are disjoint. -/
theorem proper_color (B : Finset E) : ∃ f : I → Fin 3, B.card ≤ 27*(B.filter (D.ProperColor f)).card := by
  classical
  let C := I → Fin 3
  let col (f : C) := (B.filter (D.ProperColor f)).card
  have hrow (e : E) : (∑ f : C, if D.ProperColor f e then 1 else 0) = (univ.filter fun f : C => D.ProperColor f e).card := by
    rw [card_filter]
  have htotal : (∑ f : C, B.card) = ∑ f : C, 27*col f := by
    calc _ = ∑ _e ∈ B, Fintype.card C := by simp [mul_comm]
         _ = ∑ e ∈ B, ∑ f : C, 27*(if D.ProperColor f e then 1 else 0) := by
           apply sum_congr rfl; intro e _; rw [←mul_sum,hrow]; exact (D.colors_per_edge e).symm
         _ = _ := by rw [sum_comm]; simp only [col,card_filter,mul_sum]
  obtain ⟨f,_,hf⟩ := exists_le_of_sum_le univ_nonempty htotal.le
  exact ⟨f,hf⟩

/-- Mixed marks supported entirely on a given site subset. -/
def mixedMarks (v : Place k F) (S : Finset I) : Finset E :=
  univ.filter (fun e => D.Mixed (placeOrder v) e ∧ ∀ i, D.site e i ∈ S)

/-- A dense oriented, sorted, tricolored actual subsystem of the original mixed population
on `S`. `54` uses the crude count of all triples of slots and both coordinate choices,
including unused/repeated keys; `27` is the uniform role-coloring loss. -/
theorem ordered_family (v : Place k F) (S : Finset I) :
    ∃ (b : Bool) (i j l : Fin 3) (f : I → Fin 3) (B : Finset E),
      (D.mixedMarks v S).card ≤ (54*27)*B.card ∧ B ⊆ D.mixedMarks v S ∧
      (∀ e ∈ B, D.ProperColor f e) ∧ ∀ e ∈ B, (D.geom.oriented b).Sorted (geometric v).O.valuation e i j l := by
  let S₀ := D.mixedMarks v S
  let piece (i : Key) := S₀.filter (fun e => (D.geom.oriented i.1).Sorted (geometric v).O.valuation e i.2.1 i.2.2.1 i.2.2.2)
  have hsub : S₀ ⊆ univ.biUnion piece := by
    intro e he; obtain ⟨b,i,j,l,hh⟩ := D.sorted_of_mixed v e (mem_filter.mp he).2.1
    apply mem_biUnion.mpr; exact ⟨⟨b,i,j,l⟩, mem_univ _, mem_filter.mpr ⟨he,hh⟩⟩
  obtain ⟨x,_,hx⟩ := exists_mem_eq_sup univ (f:=fun i:Key => (piece i).card) univ_nonempty
  have hm : S₀.card ≤ 54*(piece x).card := by
    calc _ ≤ ∑ i : Key, (piece i).card := (card_le_card hsub).trans card_biUnion_le
         _ ≤ ∑ _ : Key, (piece x).card := sum_le_sum fun i _ => (le_sup (f:=fun j => (piece j).card) (mem_univ i)).trans_eq hx
         _ = _ := by simp [Key]
  obtain ⟨f,hf⟩ := D.proper_color (piece x)
  let B := (piece x).filter (D.ProperColor f)
  refine ⟨x.1,x.2.1,x.2.2.1,x.2.2.2,f,B,?_,?_,?_,?_⟩
  · exact hm.trans ((Nat.mul_le_mul_left 54 hf).trans_eq (Nat.mul_assoc 54 27 B.card).symm)
  · exact (filter_subset ..).trans (filter_subset ..)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2

/-- The pointwise geometric oracle only concerns already sorted true families in the
algebraically closed overfield. It need not construct a monotone all-scale envelope, or
recognize private events of the global gauge argument. Each fixed marking-oriented test
can be checked at each place in isolation. -/
def OrderedQuota (D : Diagram F I E) (k : Type*) [Field k] [Algebra k F] (d T : ℕ) : Prop :=
  ∀ (v : Place k F) (S : Finset I), T ≤ S.card → ∀ (b : Bool) (i j l : Fin 3)
    (f : I → Fin 3) (B : Finset E), (∀ e ∈ B, ∀ a, D.site e a ∈ S) →
    (∀ e ∈ B, D.ProperColor f e) →
    (∀ e ∈ B, (D.geom.oriented b).Sorted (geometric v).O.valuation e i j l) → d*B.card ≤ S.card^2

/-- Build a monotone envelope at one requested precision. Only one ordered-population
threshold is used, and the returned owner cutoff is uniform in all diagrams. -/
theorem envelope_from_sorted (hF : IsFunctionField k F) (K d T : ℕ) (hd : 0 < d) (hc : D.PairCap K)
    (hQ : D.OrderedQuota k (d*(54*27)) T) :
    ∃ Q : ℕ → ℕ, Monotone Q ∧ D.HereditaryMixed (D.orders hF) Q ∧
      ∀ u, d*(K*T^2) < u → d*Q u ≤ u^2 := by
  let Q (u : ℕ) := max (K*T^2) (u^2/d)
  refine ⟨Q,fun x y h => max_le_max_left _ (Nat.div_le_div_right (Nat.pow_le_pow_left h _)),?_,?_⟩
  · intro v S; change (D.mixedMarks v.val S).card ≤ Q S.card
    by_cases ht : T ≤ S.card
    · obtain ⟨b,i,j,l,f,B,hm,hh,hf,hb⟩ := D.ordered_family v.val S
      have hu := hQ v.val S ht b i j l f B (fun e he => (mem_filter.mp (hh he)).2.2) hf hb
      apply le_trans _ (le_max_right ..); apply (Nat.le_div_iff_mul_le hd).mpr
      calc _ = d*(D.mixedMarks v.val S).card := Nat.mul_comm ..
           _ ≤ d*((54*27)*B.card) := Nat.mul_le_mul_left d hm
           _ = d*(54*27)*B.card := (Nat.mul_assoc ..).symm
           _ ≤ _ := hu
    · have hu := D.bounded_pair hc 0 1 (by decide) (D.mixedMarks v.val S) S S (fun e he =>
          ⟨(mem_filter.mp he).2.2 0,(mem_filter.mp he).2.2 1⟩)
      apply le_trans _ (le_max_left ..)
      calc _ ≤ K*S.card*S.card := hu
           _ = K*S.card^2 := by ring
           _ ≤ _ := by gcongr; omega
  · intro u hu; by_cases h : K*T^2 ≤ u^2/d
    · simpa only [Q,max_eq_right h] using Nat.mul_div_le (u^2) d
    · dsimp only [Q]; rw [max_eq_left (Nat.le_of_not_ge h)]; exact hu.le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)

/-- Finite numerical index required by the sorted geometric oracle. -/
def budgetA (K L m : ℕ) := 2*precisionIndex L m*(56+120*K)+1

def budgetD (K L m : ℕ) := (budgetA K L m + 1)^2 * budgetA K L m

/-- From the geometric sorted-family threshold `T`, compute a single owner cutoff and
eliminate *both* intermediate envelope assumptions of `gauges_of_raw`. -/
theorem gauges_of_sorted [Infinite k] [IsAlgClosed k] [Nonempty I] (hF : IsFunctionField k F)
    (J : Finset E) {L m K H T : ℕ} (hg : D.OrderedQuota k (budgetD K L m*(54*27)) T)
    (hc : D.PairCap K) (hz : ∀ i, Erdos104.FunctionHeight.height hF (D.z i) ≤ H)
    (hw : ∀ i, Erdos104.FunctionHeight.height hF (D.w i) ≤ H) (hH : 0 < H)
    (hden : (Fintype.card I)^2 ≤ L*J.card) :
    let s := budgetD K L m*(K*T^2)
    s < Fintype.card I →
    (∀ (N : ℕ) (t : Erdos104.ScalarContact.Raw hF I (Fin N) H (rawCap K s)),
      24*precisionIndex L m*t.marks.card ≤ (Fintype.card I)^2*H) →
    ∃ B ⊆ J, J.card^2 ≤ 4*K*(Fintype.card I)^2*B.card ∧
      ∃ γ : I → Fˣ, (∀ i, γ i = 1 ∨ ∃ e ∈ J, ∃ f ∈ J, ∃ a : Fin 3,
        γ i = D.gain e a 1 * D.gain f 1 0) ∧
      (∀ i, Erdos104.FunctionHeight.height hF (γ i : F) ≤ 16*(H:ℤ)) ∧ ∀ e ∈ B, ∀ a b : Fin 3,
        (m+1:ℕ)*Erdos104.FunctionHeight.height hF (((D.gain e a b)/(γ (D.site e a)/γ (D.site e b))) : F) ≤ H := by
  dsimp only; intro hn hsmall
  have ha : 0 < budgetA K L m := Nat.succ_pos _
  have hd : 0 < budgetD K L m := Nat.mul_pos (pow_pos (Nat.succ_pos _) 2) ha
  obtain ⟨Q,hq,hQ,hT⟩ := D.envelope_from_sorted hF K _ T hd hc hg
  apply D.gauges_of_raw hF J (Q:=Q) ?_ hq hQ hn hc hz hw hH hden hsmall
  exact ⟨budgetA K L m, ha,Nat.le_succ _,by simpa only [budgetD, mul_assoc] using hT⟩

end Diagram
end Erdos104.GaugeLayer
