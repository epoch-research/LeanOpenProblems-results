import Submission.SplitApexRichFamily

/-!
# One simultaneous pair / right-vertex / all-literal-prefix peel

The labels are permanently retired by `OrientedTheta.prune_fibres_nonempty`.
All resulting statements concern the same nonempty family of original-host
admissible paths.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Rich
open Finset SimpleGraph OrientedTheta
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev PrefixLabel (a : ℕ) := (i : Fin (a+1)) × Path G i.val

def prefixes {n : ℕ} (H : Finset (Path G n)) (i : ℕ) (hi : i ≤ n) : Finset (Path G i) :=
  H.image (fun p => p.subpath i 0 (by omega))

def prefixFibre {n : ℕ} (H : Finset (Path G n)) (i : ℕ) (hi : i ≤ n) (q : Path G i) :
    Finset (Path G n) := H.filter (fun p => p.subpath i 0 (by omega) = q)

def rightNeighbors {n : ℕ} (H : Finset (Path G n)) (y : V) : Finset V :=
  (H.filter (fun p => p.last = y)).image Path.first

/-- Prefix labels are literal paths, and their count includes the first step
from the fixed reference vertex. -/
theorem prefixes_card_le {n : ℕ} (H : Finset (Path G n)) (w : V) (Δ : ℕ)
    (hmax : ∀ v, G.degree v ≤ Δ) (hadj : ∀ p ∈ H, G.Adj w p.first)
    (i : ℕ) (hi : i ≤ n) : (prefixes G H i hi).card ≤ Δ^(i+1) := by
  have hs : prefixes G H i hi ⊆ (G.neighborFinset w).biUnion (starting G i) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    refine mem_biUnion.mpr ⟨p.first,(G.mem_neighborFinset _ _).mpr (hadj p hp),?_⟩
    simp only [mem_starting,Path.subpath_first,Nat.zero_add,Fin.mk_zero]
  calc
    _ ≤ ((G.neighborFinset w).biUnion (starting G i)).card := card_le_card hs
    _ ≤ ∑ x ∈ G.neighborFinset w, (starting G i x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ G.neighborFinset w, Δ^i := sum_le_sum (fun x _ => starting_card_le G Δ hmax i x)
    _ = G.degree w*Δ^i := by simp
    _ ≤ Δ*Δ^i := Nat.mul_le_mul_right _ (hmax w)
    _ = Δ^(i+1) := by rw [pow_succ'];

/-- Minimal rich record. The last-layer graph and all physical reservoirs
below are constructed from `paths`, not from separately extracted witnesses. -/
structure RichFamily (F : ℕ → ℕ) (a Δ R S A d : ℕ) where
  reference : V
  colour : V → Fin (a+2)
  paths : Finset (Path G (a+1))
  nonempty : paths.Nonempty
  admissible : ∀ p ∈ paths, Admissible G F (a+1) p
  roles : ∀ p ∈ paths, roleGood G colour p
  avoids : ∀ p ∈ paths, reference ∉ p.support
  first_adj : ∀ p ∈ paths, G.Adj reference p.first
  last_card : (paths.image Path.last).card ≤ Δ^a
  pair_large : ∀ p ∈ paths, S ≤ (pairFibre G paths (p.first,p.last)).card
  pair_packed : ∀ p ∈ paths, ∀ q ∈ paths, p.first = q.first → p.last = q.last →
    p ≠ q → Disjoint p.interior q.interior
  right_large : ∀ p ∈ paths, d ≤ A*(rightNeighbors G paths p.last).card
  prefix_large : ∀ (i : Fin (a+1)) p, p ∈ paths →
    R*Δ^(a-i.val) ≤ (prefixFibre G paths i.val (by have := i.isLt; omega)
      (p.subpath i.val 0 (by have := i.isLt; omega))).card

namespace InitialFamily
variable {G} {F : ℕ → ℕ} {a Δ Q C d : ℕ}
variable (H : InitialFamily G F a Δ Q C d)

def prefixLabels : Finset (PrefixLabel G a) :=
  univ.sigma (fun i : Fin (a+1) => prefixes G H.paths i.val (Nat.le_of_lt i.isLt))

def labels : Finset ((V × V) ⊕ (V ⊕ PrefixLabel G a)) :=
  H.pairs.disjSum ((H.paths.image Path.last).disjSum H.prefixLabels)

def incidence (H : InitialFamily G F a Δ Q C d) (p : Path G (a+1)) : (V × V) ⊕ (V ⊕ PrefixLabel G a) → Prop
  | .inl e => p.first = e.1 ∧ p.last = e.2
  | .inr (.inl y) => p.last = y
  | .inr (.inr ⟨i,q⟩) => p.subpath i.val 0 (by have := i.isLt; omega) = q

def budget (H : InitialFamily G F a Δ Q C d) (R S A : ℕ) : (V × V) ⊕ (V ⊕ PrefixLabel G a) → ℝ
  | .inl _ => S
  | .inr (.inl _) => (Q:ℝ)*d/A
  | .inr (.inr ⟨i,_⟩) => R*(Δ:ℝ)^(a-i.val)

theorem prefix_budget_le (R : ℕ) (hmax : ∀ v, G.degree v ≤ Δ) :
    (∑ z ∈ H.prefixLabels, (R:ℝ)*(Δ:ℝ)^(a-z.1.val)) ≤
      (a+1)*R*(Δ:ℝ)^(a+1) := by
  rw [prefixLabels,sum_sigma]
  have hpre (i : Fin (a+1)) :
      ((prefixes G H.paths i.val (Nat.le_of_lt i.isLt)).card : ℝ) ≤ (Δ:ℝ)^(i.val+1) := by
    have hh := prefixes_card_le G H.paths H.reference Δ hmax
      (fun p hp => H.first_adj _ (H.paths_pair p hp)) i.val (Nat.le_of_lt i.isLt)
    have hhR : ((prefixes G H.paths i.val (Nat.le_of_lt i.isLt)).card : ℝ) ≤
        (Δ^(i.val+1) : ℕ) := Nat.cast_le.mpr hh
    simpa only [Nat.cast_pow] using hhR
  calc
    _ = ∑ i : Fin (a+1), ((prefixes G H.paths i.val (Nat.le_of_lt i.isLt)).card : ℝ)*
        ((R:ℝ)*(Δ:ℝ)^(a-i.val)) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i : Fin (a+1), (Δ:ℝ)^(i.val+1)*((R:ℝ)*(Δ:ℝ)^(a-i.val)) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hpre i) (by positivity))
    _ = ∑ _i : Fin (a+1), (R:ℝ)*(Δ:ℝ)^(a+1) := by
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm,←pow_add,show i.val+1+(a-i.val) = a+1 by have := i.isLt; omega]
    _ = _ := by simp; ring

/-- The complete first-deletion budget is strictly smaller than the initial
family. The denominators and all prefix costs are independent of `F (a+1)`. -/
theorem budget_small {K R S A : ℕ} (ha : 0 < a) (hS : 0 < S) (hd : 0 < d)
    (hC : 0 < C) (hK : 0 < K) (hA : 16*C*K^a ≤ A)
    (hQ : Q = 2*S) (hΔ : Δ = K*d)
    (hmax : ∀ v, G.degree v ≤ Δ)
    (hbig : 16*C*(a+1)*R*K^(a+1) ≤ Q) :
    (∑ z ∈ H.labels, H.budget R S A z) < H.paths.card := by
  have hAp : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hQp : 0 < Q := by omega
  have hE : 0 < H.pairs.card := by
    have hh := H.mass
    have hdj : 0 < d^(a+1) := pow_pos hd _
    nlinarith
  have hmass : (d:ℝ)^(a+1) ≤ C*H.pairs.card := by exact_mod_cast H.mass
  have hAr : (16:ℝ)*C*(K:ℝ)^a ≤ A := by exact_mod_cast hA
  have hbigR : (16:ℝ)*C*(a+1)*R*(K:ℝ)^(a+1) ≤ Q := by exact_mod_cast hbig
  have hAR : (0:ℝ) < A := by exact_mod_cast hAp
  have hCR : (0:ℝ) < C := by exact_mod_cast hC
  have hQR : (0:ℝ) < Q := by exact_mod_cast hQp
  have hER : (0:ℝ) < H.pairs.card := by exact_mod_cast hE
  have hlast : ((H.paths.image Path.last).card : ℝ) ≤ (Δ:ℝ)^a := by
    have hs : H.paths.image Path.last ⊆ H.pairs.image Prod.snd := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨(p.first,p.last),H.paths_pair p hp,rfl⟩
    exact_mod_cast (card_le_card hs).trans H.last_card
  have hY : ((H.paths.image Path.last).card : ℝ)*((Q:ℝ)*d/A) ≤
      (H.pairs.card:ℝ)*Q/16 := by
    apply (le_trans (mul_le_mul_of_nonneg_right hlast (by positivity)))
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 16)).mpr
    have hp : (Δ:ℝ)^a*((Q:ℝ)*d/A)*16*A ≤ (H.pairs.card:ℝ)*Q*A := by
      simp only [hΔ,Nat.cast_mul,mul_pow]
      have heq : (K:ℝ)^a*(d:ℝ)^a*((Q:ℝ)*d/A)*16*A =
          16*Q*(K:ℝ)^a*(d:ℝ)^(a+1) := by rw [pow_succ]; field_simp [hAR.ne']
      rw [heq]
      calc
        _ ≤ 16*Q*(K:ℝ)^a*(C*H.pairs.card) :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
        _ ≤ (H.pairs.card:ℝ)*Q*A := by nlinarith [mul_le_mul_of_nonneg_left hAr (le_of_lt (mul_pos hER hQR))]
    exact (mul_le_mul_iff_left₀ hAR).mp hp
  have hP : (a+1:ℝ)*R*(Δ:ℝ)^(a+1) ≤ (H.pairs.card:ℝ)*Q/16 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 16)).mpr
    simp only [hΔ,Nat.cast_mul,mul_pow]
    calc
      _ = (16*(a+1)*R*(K:ℝ)^(a+1))*(d:ℝ)^(a+1) := by ring
      _ ≤ (16*(a+1)*R*(K:ℝ)^(a+1))*(C*H.pairs.card) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ (H.pairs.card:ℝ)*Q := by
        nlinarith [mul_le_mul_of_nonneg_left hbigR (le_of_lt hER)]
  have hcost : (∑ z ∈ H.labels, H.budget R S A z) ≤
      (H.pairs.card:ℝ)*S + (H.pairs.card:ℝ)*Q/16 + (H.pairs.card:ℝ)*Q/16 := by
    simp only [labels,sum_disjSum,budget,sum_const,nsmul_eq_mul]
    have hh := add_le_add_left (add_le_add hY ((H.prefix_budget_le R hmax).trans hP))
      ((H.pairs.card:ℝ)*S)
    linarith only [hh]
  have hcard : (H.paths.card:ℝ) = H.pairs.card*Q := by exact_mod_cast H.card_paths ha
  rw [hcard]
  have hQr : (Q:ℝ) = 2*S := by exact_mod_cast hQ
  nlinarith [mul_pos hER hQR]

include H in
/-- Simultaneous rich extraction from the one initial family. -/
theorem peel {K R S A : ℕ} (ha : 0 < a) (hS : 0 < S) (hd : 0 < d)
    (hC : 0 < C) (hK : 0 < K) (hA : 16*C*K^a ≤ A)
    (hQ : Q = 2*S) (hΔ : Δ = K*d)
    (hmax : ∀ v, G.degree v ≤ Δ)
    (hbig : 16*C*(a+1)*R*K^(a+1) ≤ Q) :
    Nonempty (RichFamily G F a Δ R S A d) := by
  have hAp : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hAR : (0:ℝ) < A := by exact_mod_cast hAp
  have hQp : 0 < Q := by omega
  obtain ⟨Z,hZH,hZ,hr⟩ := prune_fibres_nonempty H.paths H.labels H.incidence
    (H.budget R S A) (by
      rintro (e | (y | ⟨i,q⟩)) _ <;> dsimp [budget] <;> positivity)
    (H.budget_small ha hS hd hC hK hA hQ hΔ hmax hbig)
  have hpair (p : Path G (a+1)) (hp : p ∈ Z) : S ≤ (pairFibre G Z (p.first,p.last)).card := by
    have he := H.paths_pair p (hZH hp)
    have hh := hr (.inl (p.first,p.last)) (by simp [labels,he]) p hp ⟨rfl,rfl⟩
    have hf : Z.filter (fun q => H.incidence q (.inl (p.first,p.last))) =
        pairFibre G Z (p.first,p.last) := by ext q; simp [incidence,pairFibre]
    rw [budget,hf] at hh
    exact_mod_cast hh
  refine ⟨{
    reference := H.reference
    colour := H.colour
    paths := Z
    nonempty := hZ
    admissible := fun p hp => H.paths_admissible p (hZH hp)
    roles := fun p hp => H.paths_roles p (hZH hp)
    avoids := fun p hp => H.paths_avoids p (hZH hp)
    first_adj := fun p hp => H.first_adj _ (H.paths_pair p (hZH hp))
    last_card := ?_
    pair_large := hpair
    pair_packed := ?_
    right_large := ?_
    prefix_large := ?_ }⟩
  · apply (card_le_card (show Z.image Path.last ⊆ H.pairs.image Prod.snd from ?_)).trans H.last_card
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(p.first,p.last),H.paths_pair p (hZH hp),rfl⟩
  · intro p hp q hq h0 h1 hpq
    let e : H.pairs := ⟨(p.first,p.last),H.paths_pair p (hZH hp)⟩
    exact H.pairFibre_packed e p ((mem_pairFibre G _ _ _).mpr ⟨hZH hp,rfl,rfl⟩)
      q ((mem_pairFibre G _ _ _).mpr ⟨hZH hq,h0.symm,h1.symm⟩) hpq
  · intro p hp
    let Y := Z.filter (fun q => q.last = p.last)
    let N := rightNeighbors G Z p.last
    have hmem : p.last ∈ H.paths.image Path.last := mem_image.mpr ⟨p,hZH hp,rfl⟩
    have hl := hr (.inr (.inl p.last)) (by simp [labels,hmem]) p hp rfl
    change (Q:ℝ)*d/A ≤ (Y.card:ℝ) at hl
    have hln : Q*d ≤ Y.card*A := by exact_mod_cast (div_le_iff₀ hAR).mp hl
    have hu : Y.card ≤ N.card*Q := by
      apply card_le_mul_fibres Y N Path.first Q (fun q hq => mem_image.mpr ⟨q,hq,rfl⟩)
      intro x hx
      obtain ⟨q,hq,hqx⟩ := mem_image.mp hx
      have hqe := H.paths_pair q (hZH (mem_filter.mp hq).1)
      have hqy := (mem_filter.mp hq).2
      rw [hqx,hqy] at hqe
      apply (card_le_card (show Y.filter (fun q => q.first = x) ⊆
        pairFibre G H.paths (x,p.last) from ?_)).trans_eq (H.pairFibre_card ha ⟨(x,p.last),hqe⟩)
      intro r hr
      obtain ⟨hrY,hr0⟩ := mem_filter.mp hr
      exact (mem_pairFibre G _ _ _).mpr ⟨hZH (mem_filter.mp hrY).1,hr0,(mem_filter.mp hrY).2⟩
    have hh : Q*d ≤ Q*(A*N.card) := by
      calc
        _ ≤ Y.card*A := hln
        _ ≤ (N.card*Q)*A := Nat.mul_le_mul_right _ hu
        _ = _ := by ring
    nlinarith
  · intro i p hp
    let q := p.subpath i.val 0 (by have := i.isLt; omega)
    have hmem : (⟨i,q⟩ : PrefixLabel G a) ∈ H.prefixLabels := by
      simp only [prefixLabels,mem_sigma,mem_univ,true_and]
      exact mem_image.mpr ⟨p,hZH hp,rfl⟩
    have hh := hr (.inr (.inr ⟨i,q⟩)) (by simp [labels,hmem]) p hp rfl
    have hf : Z.filter (fun z => H.incidence z (.inr (.inr ⟨i,q⟩))) =
        prefixFibre G Z i.val (Nat.le_of_lt i.isLt) q := by
      ext z; simp [incidence,prefixFibre]
    rw [budget,hf] at hh
    exact_mod_cast hh

end InitialFamily

/-- Universal finite rich-family extraction with an arbitrary fixed branching
budget. All uses of the current threshold are in the initial endpoint packing. -/
theorem extract_rich [Nonempty V] (F : ℕ → ℕ) (hF : F 1 = 1)
    (a K T d R S A : ℕ) (ha : 0 < a) (hK : 0 < K) (hT : 0 < T)
    (hd : 0 < d) (hS : 0 < S) (hFa : 0 < F a)
    (hmax : ∀ v, G.degree v ≤ K*d)
    (hA : 16*(8*T*F a*(a+2)^2)*K^a ≤ A)
    (hbig : 16*(8*T*F a*(a+2)^2)*(a+1)*R*K^(a+1) ≤ 2*S)
    (hthreshold : a^2*(4*(2*S)*(a+2)^a+1)*previousProduct F (a+1) ≤ F (a+1))
    (hlarge : Fintype.card V*d^(a+1) ≤ T*(univ.filter (Bad G F (a+1))).card) :
    Nonempty (RichFamily G F a (K*d) R S A d) := by
  obtain ⟨H⟩ := initial_family G F hF a (K*d) (2*S) T d ha (by omega) hT hmax hthreshold hlarge
  exact H.peel ha hS hd (by positivity) hK hA rfl rfl hmax hbig

end Erdos571.SplitApex.Rich
