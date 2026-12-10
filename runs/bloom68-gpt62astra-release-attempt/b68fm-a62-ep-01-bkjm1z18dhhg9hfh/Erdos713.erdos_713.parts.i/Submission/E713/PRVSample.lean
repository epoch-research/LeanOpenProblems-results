import Submission.E713.PrismUpperDefs
import Submission.E713.UAvg

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Exposing a single fresh coordinate of a uniform finite tuple. The estimates
are unconditional, and allow both the target and the forbidden set to depend
on all the unexposed coordinates. -/
noncomputable section
open Filter Topology SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PRV
abbrev V (hs : Hosts) (i : ℕ) := Fin (hs.n i)

lemma full_all {I : Type*} [Finite I] {X : ℕ → Type*} [∀ i, Finite (X i)]
    {p : ∀ i, X i → I → Prop} (hp : ∀ j, UA (fun i x ↦ p i x j)) :
    UA (fun i x ↦ ∀ j, p i x j) := (ua_forall_iff _).2 hp

lemma full_inj {I : Type*} [Finite I] {X Y : ℕ → Type*} [∀ i, Finite (X i)]
    (f : ∀ i, X i → I → Y i) (hf : ∀ a b, a ≠ b → UA (fun i x ↦ f i x a ≠ f i x b)) :
    UA (fun i x ↦ Function.Injective (f i x)) := by
  apply (full_all (p := fun i x a ↦ ∀ b, a ≠ b → f i x a ≠ f i x b) ?_).mono
  · intro i x h a b e; exact not_not.mp (fun n ↦ h a b n e)
  · intro a; apply full_all; intro b; by_cases n : a = b
    · exact UA.of_forall fun _ _ h ↦ (h n).elim
    · exact (hf a b n).mono fun _ _ h _ ↦ h

lemma small_degree (hs : Hosts) (ht : Thin hs) :
    Tendsto (fun i ↦ (hs.D i : ℝ) / hs.n i) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 - (1/2+1/100) : ℝ))).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hs.grows)
  apply squeeze_zero' (.of_forall fun _ ↦ by positivity) _ h
  filter_upwards [ht,hs.grows.eventually_gt_atTop 0] with i hD hn
  simp only [Function.comp_apply,neg_sub,Real.rpow_sub (Nat.cast_pos.mpr hn : (0:ℝ) < hs.n i), Real.rpow_one]
  gcongr

lemma atom_small (hs : Hosts) : Tendsto (fun i ↦ 1 / (hs.n i : ℝ)) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hs.grows

lemma num_eq_pt {X : Type*} [Finite X] (a : X) : num (fun x ↦ x = a) = 1 := by
  classical simp [num, Nat.card_eq_fintype_card]

lemma num_adj (hs : Hosts) (i : ℕ) (a : V hs i) : num ((hs.G i).Adj a) ≤ hs.D i := by
  change Nat.card ((hs.G i).neighborSet a) ≤ _
  rw [Nat.card_eq_fintype_card, (hs.G i).card_neighborSet_eq_degree]
  exact Finset.le_sup (f := fun v ↦ (hs.G i).degree v) (Finset.mem_univ a)

/-- A row-dependent permutation of the last independent variable misses any
row-dependent forbidden set of uniformly sublinear size. -/
lemma miss {hs : Hosts} {X : ℕ → Type*} [∀ i, Finite (X i)] {K : ℕ → ℕ}
    (hK : Tendsto (fun i ↦ (K i : ℝ) / hs.n i) atTop (𝓝 0))
    (B : ∀ i, X i → V hs i → Prop) (hB : ∀ i x, num (B i x) ≤ K i)
    (e : ∀ i, X i → Equiv.Perm (V hs i)) :
    UA (fun i (p : X i × V hs i) ↦ ¬ B i p.1 (e i p.1 p.2)) := by
  apply UA.comp_rows (r := fun i p ↦ ¬ B i p.1 p.2) _ e
  apply UA.of_fubini (ε := fun i ↦ (K i : ℝ) / hs.n i) (fun _ ↦ by positivity) hK
  apply UA.of_forall; intro i x
  simp only [not_not]; unfold rate; rw [Nat.card_fin]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hB i x) (by positivity)

abbrev Rest {I : Type*} (j : I) (X : Type*) := {k : I // k ≠ j} → X

def Away {I X Y : Type*} (j : I) (f : (I → X) → Y) : Prop :=
  ∀ m m', (∀ k, k ≠ j → m k = m' k) → f m = f m'

lemma away_eval {I X : Type*} {j k : I} (h : k ≠ j) : Away j (fun m : I → X ↦ m k) :=
  fun _ _ he ↦ he k h

lemma away₂ {I X Y Z T : Type*} {j : I} {f : (I → X) → Y} {g : (I → X) → Z}
    (b : Y → Z → T) (hf : Away j f) (hg : Away j g) : Away j (fun m ↦ b (f m) (g m)) :=
  fun m m' he ↦ congrArg₂ b (hf m m' he) (hg m m' he)

lemma expose {I : Type*} [Finite I] {hs : Hosts} (j : I) (k : I) (n : k ≠ j)
    (f : ∀ i, (I → V hs i) → V hs i) (hf : ∀ i, Away j (f i))
    (B : ∀ i, V hs i → V hs i → Prop) {K : ℕ → ℕ}
    (hK : Tendsto (fun i ↦ (K i : ℝ) / hs.n i) atTop (𝓝 0))
    (hB : ∀ i a, num (B i a) ≤ K i) : UA (fun i m ↦ ¬B i (f i m) (m j)) := by
  let e i := (Equiv.funSplitAt j (V hs i)).trans (Equiv.prodComm _ _)
  let F (i) (r : Rest j (V hs i)) := f i ((e i).symm (r,r ⟨k,n⟩))
  have h := miss hK (fun i r ↦ B i (F i r)) (fun i r ↦ hB i _) (fun _ _ ↦ Equiv.refl _)
  apply (h.comp_equiv e).mono; intro i m hm
  change ¬B i (F i (fun a ↦ m a.val)) (m j) at hm
  suffices F i (fun a ↦ m a.val) = f i m by rwa [this] at hm
  apply hf; intro l nl
  simp [e,Equiv.funSplitAt,Equiv.piSplitAt,nl]

lemma exposed_ne {I : Type*} [Finite I] {hs : Hosts} (j k : I) (n : k ≠ j)
    (f : ∀ i, (I → V hs i) → V hs i) (hf : ∀ i, Away j (f i)) :
    UA (fun i m ↦ m j ≠ f i m) :=
  expose j k n f hf (fun _ a x ↦ x = a) (K := fun _ ↦ 1) (by simpa using atom_small hs)
    (fun _ a ↦ (num_eq_pt a).le)

lemma exposed_nonadj {I : Type*} [Finite I] {hs : Hosts} (ht : Thin hs) (j k : I) (n : k ≠ j)
    (f : ∀ i, (I → V hs i) → V hs i) (hf : ∀ i, Away j (f i)) :
    UA (fun i m ↦ ¬(hs.G i).Adj (f i m) (m j)) :=
  expose j k n f hf (fun i ↦ (hs.G i).Adj) (small_degree hs ht) (num_adj hs)

/-- Marginal on two different coordinates of the product measure. -/
lemma pair_coords {I : Type*} [Finite I] {X : ℕ → Type*} [∀ i, Finite (X i)]
    {p : ∀ i, X i × X i → Prop} (hp : UA p) {j k : I} (n : k ≠ j) :
    UA (fun i (m : I → X i) ↦ p i (m j,m k)) := by
  let l : {a : I // a ≠ j} := ⟨k,n⟩
  let e i := (Equiv.funSplitAt j (X i)).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.funSplitAt l _)).trans
    (Equiv.prodAssoc _ _ _).symm)
  exact (hp.prod_fst (Y := fun i ↦ Rest l (X i))).comp_equiv e

end Erdos713Partial.Prism.PRV
