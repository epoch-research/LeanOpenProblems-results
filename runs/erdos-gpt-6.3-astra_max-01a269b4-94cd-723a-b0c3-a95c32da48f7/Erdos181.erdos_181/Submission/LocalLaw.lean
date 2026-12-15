import Submission.Touch

/-!
# Comparing local laws

A pointwise product bound on all small coordinate sets transports to
arbitrary events on those sets. We allow an additional good-event filter.
-/

noncomputable section
namespace Erdos181.Law
open Finset Function
variable {I J Ω B : Type} [Fintype Ω] [Fintype B]

def push (μ : Law Ω) (f : Ω → B) : Law B where
  mass b := μ.P fun w ↦ f w = b
  nonneg _ := μ.P_nonneg _
  total := by
    classical
    unfold P
    rw [← E_sum μ _ (fun b w ↦ ind (f w = b))]
    simp [ind]

lemma push_support (μ : Law Ω) (f : Ω → B) {x : B} (hx : 0 < (μ.push f).mass x) :
    ∃ w, 0 < μ.mass w ∧ f w = x := exists_of_pos hx

lemma E_push (μ : Law Ω) (f : Ω → B) (g : B → ℝ) :
    (μ.push f).E g = μ.E (g ∘ f) := (E_of_mass _ _ f (fun _ ↦ rfl) g).symm

lemma P_push (μ : Law Ω) (f : Ω → B) (g : B → Prop) :
    (μ.push f).P g = μ.P (g ∘ f) := E_push μ f (ind ∘ g)

/-- An event determined by a specified set of entries. -/
def Reads (S : Finset I) (g : (I → B) → Prop) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → (g x ↔ g y)

/-- A system of forbidden events on row assignments. -/
structure Tests (J I B : Type) (k : ℕ) where
  scope : Scope J I k
  bad : J → (I → B) → Prop
  reads : ∀ j, Reads (scope.uses j) (bad j)

variable [Fintype I] [DecidableEq I]

def Bounded (μ : Law (I → B)) (r : I → Law B) (t : ℕ) (c : ℝ) : Prop :=
  ∀ (S : Finset I), #S ≤ t → ∀ g, Reads S g → μ.P g ≤ c * (pi r).P g

lemma P_mono_on {μ : Law Ω} {p q : Ω → Prop} (h : ∀ a, 0 < μ.mass a → p a → q a) :
    μ.P p ≤ μ.P q := E_le_on fun i hi ↦ ind_le (h i hi)

lemma P_all_eq (r : I → Law B) (S : Finset I) (a : I → B) :
    (pi r).P (fun x ↦ ∀ i ∈ S, x i = a i) = ∏ i ∈ S, (r i).mass (a i) := by
  let f (i : I) (b : B) := ind (i ∈ S → b = a i)
  have he (x : I → B) : ind (∀ i ∈ S, x i = a i) = ∏ i, f i (x i) := by
    simp only [f,prod_ind, mem_univ, true_implies]
  have h i : (r i).E (f i) = if i ∈ S then (r i).mass (a i) else 1 := by
    by_cases hi : i ∈ S
    · rw [if_pos hi, ← P_eq]
      unfold P
      simp [f,hi]
    · simp [f,hi]
  simp only [P, he,E_prod,h,prod_ite_mem,univ_inter]

lemma local_bound (μ : Law Ω) (x : Ω → I → B) (p : Ω → Prop) (r : I → Law B)
    (S : Finset I) (c : ℝ)
    (h : ∀ a : I → B, μ.P (fun w ↦ p w ∧ ∀ i ∈ S, x w i = a i) ≤
      c * ∏ i ∈ S, (r i).mass (a i)) (g : (I → B) → Prop) (hg : Reads S g) :
    μ.P (fun w ↦ p w ∧ g (x w)) ≤ c * (pi r).P g := by
  classical
  obtain ⟨w₀,-,-⟩ := exists_of_pos (by rw [P_true]; norm_num : 0 < μ.P (fun _ ↦ True))
  let z (a : S → B) (i : I) := if hi : i ∈ S then a ⟨i,hi⟩ else x w₀ i
  let e (a : S → B) (u : I → B) := ∀ i ∈ S, u i = z a i
  have hp (a : S → B) : μ.P (fun w ↦ p w ∧ e a (x w)) ≤ c * (pi r).P (e a) := by
    unfold e
    rw [P_all_eq]
    exact h (z a)
  let F := univ.filter (fun a ↦ g (z a))
  calc
    _ ≤ μ.P (fun w ↦ ∃ a ∈ F, p w ∧ e a (x w)) := by
      apply P_mono
      rintro w ⟨hw,hw'⟩
      let a (i : S) := x w i
      have hh : e a (x w) := by intro i hi; simp [z,hi,a]
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,(hg _ _ hh).mp hw'⟩,hw,hh⟩
    _ ≤ _ := P_exists μ F (fun a w ↦ p w ∧ e a (x w))
    _ ≤ ∑ a ∈ F, c * (pi r).P (e a) := sum_le_sum fun a _ ↦ hp a
    _ = c * (pi r).P g := by
      rw [← mul_sum]
      congr 1
      unfold P
      rw [← E_sum (pi r) F (fun a u ↦ ind (e a u))]
      apply E_congr
      intro u
      let v : S → B := fun i ↦ u i
      have hv : e v u := by intro i hi; simp [v,z,hi]
      have hu (a) : e a u ↔ v = a := by
        refine ⟨fun ha ↦ ?_, fun he ↦ he ▸ hv⟩
        funext i
        simpa [v,z,i.property] using ha i i.property
      simp only [hu, ← ind_eq_sum]
      simp [F, ← hg _ _ hv]

end Erdos181.Law

namespace Erdos181.Scope
open Finset Law
variable {I J L Ω B : Type} {k d : ℕ}

def either (s : Scope I J d) (t : Scope L J k) : Scope (I ⊕ L) J (d+k) where
  uses := Sum.elim s.uses t.uses
  users j := (s.users j).disjSum (t.users j)
  spec := by rintro (i|i) j <;> simp [s.spec,t.spec]
  fwd := by
    rintro (i|i)
    · exact (s.fwd i).trans (Nat.le_add_right _ _)
    · exact (t.fwd i).trans (Nat.le_add_left _ _)
  rev j := by rw [card_disjSum]; exact Nat.add_le_add (s.rev j) (t.rev j)

variable [Fintype Ω] {μ : Law Ω} {cut : Finset J → Cut μ}

lemma Compare.at_most [DecidableEq J] {f : I → Ω → B} {s : Scope I J d} {ν : Law Ω} {c : ℝ}
    (ha : Compare μ ν cut (k*d) c) (hf : Controlled μ cut s f) (S : Finset I) (hS : #S ≤ k)
    (q : Ω → Prop) (hq : ∀ x y, (∀ i ∈ S, f i x = f i y) → (q x ↔ q y)) :
    ν.P q ≤ c * μ.P q := by
  refine ha (S.biUnion s.uses) ?_ q (fun x y ↦ hq _ _ (fun i hi ↦ (hf i _ x y).1 ?_))
  · exact (card_biUnion_le_card_mul _ _ d (fun i _ ↦ s.fwd i)).trans (Nat.mul_le_mul_right d hS)
  · exact fun _ hj ↦ mem_biUnion.mpr ⟨i,hi,hj⟩

end Erdos181.Scope
