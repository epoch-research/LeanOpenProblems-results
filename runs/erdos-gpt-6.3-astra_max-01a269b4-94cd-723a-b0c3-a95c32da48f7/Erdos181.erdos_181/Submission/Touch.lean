import Submission.Avoid
import Submission.Moment

/-!
# Local observables of product distributions

We use finite support relations with both degrees bounded. These compose,
and the same relations can be used for events and for arbitrary observables
whose probabilities have to be controlled after avoiding the events.
-/

noncomputable section
namespace Erdos181
open Law Finset

variable {I J K Ω B : Type}

structure Scope (I J : Type) (d : ℕ) where
  uses : I → Finset J
  users : J → Finset I
  spec : ∀ i j, j ∈ uses i ↔ i ∈ users j
  fwd : ∀ i, #(uses i) ≤ d
  rev : ∀ j, #(users j) ≤ d

namespace Scope
variable {d e : ℕ}

def id (I : Type) : Scope I I 1 where
  uses i := {i}
  users i := {i}
  spec := by simp [eq_comm]
  fwd := by simp
  rev := by simp

def flip (s : Scope I J d) : Scope J I d where
  uses := s.users
  users := s.uses
  spec j i := (s.spec i j).symm
  fwd := s.rev
  rev := s.fwd

def comp [DecidableEq I] [DecidableEq K] (s : Scope I J d) (t : Scope J K e) :
    Scope I K (d*e) where
  uses i := (s.uses i).biUnion t.uses
  users k := (t.users k).biUnion s.users
  spec := by
    intro i k
    simp only [mem_biUnion, s.spec i, t.spec]
    exact exists_congr (fun _ ↦ and_comm)
  fwd i := (card_biUnion_le_card_mul _ _ e (fun j _ ↦ t.fwd j)).trans
    (Nat.mul_le_mul_right e (s.fwd i))
  rev k := (card_biUnion_le_card_mul _ _ d (fun j _ ↦ s.rev j)).trans
    ((Nat.mul_le_mul_right d (t.rev k)).trans_eq (mul_comm ..))

def union [DecidableEq I] [DecidableEq J] (s : Scope I J d) (t : Scope I J e) :
    Scope I J (d+e) where
  uses i := s.uses i ∪ t.uses i
  users j := s.users j ∪ t.users j
  spec := by simp [s.spec,t.spec]
  fwd i := (card_union_le ..).trans (Nat.add_le_add (s.fwd _) (t.fwd _))
  rev j := (card_union_le ..).trans (Nat.add_le_add (s.rev _) (t.rev _))

/-- A coordinate exchange witness of independence. -/
def Controlled [Fintype Ω] (μ : Law Ω) (cut : Finset J → Cut μ)
    (s : Scope I J d) (f : I → Ω → B) :=
  ∀ i a x y, (s.uses i ⊆ a → f i ((cut a).take x y) = f i x) ∧
    (Disjoint (s.uses i) a → f i ((cut a).take x y) = f i y)

variable [Fintype Ω] {μ : Law Ω} {cut : Finset J → Cut μ}

lemma Controlled.comp [DecidableEq I] [DecidableEq J] {s : Scope K J d} {f : K → Ω → B}
    (h : Controlled μ cut s f) (t : Scope I K e)
    {A : Type} {g : I → Ω → A}
    (hg : ∀ i x y, (∀ k ∈ t.uses i, f k x = f k y) → g i x = g i y) :
    Controlled μ cut (t.comp s) g := by
  intro i a x y
  constructor
  · intro ha
    refine hg _ _ _ fun k hk ↦ (h k a x y).1 ?_
    exact fun j hj ↦ ha (mem_biUnion.mpr ⟨_,hk,hj⟩)
  · intro ha
    refine hg _ _ _ fun k hk ↦ (h k a x y).2 ?_
    exact Disjoint.mono_left (fun j hj ↦ mem_biUnion.mpr ⟨_,hk,hj⟩) ha

/-- A probability upper bound remains valid up to a small factor under
the conditioning, for any event with a sufficiently small support. -/
def Compare (μ ν : Law Ω) (cut : Finset J → Cut μ) (D : ℕ) (c : ℝ) : Prop :=
  ∀ (a : Finset J), #a ≤ D → ∀ q : Ω → Prop,
    (∀ x y, q ((cut a).take x y) ↔ q x) → ν.P q ≤ c * μ.P q

lemma restricted_prob (μ : Law Ω) (p q : Ω → Prop) (_hp : 0 < μ.P p) :
    μ.P p * (μ.restrict p).P q = μ.P (fun w ↦ q w ∧ p w) := by
  unfold P E
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  change μ.P p * ((μ.restrict p).mass w * ind (q w)) = μ.mass w * ind (q w ∧ p w)
  rw [← mul_assoc, restrict_mul, ind_mul, mul_assoc, mul_comm (ind (p w))]

theorem condition [DecidableEq I] [Fintype I] [DecidableEq J] (μ : Law Ω)
    (cut : Finset J → Cut μ) (s : Scope I J d) (b : I → Ω → Prop)
    (h : Controlled μ cut s b) {D : ℕ} {ε c : ℝ}
    (hb : ∀ i, μ.P (b i) ≤ ε) (he : 0 ≤ ε)
    (h₁ : (1 + (d:ℝ) * d) * ε ≤ 1/4)
    (hc : 0 ≤ c) (h₂ : 1 ≤ c * (1 - 2 * (D:ℝ) * d * ε)) :
    ∃ ν : Law Ω, (∀ x, 0 < ν.mass x → 0 < μ.mass x ∧ ∀ i, ¬b i x) ∧ Compare μ ν cut D c := by
  let dep (a : Finset J) := a.biUnion s.users
  let t i := insert i (dep (s.uses i))
  have hdep (a : Finset J) : #(dep a) ≤ #a * d :=
    card_biUnion_le_card_mul _ _ _ (fun j _ ↦ s.rev j)
  have ht i : (∑ _ ∈ t i, ε) ≤ 1 / 4 := by
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (show (#(t i):ℝ) ≤ 1 + (d:ℝ)*d from ?_) he).trans h₁
    exact_mod_cast (card_insert_le i _).trans
      ((Nat.add_le_add_right ((hdep _).trans (Nat.mul_le_mul_right d (s.fwd i))) _).trans_eq
      (Nat.add_comm _ _))
  have hv (a : Finset J) (v : Finset I) (hh : ∀ i ∈ v, i ∉ dep a) (x y : Ω) :
      Avoid b v ((cut a).take x y) ↔ Avoid b v y := by
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [(h i a x y).2]
    exact disjoint_left.mpr fun j hj ha ↦ hh i hi (mem_biUnion.mpr ⟨j,ha,(s.spec _ _).mp hj⟩)
  have hr := local_rates μ b (fun _ ↦ ε) t hb (fun _ ↦ mem_insert_self ..) ht
    (fun i v h' ↦ le_of_eq <| (cut (s.uses i)).prob_independent
      (fun x y ↦ iff_of_eq ((h i _ x y).1 (Subset.refl _)))
      (hv _ _ fun j hj hmem ↦ h' j hj (mem_insert_of_mem hmem)))
  have hp := hr.1 univ
  refine ⟨μ.restrict (Avoid b univ), ?_, ?_⟩
  · intro x hx
    have hx' := mul_pos hp hx
    rw [restrict_mul] at hx'
    by_cases he' : Avoid b univ x
    · rw [ind_of_true he', mul_one] at hx'
      exact ⟨hx',fun i ↦ he' i (mem_univ _)⟩
    · simp [he'] at hx'
  · intro a ha q hq
    let v := univ \ dep a
    have hk : μ.P (Avoid b v) ≤ c * μ.P (Avoid b univ) := by
      have hu : μ.P (Avoid b v) ≤ μ.P (Avoid b univ) +
          ∑ i ∈ dep a, μ.P (fun w ↦ b i w ∧ Avoid b v w) := by
        refine le_trans ?_ ((P_or μ (Avoid b univ) (fun w ↦ ∃ i ∈ dep a, b i w ∧ Avoid b v w)).trans
          (add_le_add le_rfl (P_exists μ (dep a) (fun i w ↦ b i w ∧ Avoid b v w))))
        apply P_mono
        intro w hw
        by_cases hh : Avoid b univ w
        · exact Or.inl hh
        right
        unfold Avoid at hh
        push Not at hh
        obtain ⟨i,hi,he⟩ := hh
        exact ⟨i,by_contra fun h ↦ hw i (mem_sdiff.mpr ⟨hi,h⟩) he,he,hw⟩
      have hj := (sum_le_sum (s := dep a) (fun i hi ↦ hr.2 v i (fun h ↦ (mem_sdiff.mp h).2 hi)))
      rw [sum_const,nsmul_eq_mul] at hj
      have hl : (#(dep a) : ℝ) ≤ (D:ℝ)*d := by
        exact_mod_cast (hdep _).trans (Nat.mul_le_mul_right d ha)
      have hm : (1-2*(D:ℝ)*d*ε) * μ.P (Avoid b v) ≤ μ.P (Avoid b univ) := by
        nlinarith [mul_le_mul_of_nonneg_right hl (mul_nonneg
          (by positivity : 0 ≤ 2*ε) (μ.P_nonneg (Avoid b v)))]
      calc
        _ ≤ (c * (1-2*(D:ℝ)*d*ε)) * μ.P (Avoid b v) :=
          le_mul_of_one_le_left (μ.P_nonneg _) h₂
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm hc
    apply le_of_mul_le_mul_left _ hp
    rw [restricted_prob _ _ _ hp]
    calc
      _ ≤ μ.P (fun x ↦ q x ∧ Avoid b v x) :=
        P_mono fun _ hx ↦ ⟨hx.1, avoid_mono (subset_univ _) hx.2⟩
      _ = μ.P q * μ.P (Avoid b v) := (cut a).prob_independent hq
        (hv _ _ (fun _ hi ↦ (mem_sdiff.mp hi).2))
      _ ≤ _ := (mul_le_mul_of_nonneg_left hk (μ.P_nonneg _)).trans_eq (by ring)

end Scope
end Erdos181
