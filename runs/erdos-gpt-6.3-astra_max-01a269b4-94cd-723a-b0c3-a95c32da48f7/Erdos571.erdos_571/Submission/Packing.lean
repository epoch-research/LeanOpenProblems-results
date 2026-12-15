import Submission.Light
import Submission.WalkCount

/-!
# Packing anchored paths

A bundle is a collection of paths
`a - x - ... - y - b`
with `k` steps between `x` and `y`. Vertices used in different positions are
distinct; each pair `x,y` occurs at most once; the vertices strictly between
`x` and `y` are private to that path.
-/
namespace Erdos571
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type}

structure Bundle (G : SimpleGraph V) (k : ℕ) (a b : V) (s : Finset (ℕ → V)) : Prop where
  line : ∀ p ∈ s, Line G (k+2) p
  first : ∀ p ∈ s, p 0 = a
  last : ∀ p ∈ s, p (k+2) = b
  separate : ∀ p ∈ s, ∀ q ∈ s, ∀ i j, i ≤ k+2 → j ≤ k+2 → p i = q j → i = j
  unique : ∀ p ∈ s, ∀ q ∈ s, p 1 = q 1 → p (k+1) = q (k+1) → p = q
  privateV : ∀ p ∈ s, ∀ q ∈ s, ∀ i, 2 ≤ i → i ≤ k → p i = q i → p = q

namespace Pack

/-- Make all the keys injective, losing at most a constant for each key. -/
lemma select {A B : Type} [DecidableEq B] (s : Finset A) (n m : ℕ) (key : ℕ → A → B)
    (h : ∀ i < n, ∀ b, #(s.filter (fun p => key i p = b)) ≤ m) :
    ∃ t ⊆ s, #s ≤ m^n * #t ∧ ∀ i < n, Set.InjOn (key i) ↑t := by
  induction n with
  | zero => exact ⟨s,Subset.rfl,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,hc,hi⟩ := ih (fun i h' => h i (by omega))
    obtain ⟨t,ht,hit,hct⟩ := representatives u (key n)
    refine ⟨t,ht.trans hu,?_,?_⟩
    · have hh := card_le_mul_card_image (f := key n) u m (by
        intro b _
        exact (card_le_card (filter_subset_filter _ hu)).trans (h n (by omega) b))
      rw [pow_succ,mul_assoc,hct]
      exact hc.trans (Nat.mul_le_mul_left _ hh)
    · intro i hil
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hil) with rfl|h'
      · exact hit
      exact (hi i h').mono ht

def key (k i : ℕ) (p : ℕ → V) : V × V :=
  (p (i+1), if i = 0 then p (k+1) else p (i+1))

variable {s : Finset (ℕ → V)} {k N : ℕ} {a b : V}

/-- The fiber of the 0th key is a single window with known endpoints.
For the other keys, split the walk into two windows, both of length at most `k`. -/
lemma key_bound (hd : Dist s 0 (k+2)) (hf : ∀ p ∈ s, p 0 = a)
    (hl : ∀ p ∈ s, p (k+2) = b) (hs : Safe.Bounded s (k+2) k N) (i : ℕ) (hi : i < k)
    (z : V × V) : #(s.filter (fun p => key k i p = z)) ≤ N + N*N := by
  let t := s.filter (fun p => key k i p = z)
  have ht : t ⊆ s := filter_subset _ _
  have hh (p : ℕ → V) (hp : p ∈ t) : p (i+1) = z.1 :=
    congrArg Prod.fst (mem_filter.mp hp).2
  by_cases h : i = 0
  · subst i
    have he (p : ℕ → V) (hp : p ∈ t) : p (k+1) = z.2 :=
      congrArg Prod.snd (mem_filter.mp hp).2
    refine le_trans (hs t ht 1 (k+1) (by omega) (by omega) (by omega) ?_ _ _ hh he)
      (Nat.le_add_right ..)
    intro p hp q hq e
    apply hd p (ht hp) q (ht hq)
    intro j _ hj
    by_cases jz : j = 0
    · subst j; exact (hf p (ht hp)).trans (hf q (ht hq)).symm
    by_cases jl : j = k+2
    · subst j; exact (hl p (ht hp)).trans (hl q (ht hq)).symm
    exact e j (by omega) (by omega)
  refine le_trans ((hd.subset ht).split (a := i+1) ?_ ?_) (Nat.le_add_left (N*N) N)
  · intro u hu du
    exact hs _ (hu.trans ht) 0 (i+1) (by omega) (by omega) (by omega) du a z.1
      (fun p hp => hf _ (ht (hu hp))) (fun p hp => hh _ (hu hp))
  · intro u hu du
    exact hs _ (hu.trans ht) (i+1) (k+2) (by omega) le_rfl (by omega) du z.1 b
      (fun p hp => hh _ (hu hp)) (fun p hp => hl _ (ht (hu hp)))

variable [Fintype V]

theorem extract {G : SimpleGraph V} (hk : 0 < k) (hn : 0 < Fintype.card V)
    (hd : Dist s 0 (k+2)) (hl : ∀ p ∈ s, Line G (k+2) p)
    (hs : Safe.Bounded s (k+2) k N) :
    ∃ a b : V, ∃ u, Bundle G k a b u ∧
      #s ≤ (k+3)^(k+3) * ((Fintype.card V * Fintype.card V) * ((N + N*N)^k * #u)) := by
  obtain ⟨c,t,ht,hct,hc⟩ := color_rows s (k+3) (by omega)
    (fun p : ℕ → V => fun i => p i.val) (by
      intro p hp i j e
      exact Fin.ext ((hl p hp).inj _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) e))
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨⟨a,b⟩,_,hfix⟩ := large_fiber (s := t) (t := univ)
    (fun p => (p 0,p (k+2))) (fun _ _ => mem_univ _) univ_nonempty
  let w := t.filter fun p => (p 0,p (k+2)) = (a,b)
  have hw : w ⊆ t := filter_subset _ _
  have hws := hw.trans ht
  have hw0 (p) (hp : p ∈ w) : p 0 = a := (Prod.mk.inj (mem_filter.mp hp).2).1
  have hwL (p) (hp : p ∈ w) : p (k+2) = b := (Prod.mk.inj (mem_filter.mp hp).2).2
  have bw : Safe.Bounded w (k+2) k N := fun v hv => hs v (hv.trans hws)
  obtain ⟨u,hu,hcu,hi⟩ := select w k (N + N*N) (key k)
    (key_bound (hd.subset hws) hw0 hwL bw)
  refine ⟨a,b,u,⟨fun p hp => hl _ (hws (hu hp)), fun p hp => hw0 p (hu hp),
    fun p hp => hwL p (hu hp), ?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq i j hil hjl e
    have e1 : c (p i) = (⟨i,by omega⟩ : Fin (k+3)) := hc p (hw (hu hp)) ⟨i,by omega⟩
    have e2 : c (q j) = (⟨j,by omega⟩ : Fin (k+3)) := hc q (hw (hu hq)) ⟨j,by omega⟩
    exact congrArg Fin.val (e1.symm.trans ((congrArg c e).trans e2))
  · intro p hp q hq e f
    exact hi 0 hk hp hq (by simp [key,e,f])
  · intro p hp q hq i il ir e
    exact hi (i-1) (by omega) hp hq (by simp [key, show i-1 ≠ 0 by omega,
      show i-1+1=i by omega,e])
  · rw [card_univ,Fintype.card_prod] at hfix
    exact hct.trans (Nat.mul_le_mul_left _ (hfix.trans (Nat.mul_le_mul_left _ hcu)))

end Pack

/-- Either a rich grid already exists or two distinct anchors support
at least `D^(k+2)/(A*n)` paths as a bundle. -/
theorem pack_paths (Z k h M : ℕ) (hk : 1 ≤ k) (hM : 0 < M) :
    ∃ A D₀ : ℕ, 0 < A ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (D : ℕ),
      0 < Fintype.card V → D₀ ≤ D → (∀ x, #(ng G x) ≤ D) →
      Fintype.card V * D ≤ M * ec G → ¬ HasGrid G Z k h →
      ∃ a b : V, ∃ s, Bundle G k a b s ∧ D^(k+2) ≤ A * Fintype.card V * #s := by
  obtain ⟨m,hm,H⟩ := many_walks (k+2) M (by omega) hM
  obtain ⟨q,C,B,D₀,hc⟩ := Safe.choose_policy Z k h m hk hm
  let N := Safe.mult Z k C B k
  have hN : 0 < N := Safe.mult_pos k
  let A := m*(k+3)^(k+3)*(N+N*N)^k
  refine ⟨A,D₀,by unfold A; positivity,?_⟩
  intro V _ G D hn hd hD he hg
  obtain ⟨caps,mild⟩ := hc G D hd hD hg
  obtain ⟨s,hs,ds,cs⟩ := H G D _ hD he mild
  have hb := Safe.bounded hk caps hs k le_rfl
  obtain ⟨a,b,u,bu,cu⟩ := Pack.extract hk hn ds (fun p hp => (hs p hp).toLine) hb
  refine ⟨a,b,u,bu,Nat.le_of_mul_le_mul_left ?_ hn⟩
  refine (cs.trans (Nat.mul_le_mul_left m cu)).trans_eq ?_
  unfold A N
  ring

end
end Erdos571
