import Submission.Book713.FriendCount
import Submission.Book713.UnfitCount

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Finite estimates for graphs without a square book

* `card_friends_le`, `two_mul_sum_group_le`, `sum_group_le_nine`: raw estimates
  on directed edges.
* `card_unfit_le`: a count of the physical ordered wedges from `Basic`.
* `sum_sq_degree_le`: a finite second moment estimate, with the exceptional
  term linear in the number of darts.
* `exists_dartCount_bound`: the rough `O_K(n √n)` bound, for all finite graphs.
-/
namespace Book713
open Finset SimpleGraph
open scoped Classical
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Forbidding a smaller book forbids any larger one, including when the
smaller book has no pages. -/
lemma BookFree.mono {k r : ℕ} (hG : BookFree G k) (h : k ≤ r) : BookFree G r := by
  rintro x y ⟨hxy,f,hv,hp⟩
  let e := (Fin.castLEEmb h).prodMap (Function.Embedding.refl Bool)
  exact hG x y ⟨hxy,e.trans f,fun i => hv (e i),fun i => hp (Fin.castLE h i)⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Same triple count as `card_triples_by_prefix`, now by the ordered pair
of endpoints. In particular this is not a count up to exchange of endpoints. -/
lemma card_triples_by_endpoints (w : Finset (V × V × V)) :
    w.card = ∑ p, ∑ q, (univ.filter (fun y : V => (y,p,q) ∈ w)).card := by
  rw [card_triples_by_prefix]
  simp_rw [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The diagonal two-walks account for exactly one term per dart. -/
lemma card_wedges_add_dartCount : (wedges G).card + dartCount G = ∑ y, G.degree y ^ 2 := by
  rw [card_triples_by_dart G _ (fun y p q h => ((mem_wedges G).mp h).1), dartCount, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have hf (p) (hp : p ∈ G.neighborFinset y) : univ.filter (fun q : V => (y,p,q) ∈ wedges G) =
      (G.neighborFinset y).erase p := by
    ext q
    simp [(G.mem_neighborFinset ..).mp hp, and_comm, ne_comm]
  have hcount : (∑ p ∈ G.neighborFinset y, (univ.filter (fun q : V => (y,p,q) ∈ wedges G)).card) =
      G.degree y * (G.degree y - 1) := calc
    _ = ∑ _p ∈ G.neighborFinset y, (G.degree y - 1) := sum_congr rfl fun p hp => by
      rw [hf p hp, card_erase_of_mem hp, G.card_neighborFinset_eq_degree]
    _ = _ := by simp
  rw [hcount]
  by_cases h : G.degree y = 0
  · simp [h]
  · calc
      _ = G.degree y * (G.degree y - 1 + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega)]; ring

/-- A physical endpoint pair is charged at most `k+1` times by fit wedges. -/
lemma card_fit_wedges_le {k J : ℕ} (hG : BookFree G (k+1)) (hJ : 10*(k+1) ≤ J) :
    (wedges G \ unfit G J).card ≤ (k+1)*(Fintype.card V)^2 := by
  let w := wedges G \ unfit G J
  let c (p q : V) := univ.filter (fun y : V => (y,p,q) ∈ w)
  have hcard (p q : V) : (c p q).card ≤ k+1 := by
    rcases (c p q).eq_empty_or_nonempty with he | ⟨y,hy⟩
    · simp [he]
    have hw := mem_sdiff.mp (mem_filter.mp hy).2
    have hsub : cn G p q ⊆ group G J y p := by
      by_contra h
      exact hw.2 ((mem_unfit G).mpr ⟨hw.1,Or.inl h⟩)
    have hin : c p q ⊆ cn G p q := by
      intro z hz
      obtain ⟨hzp,hzq,_⟩ := (mem_wedges G).mp (mem_sdiff.mp (mem_filter.mp hz).2).1
      exact (mem_cn G).mpr ⟨hzp.symm,hzq.symm⟩
    calc
      _ ≤ (cn G p q).card := card_le_card hin
      _ ≤ (group G J y p).card := card_le_card hsub
      _ ≤ _ := by rw [card_group]; exact Nat.add_le_add_right (card_friends_le hG hJ ((mem_wedges G).mp hw.1).1) 1
  calc
    _ = ∑ p, ∑ q, (c p q).card := card_triples_by_endpoints w
    _ ≤ ∑ _p : V, ∑ _q : V, (k+1) := sum_le_sum fun p _ => sum_le_sum fun q _ => hcard p q
    _ = _ := by simp; ring

/-- Finite second moment estimate: all but the exceptional wedges cost at
most `k+1` per ordered endpoint pair. -/
theorem sum_sq_degree_le {k J : ℕ} (hG : BookFree G (k+1)) (hJ : 10*(k+1) ≤ J) :
    (∑ y, G.degree y ^ 2) ≤ (k+1)*(Fintype.card V)^2 + (2*k*(J+1)+1)*dartCount G := by
  have hsub : unfit G J ⊆ wedges G := filter_subset ..
  rw [← card_wedges_add_dartCount, ← card_sdiff_add_card_eq_card hsub]
  calc
    _ ≤ ((k+1)*(Fintype.card V)^2 + 2*k*(J+1)*dartCount G) + dartCount G :=
      Nat.add_le_add_right (Nat.add_le_add (card_fit_wedges_le G hG hJ) (card_unfit_le G hG)) _
    _ = _ := by ring

omit [DecidableEq V] in
lemma dartCount_le_card_sq : dartCount G ≤ (Fintype.card V)^2 := calc
  _ ≤ ∑ _x : V, Fintype.card V := sum_le_sum fun x _ => by
    rw [← G.card_neighborFinset_eq_degree]; exact card_le_univ _
  _ = _ := by simp [sq]

/-- Squared coefficient for the rough bound at the fixed cutoff `10*(k+1)`. -/
def roughCoeffSq (k : ℕ) : ℕ := k+1 + (2*k*(10*(k+1)+1)+1)

/-- Integer-only Cauchy bound, with no assumption on the number of vertices or darts. -/
theorem dartCount_sq_le {k : ℕ} (hG : BookFree G (k+1)) :
    (dartCount G)^2 ≤ roughCoeffSq k * (Fintype.card V)^3 := by
  let n := Fintype.card V
  let J := 10*(k+1)
  have hm : (∑ y, G.degree y ^ 2) ≤ roughCoeffSq k * n^2 := calc
    _ ≤ (k+1)*n^2 + (2*k*(J+1)+1)*dartCount G := sum_sq_degree_le G hG le_rfl
    _ ≤ (k+1)*n^2 + (2*k*(J+1)+1)*n^2 := Nat.add_le_add_left (Nat.mul_le_mul_left _ (dartCount_le_card_sq G)) _
    _ = _ := by rw [← add_mul]; rfl
  calc
    _ ≤ n * ∑ y, G.degree y ^ 2 := by
      simpa [n, dartCount] using sum_mul_sq_le_sq_mul_sq univ (fun _ : V => 1) (fun y => G.degree y)
    _ ≤ n * (roughCoeffSq k * n^2) := Nat.mul_le_mul_left _ hm
    _ = _ := by dsimp [n]; ring

/-- The rough density bound with an explicit coefficient. -/
theorem dartCount_le_rough {k : ℕ} (hG : BookFree G (k+1)) : (dartCount G : ℝ) ≤
    Real.sqrt (roughCoeffSq k : ℝ) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ ≤ (roughCoeffSq k : ℝ) * (Fintype.card V : ℝ)^3 := by exact_mod_cast dartCount_sq_le G hG
    _ = _ := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      ring

/-- Uniform over finite ordinary graphs, including the zero-page case. -/
theorem exists_dartCount_bound (K : ℕ) : ∃ C : ℝ,
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      BookFree G K → (dartCount G : ℝ) ≤ C*(Fintype.card V : ℝ)*Real.sqrt (Fintype.card V : ℝ) := by
  refine ⟨Real.sqrt (roughCoeffSq K : ℝ), ?_⟩
  intro V _ G _ hG
  classical
  exact dartCount_le_rough G (BookFree.mono G hG (Nat.le_succ K))

end Book713
