import Submission.WireRectCap
import Submission.WireRectScale

/-! # Deterministic hereditary record, cut and upper trim

`exists_record_rectangle` is the arbitrary-order witness theorem at the exact
three-halves scale. Only its two constants are uniform; the actual normalized
density `K` may grow. The graph is extremal and all rectangles use the original
adjacency relation. No random edge thinning or bipartiteness assumption is used.
-/

namespace Erdos713.WireRect

open Finset Filter SimpleGraph Asymptotics
open scoped Classical

section Cut
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem card_e_insert_left (P Q : Finset V) {x : V} (hx : x ∉ P) :
    (e G (insert x P) Q).card = (nb G Q x).card + (e G P Q).card := by
  rw [card_e_sum_left, sum_insert hx, ← card_e_sum_left]

private theorem card_e_insert_right (P Q : Finset V) {x : V} (hx : x ∉ Q) :
    (e G P (insert x Q)).card = (nb G P x).card + (e G P Q).card := by
  rw [card_e_sum_right, sum_insert hx, ← card_e_sum_right]

/-- A deterministic cut: add each vertex on the side opposite most of its old neighbors. -/
private theorem cut_finset (S : Finset V) :
    ∃ P Q : Finset V, Disjoint P Q ∧ P ∪ Q = S ∧
      (e G S S).card ≤ 4 * (e G P Q).card := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simp [e]⟩
  | @insert x S hx ih =>
    obtain ⟨P,Q,hdis,hS,hcut⟩ := ih
    have hxp : x ∉ P := fun hp ↦ hx (hS ▸ mem_union_left Q hp)
    have hxq : x ∉ Q := fun hq ↦ hx (hS ▸ mem_union_right P hq)
    have hdeg : (nb G S x).card = (nb G P x).card + (nb G Q x).card := by
      rw [← hS, nb, filter_union, card_union_of_disjoint (disjoint_filter_filter hdis)]
    have hloop : nb G (insert x S) x = nb G S x := by simp [nb, filter_insert]
    have hcnt : (e G (insert x S) (insert x S)).card =
        (e G S S).card + 2 * (nb G S x).card := by
      rw [card_e_insert_left G S _ hx, hloop, card_e_insert_right G S S hx]; omega
    by_cases h : (nb G P x).card ≤ (nb G Q x).card
    · refine ⟨insert x P, Q, by simpa using And.intro hxq hdis, by simp [hS], ?_⟩
      rw [hcnt, card_e_insert_left G P Q hxp]; omega
    · refine ⟨P, insert x Q, by simpa using And.intro hxp hdis, by simp [hS], ?_⟩
      rw [hcnt, card_e_insert_right G P Q hxq]; omega

/-- Disjoint shores in the original graph, retaining at least half its unoriented edges. -/
theorem exists_dense_cut [Fintype V] :
    ∃ P Q : Finset V, Disjoint P Q ∧ P ∪ Q = univ ∧
      G.edgeFinset.card ≤ 2 * (e G P Q).card := by
  classical
  obtain ⟨P,Q,hd,hu,h⟩ := cut_finset G univ
  refine ⟨P,Q,hd,hu,?_⟩
  have hcount : (e G univ univ).card = 2 * G.edgeFinset.card := by
    simpa [e, SimpleGraph.interedges_def] using G.two_mul_card_edgeFinset.symm
  omega

end Cut

section UpperTrim
variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]

theorem IsCapped.swap {R : ℝ} {P Q : Finset V} (h : IsCapped G R P Q) : IsCapped G R Q P := by
  intro A hA B hB
  rw [card_e_swap G A B, max_comm (A.card : ℝ), min_comm (A.card : ℝ)]
  exact h B hB A hA

theorem IsCapped.mono_coeff {R R' : ℝ} {P Q : Finset V} (h : IsCapped G R P Q)
    (hR : 0 ≤ R) (hRR' : R ≤ R') : IsCapped G R' P Q := by
  intro A hA B hB
  apply (h A hA B hB).trans
  gcongr

/-- Markov's bound and the rectangle cap, combined without taking square roots.
Both inequalities keep their content when the exceptional set is empty. -/
private theorem high_arith {a E n d R D : ℝ} (ha : 0 ≤ a) (hE : 0 ≤ E) (hn : 0 ≤ n)
    (hd : 0 < d) (hD : 0 ≤ D) (hm : a * (D*d) ≤ E) (hs : E^2 ≤ R^2 * n * d^2 * a) :
    D^2 * a ≤ R^2 * n ∧ D * E ≤ R^2 * n * d := by
  constructor
  · rcases ha.eq_or_lt with rfl | ha
    · simp [mul_nonneg (sq_nonneg _) hn]
    apply le_of_mul_le_mul_right (a := d^2 * a) _ (by positivity)
    calc
      D^2*a*(d^2*a) = (a*(D*d))^2 := by ring
      _ ≤ E^2 := (sq_le_sq₀ (by positivity) hE).mpr hm
      _ ≤ R^2*n*d^2*a := hs
      _ = _ := by ring
  · rcases hE.eq_or_lt with rfl | hE
    · simp [mul_nonneg (mul_nonneg (sq_nonneg _) hn) hd.le]
    apply le_of_mul_le_mul_right (a := d*E) _ (by positivity)
    calc
      D*E*(d*E) = E^2*(D*d) := by ring
      _ ≤ (R^2*n*d^2*a)*(D*d) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = (R^2*n*d^2)*(a*(D*d)) := by ring
      _ ≤ (R^2*n*d^2)*E := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring

/-- High-degree vertices at threshold `D*d` in a capped rectangle: their number is
at most `R²*n/D²`, and their entire edge cost is at most `R²*n*d/D` (when `D>0`). -/
theorem high_degree_budget {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {P Q A : Finset (Fin n)} {R K d D : ℝ} (hd : d = K * Real.sqrt n) (hd0 : 0 < d)
    (hD : 0 ≤ D) (hcap : IsCapped G (R*K) P Q) (hA : A ⊆ P)
    (hhigh : ∀ x ∈ A, D*d ≤ ((nb G Q x).card : ℝ)) :
    D^2 * A.card ≤ R^2 * n ∧ D * (e G A Q).card ≤ R^2 * n * d := by
  have hm : (A.card : ℝ) * (D*d) ≤ (e G A Q).card := calc
    _ = ∑ _ ∈ A, D*d := by simp
    _ ≤ ∑ x ∈ A, ((nb G Q x).card : ℝ) := sum_le_sum hhigh
    _ = _ := by exact_mod_cast (card_e_sum_left G A Q).symm
  have hdd : d^2 = K^2 * n := by rw [hd, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsize (S : Finset (Fin n)) : (S.card : ℝ) ≤ n := by
    exact_mod_cast (show S.card ≤ n by simpa using S.card_le_univ)
  have hmax := max_le (hsize A) (hsize Q)
  have hmin := min_le_left (A.card : ℝ) (Q.card : ℝ)
  apply high_arith (by positivity) (by positivity) (by positivity) hd0 hD hm
  calc
    _ ≤ _ := hcap A hA Q Subset.rfl
    _ ≤ (R*K)^2 * (n : ℝ)^2 * (A.card : ℝ) := by gcongr
    _ = R^2 * n * d^2 * A.card := by rw [hdd]; ring

private theorem card_e_remove_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (P Q A B : Finset V) :
    (e G P Q).card ≤ (e G A Q).card + (e G P B).card + (e G (P\A) (Q\B)).card := by
  classical
  have hcov : e G P Q ⊆ e G A Q ∪ e G P B ∪ e G (P\A) (Q\B) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,ha⟩ := G.mk_mem_interedges_iff.mp hxy
    by_cases hxA : x ∈ A
    · exact mem_union_left _ (mem_union_left _ (G.mk_mem_interedges_iff.mpr ⟨hxA,hy,ha⟩))
    by_cases hyB : y ∈ B
    · exact mem_union_left _ (mem_union_right _ (G.mk_mem_interedges_iff.mpr ⟨hx,hyB,ha⟩))
    exact mem_union_right _ (G.mk_mem_interedges_iff.mpr
      ⟨mem_sdiff.mpr ⟨hx,hxA⟩, mem_sdiff.mpr ⟨hy,hyB⟩, ha⟩)
  apply (card_le_card hcov).trans
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

/-- Remove both sets of atypical vertices, defined in the *original* rectangle.
The surviving degrees can only decrease and the entire hereditary cap survives. -/
theorem exists_upper_trim {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {P Q : Finset (Fin n)} {R K d : ℝ} (hR : 0 < R) (hd : d = K * Real.sqrt n)
    (hd0 : 0 < d) (hcut : (n : ℝ)*d ≤ 2 * (e G P Q).card) (hcap : IsCapped G (R*K) P Q) :
    ∃ P' ⊆ P, ∃ Q' ⊆ Q, (n : ℝ)*d ≤ 4 * (e G P' Q').card ∧
      (∀ x ∈ P', ((nb G Q' x).card : ℝ) ≤ (8 * R^2)*d) ∧
      (∀ y ∈ Q', ((nb G P' y).card : ℝ) ≤ (8 * R^2)*d) ∧ IsCapped G (R*K) P' Q' := by
  classical
  let D := 8 * R^2
  let bad (S T : Finset (Fin n)) := S.filter (fun x ↦ D*d < ((nb G T x).card : ℝ))
  have hsub (S T) : bad S T ⊆ S := filter_subset ..
  have hcost (S T) (hc : IsCapped G (R*K) S T) :
      8 * ((e G (bad S T) T).card : ℝ) ≤ n*d := by
    have hm := (high_degree_budget G hd hd0 (show 0 ≤ D by dsimp [D]; positivity) hc
      (hsub S T) (fun x hx ↦ (mem_filter.mp hx).2.le)).2
    apply le_of_mul_le_mul_left (a := R^2) _ (by positivity)
    dsimp [D] at hm
    linarith only [hm]
  have hleft := hcost P Q hcap
  have hright := hcost Q P hcap.swap
  rw [card_e_swap G (bad Q P) P] at hright
  have hdegrees (S T : Finset (Fin n)) :
      ∀ x ∈ S \ bad S T, ((nb G (T \ bad T S) x).card : ℝ) ≤ D*d := by
    intro x hx
    obtain ⟨hxS, hxgood⟩ := mem_sdiff.mp hx
    have hu : ¬ D*d < ((nb G T x).card : ℝ) := fun hh ↦ hxgood (mem_filter.mpr ⟨hxS,hh⟩)
    refine le_trans ?_ (le_of_not_gt hu)
    exact_mod_cast card_le_card (filter_subset_filter _ (sdiff_subset : T \ bad T S ⊆ T))
  refine ⟨P \ bad P Q, sdiff_subset, Q \ bad Q P, sdiff_subset, ?_,
    hdegrees P Q, hdegrees Q P, hcap.mono _ sdiff_subset sdiff_subset⟩
  have hcov := card_e_remove_le G P Q (bad P Q) (bad Q P)
  have hcov' : ((e G P Q).card : ℝ) ≤ (e G (bad P Q) Q).card + (e G P (bad Q P)).card +
      (e G (P \ bad P Q) (Q \ bad Q P)).card := by exact_mod_cast hcov
  linarith only [hcov', hcut, hleft, hright]

end UpperTrim

/-- At positive extremal number an optimizer exists even without hypotheses on `L`. -/
private theorem exists_attaining_of_pos {W : Type*} {L : SimpleGraph W} {n : ℕ}
    (hn : 0 < extremalNumber n L) : ∃ G : SimpleGraph (Fin n),
      L.Free G ∧ G.edgeFinset.card = extremalNumber n L := by
  classical
  obtain ⟨G, inst, hf, hgt⟩ := (lt_extremalNumber_iff (V := Fin n) L (extremalNumber n L - 1)).mp
    (by simpa using Nat.sub_one_lt hn.ne')
  have hi : inst = Classical.decRel G.Adj := Subsingleton.elim ..
  subst inst
  have hle : G.edgeFinset.card ≤ extremalNumber n L := by
    simpa using card_edgeFinset_le_extremalNumber hf
  exact ⟨G, hf, le_antisymm hle (by omega)⟩

/-- Failure of the little-o bound yields arbitrarily large, disjoint, degree-trimmed
rectangles with uniformly positive normalized density and hereditary squared cap.
The last three clauses identify the optimizer, its exact density, and its finite record. -/
theorem exists_record_rectangle {W : Type*} (L : SimpleGraph W)
    (h : ¬ ((fun n : ℕ ↦ (extremalNumber n L : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (3/2 : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
      ∃ (G : SimpleGraph (Fin n)) (P Q : Finset (Fin n)) (K d : ℝ),
        L.Free G ∧ Disjoint P Q ∧ c ≤ K ∧ d = K * Real.sqrt n ∧
        (n : ℝ)*d/C ≤ (e G P Q).card ∧
        (∀ x ∈ P, ((nb G Q x).card : ℝ) ≤ C*d) ∧
        (∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ C*d) ∧ IsCapped G (C*K) P Q ∧
        G.edgeFinset.card = extremalNumber n L ∧ (extremalNumber n L : ℝ) = n*d ∧
        ∀ m ≤ n, (extremalNumber m L : ℝ) ≤ C*K*(m : ℝ)*Real.sqrt m := by
  classical
  obtain ⟨c,hc,B,hB,hrec⟩ := exists_hereditary_record L h
  let R := 8*B
  let C := 8*R^2
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hC4 : 4 ≤ C := by dsimp [C]; nlinarith [sq_nonneg (R-1)]
  have hRC : R ≤ C := by dsimp [C]; nlinarith [sq_nonneg (R-1)]
  have hBC : B ≤ C := le_trans (show B ≤ R by dsimp [R]; linarith) hRC
  have hC : 0 < C := by linarith
  refine ⟨c,hc,C,hC,fun N ↦ ?_⟩
  obtain ⟨n,hn,hn0,K,hK,hex,hprefix⟩ := hrec N
  let d := K * Real.sqrt n
  have hK0 : 0 < K := hc.trans_le hK
  have hd : 0 < d := by dsimp [d]; positivity
  have hex' : (extremalNumber n L : ℝ) = n*d := by rw [hex]; dsimp [d]; ring
  have hexpos : 0 < (extremalNumber n L : ℝ) := by rw [hex']; positivity
  obtain ⟨G,hf,hG⟩ := exists_attaining_of_pos (Nat.cast_pos.mp hexpos)
  obtain ⟨S,T,hST,_,hcut⟩ := exists_dense_cut G
  have hcut' : (n : ℝ)*d ≤ 2 * (e G S T).card := by rw [← hex', ← hG]; exact_mod_cast hcut
  have hcap : IsCapped G (R*K) S T := by
    simpa only [R, mul_assoc] using isCapped_of_hereditary G hf
      (mul_nonneg (by linarith : 0 ≤ B) hK0.le) hprefix S T
  obtain ⟨P,hP,Q,hQ,he,hl,hr,hcap'⟩ := exists_upper_trim G
    (by linarith : 0 < R) (rfl : d = K * Real.sqrt n) hd hcut' hcap
  refine ⟨n,hn,hn0,G,P,Q,K,d,hf,hST.mono hP hQ,hK,rfl,?_,hl,hr,
    hcap'.mono_coeff (by positivity) (mul_le_mul_of_nonneg_right hRC hK0.le),hG,hex',?_⟩
  · apply (div_le_iff₀ hC).mpr
    exact he.trans (by rw [mul_comm ((e G P Q).card : ℝ)]; gcongr)
  · intro m hm
    exact (hprefix m hm).trans (by gcongr)

end Erdos713.WireRect
