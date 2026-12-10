import FormalConjecturesUtil

/-! # Elementary interpolation and incidence graphs -/

namespace Erdos571.PolyHost
open Finset Fintype Function Polynomial

/-- A linear projection of a word onto a point, depending polynomially on its parameter. -/
def project {R : Type*} [CommSemiring R] {d : ℕ} (c : R) (x : Fin d → R) : R :=
  ∑ i, x i * c ^ (i : ℕ)

theorem project_eq_eval {R : Type*} [CommSemiring R] [DecidableEq R] {d : ℕ} (c : R)
    (x : Fin d → R) : project c x = (ofFn d x).eval c := by
  simp [ofFn_eq_sum_monomial, eval_finsetSum, project]

/-- At least one projection from a sufficiently large finite list separates all the points. -/
theorem exists_separating_parameter {D E : ℕ} {K R : Type*} [Fintype K] [Field R]
    (map : K ↪ R) (hK : E * E * D < card K)
    {x : Fin E → Fin D → R} (hx : Injective x) :
    ∃ t : K, Injective (fun i ↦ project (map t) (x i)) := by
  classical
  let P : Fin E × Fin E → R[X] := fun z ↦
    if z.1 = z.2 then 1 else ofFn D (x z.1 - x z.2)
  let Q := ∏ z, P z
  have hP z : P z ≠ 0 := by
    dsimp only [P]; split_ifs with h
    · exact one_ne_zero
    · simpa only [map_ne_zero_iff (ofFn D) (injective_ofFn D), sub_ne_zero] using hx.ne h
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ ↦ hP z
  have hdeg (z) : (P z).natDegree ≤ D := by
    dsimp only [P]; split_ifs
    · simp
    · cases D with
      | zero => simp
      | succ d => exact (ofFn_natDegree_lt (Nat.succ_pos d) _).le
  have degQ : Q.natDegree ≤ E * E * D := calc
    _ ≤ ∑ z, (P z).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _ : Fin E × Fin E, D := sum_le_sum (fun z _ ↦ hdeg z)
    _ = _ := by simp [card_prod]
  have hroot : ∃ t : K, Q.eval (map t) ≠ 0 := by
    by_contra! hn
    have hsub : univ.image map ⊆ Q.roots.toFinset := by
      rintro v hv; obtain ⟨u, _, rfl⟩ := mem_image.mp hv
      exact Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr (hn u))
    have := (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' Q).trans degQ))
    simpa [card_image_of_injective _ map.injective, hK.not_ge] using this
  obtain ⟨t, ht⟩ := hroot
  use t; intro i j hij
  by_contra hne
  apply ht
  change (evalRingHom _ : R[X] →+* R) (∏ z, P z) = 0
  rw [map_prod]; apply Finset.prod_eq_zero (mem_univ (i,j))
  simpa [P, hne, ← project_eq_eval, project, sub_mul, sum_sub_distrib] using
    sub_eq_zero.mpr hij

end Erdos571.PolyHost

namespace Erdos571.PolyHost
open Finset Fintype Function SimpleGraph

/-- Left words are adjacent, for each right prefix, to exactly one right word. -/
def incidence {L H T : Type*} (f : L → H → T) : SimpleGraph (L ⊕ H × T) where
  Adj
  | .inl l, .inr r | .inr r, .inl l => f l r.1 = r.2
  | _, _ => False
  symm.symm := by rintro (x|x) (y|y) h <;> exact h

@[simp] theorem incidence_adj_left_right {L H T : Type*} (f : L → H → T)
    (l : L) (r : H × T) : (incidence f).Adj (.inl l) (.inr r) ↔ f l r.1 = r.2 := Iff.rfl

/-- Each left word and right prefix contributes a distinct edge. -/
def incidenceEdgeEmbedding {L H T : Type*} (f : L → H → T) : L × H ↪ (incidence f).edgeSet where
  toFun := fun (l, r) ↦ ⟨s(.inl l, .inr (r, f l r)), rfl⟩
  inj' := by
    rintro ⟨l,r⟩ ⟨l',r'⟩ h
    have h' := congrArg Subtype.val h
    simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Sum.inl_ne_inr, false_and, or_false] at h'
    exact Prod.ext h'.1 h'.2.1

theorem incidence_card_edges {L H T : Type*} [Fintype L] [Fintype H] [Fintype T]
    (f : L → H → T) [DecidableRel (incidence f).Adj] :
    card L * card H ≤ #(incidence f).edgeFinset := by
  simpa [← card_prod, edgeFinset] using card_le_of_injective _ (incidenceEdgeEmbedding f).injective

/-- Polynomials with easily inverted interpolation blocks. -/
def sample {K R A : Type*} [Fintype K] [CommSemiring R] {E D : ℕ} (h : K → R)
    (c : A → K → Fin E → R) (x : Fin D → R) (i : A) : R :=
  ∑ t, ∑ e, c i t e * project (h t) x ^ (e : ℕ)

theorem project_hom {R S : Type*} [CommSemiring R] [CommSemiring S] {D : ℕ}
    (l : R →+* S) (t : R) (x : Fin D → R) :
    l (project t x) = project (l t) (fun j ↦ l (x j)) := by simp [project]

/-- Cramer's formula in the pivot block selected by a separating parameter. -/
theorem sample_cramer {K R A : Type*} [Fintype K] [DecidableEq K] [Field R] {E D : ℕ}
    (h : K → R) (c : A → K → Fin E → R) {u : Fin E → Fin D → R}
    (t : K) (w : A → Fin E → R)
    (hc : ∀ i e, sample h c (u e) i = w i e) (i : A) :
    let M := Matrix.vandermonde (fun e ↦ project (h t) (u e))
    let rhs : Fin E → R := fun e ↦ w i e -
      ∑ t' ∈ (univ.erase t), ∑ m, c i t' m * project (h t') (u e) ^ (m : ℕ)
    M.cramer rhs = M.det • c i t := by
  classical
  intro M rhs
  have hEq : M.mulVec (c i t) = rhs := by
    funext e
    dsimp only [M, rhs]
    rw [Matrix.mulVec, dotProduct, ← hc i e]
    unfold sample
    rw [← Finset.sum_erase_add _ _ (mem_univ t)]
    simp [Matrix.vandermonde_apply, mul_comm]
  rw [← hEq, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

end Erdos571.PolyHost
namespace Erdos571.PolyHost
open Finset Fintype Function SimpleGraph Asymptotics Filter

/-- Adding isolated vertices does not introduce a graph without isolated vertices. -/
theorem free_map {W V V' : Type*} {H : SimpleGraph W} (hH : ∀ v, ∃ w, H.Adj v w)
    {G : SimpleGraph V} (e : V ↪ V') (h : H.Free G) : H.Free (G.map e) := by
  classical
  rintro ⟨c⟩
  have hc (x : W) : ∃ v, e v = c x := by
    obtain ⟨y, hxy⟩ := hH x
    obtain ⟨v,w,_,hv,_⟩ := (map_adj e G _ _).mp (c.toHom.map_adj hxy)
    exact ⟨v,hv⟩
  choose lift hlift using hc
  apply h
  refine ⟨⟨⟨lift, fun {v w} hvw ↦ ?_⟩, fun {v w} heq ↦ ?_⟩⟩
  · exact (map_adj_apply (f := e)).mp <| by
      rw [hlift, hlift]; exact c.toHom.map_adj hvw
  · apply c.injective
    change c v = c w
    change lift v = lift w at heq
    rw [← hlift, ← hlift, heq]

theorem edges_le_extremal_of_le {W V : Type*} [Fintype V] {H : SimpleGraph W}
    (hH : ∀ v, ∃ w, H.Adj v w) {G : SimpleGraph V} [DecidableRel G.Adj] (h : H.Free G)
    {n : ℕ} (hV : card V ≤ n) : #G.edgeFinset ≤ extremalNumber n H := by
  classical
  let e : V ↪ Fin n := (equivFin V).toEmbedding.trans (Fin.castLEEmb hV)
  simpa [card_edgeFinset_map] using card_edgeFinset_le_extremalNumber (free_map hH e h)

theorem isBigO_of_geom_lower {W : Type*} {H : SimpleGraph W}
    (hH : ∀ v, ∃ w, H.Adj v w) {B : ℕ} (hB : 1 < B) {α : ℝ} (hα : 0 ≤ α)
    {k₀ : ℕ} (hs : ∀ k, k₀ ≤ k → ∃ (m : ℕ) (G : SimpleGraph (Fin m))
      (_ : DecidableRel G.Adj), m ≤ 2 * B ^ k ∧ H.Free G ∧
      ((B ^ k : ℕ) : ℝ) ^ α ≤ (#G.edgeFinset : ℝ)) :
    (fun n : ℕ ↦ (n : ℝ) ^ α) =O[atTop] (fun n ↦ (extremalNumber n H : ℝ)) := by
  refine IsBigO.of_bound ((2 * (B : ℝ)) ^ α) ?_
  filter_upwards [eventually_ge_atTop (2 * B ^ k₀)] with n hn
  let k := Nat.log B (n / 2)
  have hp : B ^ k₀ ≤ n / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by simpa [mul_comm] using hn)
  have hk : k₀ ≤ k := Nat.le_log_of_pow_le hB hp
  have hq : n / 2 ≠ 0 := Nat.ne_of_gt <| (Nat.pow_pos (by omega : 0 < B)).trans_le hp
  have h1 : B ^ k * 2 ≤ n := (Nat.le_div_iff_mul_le (by decide)).mp (Nat.pow_log_le_self _ hq)
  have h2 : n < B ^ (k+1) * 2 := Nat.lt_mul_of_div_lt (Nat.lt_pow_succ_log_self hB _) (by decide)
  obtain ⟨m,G,_,hm,hf,hG⟩ := hs k hk
  have hu : #G.edgeFinset ≤ extremalNumber n H := edges_le_extremal_of_le hH hf <| by simp only [Fintype.card_fin]; omega
  have hr : (n : ℝ) ≤ (2 * (B : ℝ)) * (B ^ k : ℕ) := by
    exact_mod_cast (show n ≤ (2 * B) * B ^ k by simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using h2.le)
  change ‖(n:ℝ)^α‖ ≤ (2*(B:ℝ))^α * ‖(extremalNumber n H:ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    abs_of_nonneg (Nat.cast_nonneg (extremalNumber n H))]
  calc (n : ℝ)^α ≤ ((2*(B:ℝ))*(B ^ k : ℕ))^α := Real.rpow_le_rpow (by positivity) hr hα
    _ = _ := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hG.trans (by exact_mod_cast hu)) (by positivity)

theorem power_isBigO_of_incidence {W : Type*} {H : SimpleGraph W}
    (hH : ∀ v, ∃ w, H.Adj v w) {p : ℕ} [Fact p.Prime] {b a : ℕ} (hb : 0 < b) (hab : a ≤ b)
    {k₀ : ℕ} (hs : ∀ k, k₀ ≤ k → ∃ f : (Fin b → GaloisField p k) →
      (Fin (b-a) → GaloisField p k) → (Fin a → GaloisField p k), H.Free (incidence f)) :
    (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a:ℝ)/b)) =O[atTop] (fun n ↦ (extremalNumber n H : ℝ)) := by
  classical
  have hB : 1 < p ^ b := Nat.one_lt_pow hb.ne' (Fact.out : p.Prime).one_lt
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hα : (0:ℝ) ≤ 2 - (a:ℝ)/b := by
    have : (a:ℝ)/b ≤ 1 := by rw [div_le_one hb']; exact_mod_cast hab
    linarith
  apply isBigO_of_geom_lower hH hB hα (k₀ := max k₀ 1)
  intro k hk
  let K := GaloisField p k
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hK : Fintype.card (GaloisField p k) = p^k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k (by omega)
  obtain ⟨f,hf⟩ := hs k ((le_max_left _ _).trans hk)
  let V := (Fin b → K) ⊕ (Fin (b-a) → K) × (Fin a → K)
  let e := Fintype.equivFin V
  let G : SimpleGraph V := incidence f
  let G' := G.map e.toEmbedding
  have hc : ((p ^ b) ^ k) = (p^k)^b := by rw [← pow_mul, ← pow_mul, mul_comm]
  refine ⟨card V, G', inferInstanceAs (DecidableRel G'.Adj), ?_, ?_, ?_⟩
  · dsimp only [V, K]; simp [hc, hK, ← pow_add, Nat.sub_add_cancel hab, two_mul]
  · exact free_map hH _ hf
  · have hu := incidence_card_edges f
    have hedge : (p ^ k) ^ (2 * b - a) ≤ #G.edgeFinset := by
      convert! hu using 1
      simp only [Fintype.card_fun, Fintype.card_fin, hK, ← pow_add]
      congr 1; omega
    have hcard : #G'.edgeFinset = #G.edgeFinset := by
      convert! card_edgeFinset_map e.toEmbedding G
    rw [hc]
    have hβ : (b:ℝ) * (2 - (a:ℝ) / b) = (2 * b - a : ℕ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_two]; field_simp
    have hrr : ((((p^k)^b : ℕ):ℝ) ^ (2 - (a:ℝ) / b)) = ((p^k)^(2*b-a) : ℕ) := by
      push_cast
      rw [← Real.rpow_natCast ((p:ℝ)^k) b, ← Real.rpow_mul (by positivity), hβ, Real.rpow_natCast]
    rw [hrr]
    exact_mod_cast (show (p^k)^(2*b-a) ≤ #G'.edgeFinset by exact hedge.trans hcard.ge)

end Erdos571.PolyHost
