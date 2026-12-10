import Submission.FiniteCurveCover

/-!
# Bounded-height mobile compatible edges force an ordinary supported role

This is a finite statement on arbitrary endpoint lists in a fixed function field and two
fixed field snapshots. Its witnesses retain a positive fraction of the *genuine* edge
family (not merely vertices of the extracted rectangle).
-/

namespace Erdos104.SlowEdgeWitness

open Finset MvPolynomial FFEndpoint FiniteCurveCover

noncomputable section

universe u v ua ub
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {m : ℕ}

local notation "VP" => Fin (4+m)
local notation "BV" => VP ⊕ VP

/-- Reindex the finite cover to arbitrary labels without assuming an inhabited ambient type. -/
theorem degree_for_finite (P Q : MvPolynomial BV k) :
    ∃ D : ℕ, ∀ {I : Type v} [Finite I] (x y : VP → I → k),
      (∀ i j, readPair x y i j (P^2-discAt m 0 1 * discAt m 2 3 * Q^2) = 0) →
      (∀ i, readPair x y i i Q ≠ 0) →
      (∀ i, readPair x y i i (distancePoly m 0 1 - distancePoly m 2 3) ≠ 0) →
      ∃ f : Fin 4 → MvPolynomial (Fin 2) k, (∀ a, f a ≠ 0 ∧ (f a).totalDegree ≤ D) ∧
        ∀ i, ∃ a, eval (fun j => planes x y a j i) (f a) = 0 := by
  classical
  obtain ⟨D,hD⟩ := exists_degree P Q
  refine ⟨D,?_⟩; intro I hI x y hR hQ hmob
  let := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let z (i : VP) := (x i) ∘ e.symm
  let w (i : VP) := (y i) ∘ e.symm
  obtain ⟨f,hf,hf'⟩ := hD _ z w (fun i j => hR _ _) (fun i => hQ _) (fun i => hmob _)
  refine ⟨f,hf,fun i => ?_⟩
  obtain ⟨a,ha⟩ := hf' (e i)
  refine ⟨a,?_⟩
  suffices ht : (fun j => planes z w a j (e i)) = (fun j => planes x y a j i) by rwa [← ht]
  funext j; fin_cases a <;> fin_cases j <;> simp [planes,z,w]

/-- One member of a finite cover carries a reciprocal fraction of the marked set. -/
lemma many_in_one {E A : Type*} [Fintype A] [Nonempty A] {C : A → E → Prop}
    [∀ a, DecidablePred (C a)] (G : Finset E) (h : ∀ e ∈ G, ∃ a, C a e) :
    ∃ a : A, G.card ≤ Fintype.card A * (G.filter (C a)).card := by
  classical
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a => (G.filter (C a)).card) univ_nonempty
  refine ⟨a,?_⟩
  have hs : G ⊆ univ.biUnion fun a => G.filter (C a) := by
    intro e he
    obtain ⟨a,ha⟩ := h e he
    exact mem_biUnion.mpr ⟨a,mem_univ a,mem_filter.mpr ⟨he,ha⟩⟩
  simpa only [card_univ] using (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ ha)

variable {A : Type ua} {B : Type ub} [DecidableEq k] [DecidableEq A] [DecidableEq B]

/-- Single-role, single-time projection of a marked pair. -/
def viewCode (x : A → VP → k) (y : B → VP → k) (a : Fin 4) (e : A × B) : Fin 2 → k :=
  fun j => planes (fun l (_ : Unit) => x e.1 l) (fun l _ => y e.2 l) a j ()

/-- Combinatorial endpoint of polynomial extraction. `r` and `D` are fixed by the template;
all starred hypotheses refer only to the designated edges of `G`. -/
theorem template_witness (P Q : MvPolynomial BV k) :
    ∃ D r : ℕ, ∀ (S : Finset A) (T : Finset B) (G : Finset (A × B)) (x : A → VP → k) (y : B → VP → k),
      G ⊆ S ×ˢ T →
      (∀ e ∈ G, let ev := eval (Sum.elim (x e.1) (y e.2)); ev (P^2-discAt m 0 1*discAt m 2 3*Q^2) = 0
        ∧ ev Q ≠ 0 ∧ ev (distancePoly m 0 1-distancePoly m 2 3) ≠ 0) →
      ∃ a : Fin 4, ∃ f : MvPolynomial (Fin 2) k, f ≠ 0 ∧ f.totalDegree ≤ D ∧
        G.card^(r+1) ≤ (r+1) * (S.card*T.card)^r *
          (4 * (G.filter fun e => eval (viewCode x y a e) f = 0).card) := by
  classical
  let R := P^2-discAt m 0 1*discAt m 2 3*Q^2
  let r := R.support.card
  obtain ⟨D,hD⟩ := degree_for_finite.{u,max ua ub} P Q
  refine ⟨D,r,?_⟩
  intro S T G x y within hG
  obtain ⟨U,_,V,_,hUV,hmass⟩ := SpanZeroRectangle.exists_poly_rectangle R x y S T G within
    (r := r) le_rfl (fun e he => (hG e he).1)
  let G' := G ∩ (U ×ˢ V)
  have left (e : G') : e.val.1 ∈ U := (mem_product.mp (mem_inter.mp e.property).2).1
  have right (e : G') : e.val.2 ∈ V := (mem_product.mp (mem_inter.mp e.property).2).2
  let xx (p : VP) (e : G') := x e.val.1 p
  let yy (p : VP) (e : G') := y e.val.2 p
  obtain ⟨fs,hfs,hcover⟩ := hD xx yy (fun e e' => hUV _ (left e) _ (right e'))
    (fun e => (hG _ (mem_inter.mp e.property).1).2.1) (fun e => (hG _ (mem_inter.mp e.property).1).2.2)
  have hc (e : A × B) (he : e ∈ G') : ∃ a : Fin 4, eval (viewCode x y a e) (fs a) = 0 := by
    obtain ⟨a,ha⟩ := hcover ⟨e,he⟩
    refine ⟨a,?_⟩
    have hh : (fun j => planes xx yy a j ⟨e,he⟩) = viewCode x y a e := by
      funext j; fin_cases a <;> fin_cases j <;> rfl
    rwa [← hh]
  obtain ⟨a,ha⟩ := many_in_one G' hc
  simp only [Fintype.card_fin] at ha
  refine ⟨a, fs a, (hfs a).1, (hfs a).2, hmass.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply ha.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  exact filter_subset_filter _ inter_subset_left


/-- The four physical projections, in the same order as `planes`, on arbitrary
one-variable endpoint positions. A witness uses just one of the two snapshots. -/
def observed {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω]
    (σ₀ σ₁ : F →ₐ[k] Ω) (p : Fin 4) (a b : F × F) : Fin 2 → Ω :=
  ![![σ₀ a.1,σ₀ a.2], ![σ₀ b.1,σ₀ b.2], ![σ₁ a.1,σ₁ a.2], ![σ₁ b.1,σ₁ b.2]] p

omit [CharZero k] [IsAlgClosed k] [DecidableEq k] [DecidableEq A] [DecidableEq B] in
theorem viewCode_eq_observed {F Ω : Type*} [Field F] [Field Ω] [Algebra k F] [Algebra k Ω]
    (σ₀ σ₁ : F →ₐ[k] Ω) (c : F × F → VP → Ω)
    (hc : ∀ a (j : Fin 4), c a (Fin.castAdd m j) = views σ₀ σ₁ a j)
    (L : A → F × F) (R : B → F × F) (s : Fin 4) (e : A × B) :
    viewCode (c ∘ L) (c ∘ R) s e = observed σ₀ σ₁ s (L e.1) (R e.2) := by
  funext j; fin_cases s <;> fin_cases j <;> simp [viewCode,planes,observed,hc,views]

omit [DecidableEq k] in
/-- Bounded-height function-field edge theorem. For every fixed density and height bound
there exist uniform `D,M`. Among genuine mobile compatible edges in a set of density
at least `1/K`, at least `N²/M` lie above a degree-`D` curve in one endpoint's ordinary
plane at one snapshot. No richness, transversality, or support hypotheses are made.
The four observed plane coordinates are split coordinates, not Cartesian. -/
theorem bounded_witness {F Ω : Type*} [Field F] [Field Ω] [DecidableEq Ω] [IsAlgClosed Ω] [CharZero Ω]
    [Algebra k F] [Algebra k Ω] (hF : TauCeti.IsFunctionField k F) (σ₀ σ₁ : F →ₐ[k] Ω)
    (H K : ℕ) : ∃ D M : ℕ, ∀ (N : ℕ) (S : Finset A) (T : Finset B) (G : Finset (A × B))
      (L : A → F × F) (R : B → F × F), S.card ≤ N → T.card ≤ N → G ⊆ S ×ˢ T → N^2 ≤ K * G.card →
      (∀ e ∈ G, let a := L e.1; let b := R e.2; let d := (a.1-b.1)*(a.2-b.2)
                FFEndpoint.within k H a ∧ FFEndpoint.within k H b ∧ IsSquare (delta a b) ∧ σ₀ d ≠ σ₁ d) →
      ∃ s : Fin 4, ∃ f : MvPolynomial (Fin 2) Ω, f ≠ 0 ∧ f.totalDegree ≤ D ∧ N^2 ≤ M *
        (G.filter fun e => eval (observed σ₀ σ₁ s (L e.1) (R e.2)) f = 0).card := by
  classical
  obtain ⟨m,c,P,Q,hc,hedge⟩ := exists_pair_relation hF σ₀ σ₁ H
  obtain ⟨D,r,hr⟩ := template_witness (A := A) (B := B) P Q
  refine ⟨D, 4*((r+1)*K^(r+1)),?_⟩
  intro N S T G L R hS hT hst hden hcompat
  obtain ⟨s,f,hf,hfD,hmany⟩ := hr S T G (c ∘ L) (c ∘ R) hst fun e he => by
    obtain ⟨ha,hb,hsq,hmob⟩ := hcompat e he
    have hn : delta (L e.1) (R e.2) ≠ 0 := by
      change SquareTaylor.disc _ ≠ 0
      intro heq
      obtain h0 | h4 := SquareTaylor.disc_eq_zero_iff.mp heq
      apply hmob; rw [h0, map_zero,map_zero]
      apply hmob; rw [h4, map_ofNat,map_ofNat]
    obtain ⟨hq,hP⟩ := hedge _ _ ha hb hn hsq
    refine ⟨hP,hq,?_⟩
    change eval (Sum.elim (c (L e.1)) (c (R e.2))) _ ≠ 0
    simpa only [distancePoly, map_sub,map_mul, eval_X, Sum.elim_inl,Sum.elim_inr, hc, views,
      Matrix.cons_val,sub_ne_zero] using hmob
  simp only [viewCode_eq_observed σ₀ σ₁ c hc] at hmany
  have hb := SpanZeroRectangle.reciprocal_of_total hS hT hden hmany
  refine ⟨s,f,hf,hfD,?_⟩
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hb

end
end Erdos104.SlowEdgeWitness
