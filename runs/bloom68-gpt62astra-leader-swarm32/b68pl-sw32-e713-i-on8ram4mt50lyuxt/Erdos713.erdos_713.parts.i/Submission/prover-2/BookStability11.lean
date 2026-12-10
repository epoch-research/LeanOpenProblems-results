import FormalConjecturesUtil

/-! Near-extremal books: structural and quantitative cluster interface. -/

noncomputable section
open SimpleGraph
open scoped Classical Finset BigOperators
namespace Erdos713.BookStability

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Size and density conclusions for a clustered near-projective model, before peeling. -/
structure GoodQuotient (G : SimpleGraph V) (Q : SimpleGraph W) (cell : W → Finset V)
    (b : ℕ) (ε : ℝ) : Prop where
  disjoint : Set.PairwiseDisjoint Set.univ cell
  size_lo : ∀ i, (1-ε)*(b:ℝ) ≤ (cell i).card
  size_hi : ∀ i, ((cell i).card:ℝ) ≤ (1+ε)*b
  mass_lo : (1-ε)*(Fintype.card V : ℝ) ≤ (Fintype.card W : ℝ)*b
  mass_hi : (Fintype.card W : ℝ)*b ≤ (1+ε)*(Fintype.card V : ℝ)
  edges_lo : (1-ε)*(Fintype.card W : ℝ)*Real.sqrt (Fintype.card W : ℝ) ≤ 2*Q.edgeFinset.card
  degree_hi : ∀ w, (Q.degree w : ℝ) ≤ (1+ε)*Real.sqrt (Fintype.card W : ℝ)
  dense : ∀ ⦃i j⦄, Q.Adj i j →
    (1-ε)*((cell i).card:ℝ)*(cell j).card ≤
      (((cell i ×ˢ cell j).filter (fun p ↦ G.Adj p.1 p.2)).card:ℝ)

private theorem scale_quotient {n N b L U A degree a : ℝ}
    (hn : 0 < n) (hb : 0 < b) (hN : 0 ≤ N) (hd : 0 ≤ degree) (hA : 0 ≤ A)
    (ha : 0 ≤ a) (ha' : a ≤ 1/100) (hL : (1-a)*b ≤ L) (hU : U ≤ (1+a)*b)
    (hCover : (1-a)*n ≤ N*U) (hSep : N*L ≤ n)
    (hEdges : (1-a)*n*Real.sqrt (b*n) ≤ A*U^2)
    (hDeg : (1-a)*L*degree ≤ (1+a)*Real.sqrt (b*n)) :
    (1-10*a)*n ≤ N*b ∧ N*b ≤ (1+10*a)*n ∧
    (1-10*a)*N*Real.sqrt N ≤ A ∧ degree ≤ (1+10*a)*Real.sqrt N := by
  have hp : 0 < 1-a := by linarith
  have hap : 0 < 1+a := by linarith
  have hC' : (1-a)*n ≤ (1+a)*(N*b) := by
    calc
      _ ≤ N * U := hCover
      _ ≤ N*((1+a)*b) := mul_le_mul_of_nonneg_left hU hN
      _ = _ := by ring
  have hS' : (1-a)*(N*b) ≤ n := by
    calc
      _ = N*((1-a)*b) := by ring
      _ ≤ N*L := mul_le_mul_of_nonneg_left hL hN
      _ ≤ n := hSep
  have hNb : 0 < N*b := by by_contra! h; nlinarith [mul_pos hp hn, mul_nonpos_of_nonneg_of_nonpos hap.le h]
  have hN' : 0 < N := pos_of_mul_pos_left hNb hb.le
  have hU' : 0 < U := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hp hn) hCover) hN
  have h1 : n ≤ (1+4*a)*(N*b) := by
    apply (le_of_mul_le_mul_left ?_ hp)
    calc
      (1-a)*n ≤ (1+a)*(N*b) := hC'
      _ ≤ (1-a)*((1+4*a)*(N*b)) := by
        rw [←mul_assoc (1 - a) (1 + 4 * a)]
        apply mul_le_mul_of_nonneg_right _ hNb.le
        nlinarith [mul_nonneg ha (show 0 ≤ 1-2*a by linarith)]
  have h2 : (1-2*a)*n ≤ N*b := by
    apply (le_of_mul_le_mul_left ?_ hap)
    calc
      (1+a)*((1-2*a)*n) ≤ (1-a)*n := by
        rw [←mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hn.le
        nlinarith [sq_nonneg a]
      _ ≤ (1+a)*(N*b) := hC'
  have h3 : N*b ≤ (1+2*a)*n := by
    apply (le_of_mul_le_mul_left ?_ hp)
    calc
      (1-a)*(N*b) ≤ n := hS'
      _ ≤ (1-a)*((1+2*a)*n) := by
        calc
          n = 1*n := (one_mul n).symm
          _ ≤ ((1-a)*(1+2*a))*n := by
            apply mul_le_mul_of_nonneg_right _ hn.le
            nlinarith [mul_nonneg ha (show 0 ≤ 1-2*a by linarith)]
          _ = _ := by ring
  let D := Real.sqrt (b*n)
  let q := Real.sqrt N
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hQ : q^2=N := Real.sq_sqrt hN
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D^2=b*n := Real.sq_sqrt (by positivity)
  have hDl : (1-a)*b*q ≤ D := by
    apply (sq_le_sq₀ (by positivity) hD).mp
    rw [hD2]
    calc
      ((1-a)*b*q)^2 = b*((1-a)^2*(N*b)) := by rw [←hQ]; ring
      _ ≤ b*((1-a)*(N*b)) := by
        apply mul_le_mul_of_nonneg_left _ hb.le
        apply mul_le_mul_of_nonneg_right _ hNb.le
        nlinarith [mul_nonneg hp.le ha]
      _ ≤ b*n := mul_le_mul_of_nonneg_left hS' hb.le
  have hDu : D ≤ (1+4*a)*b*q := by
    apply (sq_le_sq₀ hD (by positivity)).mp
    rw [hD2]
    calc
      b*n ≤ b*((1+4*a)*(N*b)) := mul_le_mul_of_nonneg_left h1 hb.le
      _ ≤ b*((1+4*a)^2*(N*b)) := by
        apply mul_le_mul_of_nonneg_left _ hb.le
        apply mul_le_mul_of_nonneg_right _ hNb.le
        nlinarith [sq_nonneg a]
      _ = ((1+4*a)*b*q)^2 := by rw [←hQ]; ring
  have hlo : (1-10*a)*N*q ≤ A := by
    apply (le_of_mul_le_mul_right ?_ (sq_pos_of_pos (mul_pos hap hb)))
    calc
      ((1-10*a)*N*q)*((1+a)*b)^2 = ((1-10*a)*(1+a)^2)*(N*q*b^2) := by ring
      _ ≤ (1-a)^3*(N*q*b^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg a, pow_nonneg ha 3]
      _ = (1-a)*((1-a)*(N*b))*((1-a)*b*q) := by ring
      _ ≤ (1-a)*n*D := mul_le_mul (mul_le_mul_of_nonneg_left hS' hp.le) hDl
        (by positivity) (by positivity)
      _ ≤ A*U^2 := hEdges
      _ ≤ A*((1+a)*b)^2 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hU'.le (by positivity)).mpr hU) hA
  have hhi : degree ≤ (1+10*a)*q := by
    apply (le_of_mul_le_mul_left ?_ (mul_pos (sq_pos_of_pos hp) hb))
    calc
      ((1-a)^2*b)*degree ≤ (1-a)*L*degree := by
        apply mul_le_mul_of_nonneg_right _ hd
        calc
          _ = (1-a)*((1-a)*b) := by ring
          _ ≤ (1-a)*L := mul_le_mul_of_nonneg_left hL hp.le
      _ ≤ (1+a)*D := hDeg
      _ ≤ (1+a)*((1+4*a)*b*q) := mul_le_mul_of_nonneg_left hDu hap.le
      _ ≤ (1-a)^2*b*((1+10*a)*q) := by
        calc
          _ = ((1+a)*(1+4*a))*(b*q) := by ring
          _ ≤ ((1-a)^2*(1+10*a))*(b*q) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith [mul_nonneg ha (show 0 ≤ 3-23*a by linarith), pow_nonneg ha 3]
          _ = _ := by ring
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith : 1-10*a ≤ 1-2*a) hn.le).trans h2,
    h3.trans (mul_le_mul_of_nonneg_right (by linarith : 1+2*a ≤ 1+10*a) hn.le), hlo, hhi⟩

/-- Convert finite unnormalized lower edge mass, upper degree and covered mass to a model. -/
theorem goodQuotient_of_raw (G : SimpleGraph V) (Q : SimpleGraph W) (cell : W → Finset V)
    {b : ℕ} {ε a L U : ℝ} (hb : 0 < b) (hn : 0 < Fintype.card V)
    (ha : 0 ≤ a) (ha' : a ≤ 1/100) (hε : 10*a ≤ ε)
    (hdj : Set.PairwiseDisjoint Set.univ cell)
    (hsz₁ : ∀ i, L ≤ (cell i).card) (hsz₂ : ∀ i, ((cell i).card:ℝ) ≤ U)
    (hL : (1-a)*b ≤ L) (hU : U ≤ (1+a)*b)
    (hCover : (1-a)*(Fintype.card V:ℝ) ≤ (Fintype.card W:ℝ)*U)
    (hSep : (Fintype.card W:ℝ)*L ≤ Fintype.card V)
    (hEdge : (1-a)*(Fintype.card V:ℝ)*Real.sqrt ((b:ℝ)*Fintype.card V) ≤
      (2*Q.edgeFinset.card:ℝ)*U^2)
    (hDeg : ∀ i, (1-a)*L*Q.degree i ≤ (1+a)*Real.sqrt ((b:ℝ)*Fintype.card V))
    (hBlock : ∀ ⦃i j⦄, Q.Adj i j → (1-a)*((cell i).card:ℝ)*(cell j).card ≤
      (((cell i ×ˢ cell j).filter (fun p ↦ G.Adj p.1 p.2)).card:ℝ)) :
    GoodQuotient G Q cell b ε := by
  let n : ℝ := Fintype.card V
  let N : ℝ := Fintype.card W
  let D := Real.sqrt ((b:ℝ)*n)
  have h : ∀ {d:ℝ}, 0 ≤ d → (1-a)*L*d ≤ (1+a)*D →
      (1-10*a)*n ≤ N*b ∧ N*b ≤ (1+10*a)*n ∧
      (1-10*a)*N*Real.sqrt N ≤ 2*(Q.edgeFinset.card:ℝ) ∧ d ≤ (1+10*a)*Real.sqrt N := by
    intro d hd Wd; exact scale_quotient (by dsimp [n]; exact_mod_cast hn) (by exact_mod_cast hb)
      (by dsimp [N]; positivity) hd (by positivity) ha ha' hL hU hCover hSep hEdge Wd
  obtain ⟨ml,mu,el,_⟩ := @h 0 le_rfl (by simp [D]; positivity)
  refine ⟨hdj,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; exact ((mul_le_mul_of_nonneg_right (by linarith : 1-ε ≤ 1-a) (by positivity)).trans hL).trans (hsz₁ i)
  · intro i; exact (hsz₂ i).trans <| hU.trans <| mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans ml
  · exact mu.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (Real.sqrt_nonneg _)).trans el
  · intro i; exact (h (by positivity) (hDeg i)).2.2.2.trans (mul_le_mul_of_nonneg_right
      (by linarith) (Real.sqrt_nonneg _))
  · intro i j hij; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) (by positivity)) (by positivity)).trans (hBlock hij)

/-- A quotient with arbitrary finite labels can be relabeled on a `Fin` type. -/
theorem GoodQuotient.toFin {G : SimpleGraph V} {Q : SimpleGraph W} {cell : W → Finset V}
    {b : ℕ} {ε : ℝ} (h : GoodQuotient G Q cell b ε) :
    ∃ (Q' : SimpleGraph (Fin (Fintype.card W))) (cell' : Fin (Fintype.card W) → Finset V),
      GoodQuotient G Q' cell' b ε := by
  let f := Fintype.equivFin W
  let g := SimpleGraph.Iso.map f Q
  let : DecidableRel (Q.map f).Adj := fun _ _ => Classical.propDecidable _
  refine ⟨Q.map f, cell ∘ f.symm, ?_⟩
  refine ⟨?_,fun i => h.size_lo _,fun i => h.size_hi _,?_,?_,?_,?_,?_⟩
  · intro i _ j _ hij
    exact h.disjoint (Set.mem_univ _) (Set.mem_univ _) (f.symm.injective.ne hij)
  · simpa only [Fintype.card_fin] using h.mass_lo
  · simpa only [Fintype.card_fin] using h.mass_hi
  · simp only [Fintype.card_fin]
    refine h.edges_lo.trans_eq ?_
    congr 2
    exact g.card_edgeFinset_eq
  · intro i
    simp only [Fintype.card_fin]
    refine LE.le.trans_eq' (h.degree_hi (f.symm i)) ?_
    rw [Nat.cast_inj]
    calc
      _ = (Q.map f).degree (g (f.symm i)) := (g.degree_eq _).symm
      _ = _ := congrArg (fun z => (Q.map f).degree z) (f.apply_symm_apply i)
  · intro i j hij
    exact h.dense (g.symm.map_rel_iff.mpr hij)

/-- Uniform control of edge mass on an uncovered vertex subset. This only needs large degrees
for most vertices (from the twin estimate) and a bound on the *total* degree. -/
theorem degree_mass_small {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℝ} {D a m : ℝ}
    (hD : 0 ≤ D) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (S U : Finset V) (hd : ∀ i, 0 ≤ d i)
    (hbig : ∀ i∈S, (1-a)*D ≤ d i)
    (hs : ((Finset.univ \ S).card:ℝ) ≤ a*Fintype.card V)
    (hu : (U.card:ℝ) ≤ m*Fintype.card V)
    (hTot : (∑i, d i) ≤ (1+a)*Fintype.card V*D) :
    ∑ i∈U, d i ≤ (3*a+m)*(Fintype.card V:ℝ)*D := by
  have hcount : (1-a-m)*(Fintype.card V:ℝ) ≤ (S \ U).card := by
    have hs' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have hle := Finset.card_le_card (Finset.inter_subset_right : S∩U ⊆ U)
    have heq := Finset.card_sdiff_add_card_inter S U
    push_cast [Finset.card_univ] at *
    zify at hs' hle heq
    have hs'' : (((Finset.univ \ S).card:ℝ) + S.card) = Fintype.card V := by exact_mod_cast hs'
    have hsi : (((S\U).card:ℝ)+(S∩U).card) = S.card := by exact_mod_cast heq
    have hle' : ((S∩U).card:ℝ) ≤ U.card := by exact_mod_cast hle
    linarith
  have hdif : ∑i∈S\U, d i ≤ ∑i∈Finset.univ\U, d i := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _))
      (fun i _ _ => hd i)
  have hlow : ((S\U).card:ℝ)*((1-a)*D) ≤ ∑i∈S\U, d i := by
    simpa using Finset.sum_le_sum (f:=fun _ => (1-a)*D) (g:=d)
      (fun i (hi : i∈S\U) => hbig i (Finset.mem_sdiff.mp hi).1)
  have h1 : (1-a-m)*(Fintype.card V:ℝ)*((1-a)*D) ≤ ∑i∈Finset.univ\U, d i :=
    (mul_le_mul_of_nonneg_right hcount (mul_nonneg (by linarith) hD)).trans (hlow.trans hdif)
  have hsplit := Finset.sum_sdiff (f:=d) (Finset.subset_univ U)
  have hm : 0 ≤ m*(Fintype.card V:ℝ) := (by positivity : 0 ≤ (U.card:ℝ)).trans hu
  nlinarith [mul_nonneg (mul_nonneg ha hm) hD, mul_nonneg (mul_nonneg (sq_nonneg a)
    (by positivity : 0 ≤ (Fintype.card V:ℝ))) hD]

end Erdos713.BookStability
