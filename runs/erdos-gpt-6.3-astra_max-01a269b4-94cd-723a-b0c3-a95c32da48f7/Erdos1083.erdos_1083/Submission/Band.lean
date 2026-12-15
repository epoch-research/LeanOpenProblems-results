import Submission.Regular
import Submission.ChooseGeneric
import Submission.Rank
import Submission.Certificate

/-! # From generic algebraic data to a band of edges

We use polynomials with coefficients in `ℕ → ℝ` to transfer simple-root
certificates between ultrafilters containing the same set of edges.
-/

noncomputable section
namespace Erdos1083
open Filter MvPolynomial

variable {E A J T H : Type} {U : Ultrafilter ℕ} {s : ℕ → Finset E}
  {V : Ultrafilter (ℕ × E)}

/- ## Polynomials whose coefficients depend on the first coordinate -/

private def firstSeq (E : Type) : (ℕ → ℝ) →+* (ℕ × E → ℝ) :=
  RingHom.pi fun j => Pi.evalRingHom (fun _ : ℕ => ℝ) j.1

private def toBase (V : Ultrafilter (ℕ × E)) : (ℕ → ℝ) →+* base V :=
  ((Germ.coeRingHom (V : Filter (ℕ × E))).comp (firstSeq E)).codRestrict
    (base V) fun x => ⟨x, rfl⟩

private theorem toBase_surjective (V : Ultrafilter (ℕ × E)) :
    Function.Surjective (toBase V) := by
  rintro ⟨z, u, hu⟩
  exact ⟨u, Subtype.ext hu⟩

private def atN (n : ℕ) : MvPolynomial T (ℕ → ℝ) →+* MvPolynomial T ℝ :=
  MvPolynomial.map (Pi.evalRingHom (fun _ : ℕ => ℝ) n)

private theorem degree_atN_le (n : ℕ) (p : MvPolynomial T (ℕ → ℝ)) :
    (atN n p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private theorem eval_toBase_eq_zero (V : Ultrafilter (ℕ × E))
    (x : ℕ × E → T → ℝ) (p : MvPolynomial T (ℕ → ℝ)) :
    aeval (vec V x) (MvPolynomial.map (toBase V) p) = 0 ↔
      ∀ᶠ j in (V : Filter (ℕ × E)), eval (x j) (atN j.1 p) = 0 := by
  let ρ : (ℕ × E → ℝ) →+* Star V := Germ.coeRingHom (V : Filter (ℕ × E))
  let g : T → ℕ × E → ℝ := fun k j => x j k
  rw [aeval_def, eval₂_map]
  change eval₂ (ρ.comp (firstSeq E)) (fun k => ρ (g k)) p = 0 ↔ _
  rw [← hom_eval₂]
  have he : eval₂ (firstSeq E) g p = fun j => eval (x j) (atN j.1 p) := by
    funext j
    rw [atN, eval_map]
    exact hom_eval₂ p (firstSeq E) (Pi.evalRingHom (fun _ : ℕ × E => ℝ) j) g
  rw [he]
  exact Germ.coe_eq

private theorem eventually_zero_atN (p : MvPolynomial T (ℕ → ℝ))
    (h : MvPolynomial.map (toBase V) p = 0) :
    ∀ᶠ j in (V : Filter (ℕ × E)), atN j.1 p = 0 := by
  have hc : ∀ᶠ j in (V : Filter (ℕ × E)), ∀ m ∈ p.support, coeff m (atN j.1 p) = 0 := by
    rw [eventually_all_finset]
    intro m _
    have hm : toBase V (coeff m p) = 0 := by rw [← coeff_map, h, coeff_zero]
    simp only [atN, coeff_map]
    exact Germ.coe_eq.mp (congrArg Subtype.val hm)
  filter_upwards [hc] with j hj
  apply MvPolynomial.ext
  intro m
  rw [coeff_zero]
  by_cases hm : m ∈ p.support
  · exact hj m hm
  · exact notMem_support_iff.mp (fun h' => hm (support_map_subset _ _ h'))

/-- The support of each polynomial in the sequence lies in a single finite set. -/
private theorem lift_bounded [Fintype T] (P : ℕ → MvPolynomial T ℝ) {D : ℕ}
    (hd : ∀ n, (P n).totalDegree ≤ D) :
    ∃ p : MvPolynomial T (ℕ → ℝ), ∀ n, atN n p = P n := by
  let B := (Finsupp.finite_of_degree_le (σ := T) D).toFinset
  refine ⟨∑ m ∈ B, monomial m (fun n => coeff m (P n)), ?_⟩
  intro n
  simp only [atN, map_sum, map_monomial, Pi.evalRingHom_apply]
  refine Eq.trans ?_ (support_sum_monomial_coeff (P n))
  symm
  refine Finset.sum_subset (fun m hm => ?_) fun m _ hm => ?_
  · simp only [B, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_apply]
    exact (le_totalDegree hm).trans (hd n)
  · rw [notMem_support_iff.mp hm, map_zero]

/- ## Transferring simple-root certificates -/

/-- A simple-root relation implies algebraicity even when there are relations
among the other variables: after substitution the derivative is still nonzero. -/
private theorem algebraic_of_simple {K : Type} [Field K] {F G : Subfield K}
    {y : H → K} {z : K} (hFG : F ≤ G) (hy : ∀ i, y i ∈ G)
    (p : MvPolynomial (Option H) F)
    (hp : let arg := fun i => Option.elim i z y
          aeval arg p = 0 ∧ aeval arg (pderiv none p) ≠ 0) : z ∈ acl G := by
  let arg := fun i => Option.elim i z y
  have lift (P : MvPolynomial (Option H) F) : ∃ q : Polynomial G,
      Polynomial.aeval z q = aeval arg P ∧
      Polynomial.aeval z (Polynomial.derivative q) = aeval arg (pderiv none P) := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      refine ⟨Polynomial.C ⟨c.1, hFG c.2⟩, ?_, ?_⟩
      · rw [Polynomial.aeval_C, aeval_C]; rfl
      · rw [Polynomial.derivative_C, pderiv_C, map_zero, map_zero]
    | add p q ihp ihq =>
      obtain ⟨P, hP, dP⟩ := ihp
      obtain ⟨Q, hQ, dQ⟩ := ihq
      exact ⟨P + Q, by rw [map_add, map_add, hP, hQ], by simp only [map_add, dP, dQ]⟩
    | mul_X p i ih =>
      obtain ⟨P, hP, dP⟩ := ih
      cases i with
      | none =>
        refine ⟨P * Polynomial.X, ?_, ?_⟩ <;>
          simp only [Polynomial.derivative_mul, Polynomial.derivative_X, pderiv_mul,
            pderiv_X_self, map_add, map_mul, Polynomial.aeval_X, aeval_X, hP, dP,
            map_one, arg, Option.elim_none]
      | some i =>
        refine ⟨P * Polynomial.C ⟨y i, hy i⟩, ?_, ?_⟩ <;>
          simp only [Polynomial.derivative_mul, Polynomial.derivative_C, pderiv_mul,
            pderiv_X_of_ne (Option.some_ne_none i), map_add, map_mul, Polynomial.aeval_C,
            aeval_X, hP, dP, map_zero, arg, Option.elim_some] <;> rfl
  obtain ⟨q, he, hd⟩ := lift p
  refine acl_iff.mpr ⟨q, ?_, he.trans hp.1⟩
  intro hq
  exact hp.2 (hd.symm.trans (by rw [hq, map_zero, map_zero]))

private def simpleAt (f : J → ℝ) (t : H → ℝ) (z : ℝ)
    (p : MvPolynomial (Option (J ⊕ H)) ℝ) : Prop :=
  let arg := fun i => Option.elim i z (Sum.elim f t)
  eval arg p = 0 ∧ eval arg (pderiv none p) ≠ 0

private theorem seq_certificate [Fintype J] [Fintype H] (V : Ultrafilter (ℕ × E))
    (f : ℕ × E → J → ℝ) (t : ℕ × E → H → ℝ) (z : ℕ × E → ℝ) :
    star V z ∈ acl (adj (adj (base V) (vals (vec V f))) (vals (vec V t))) ↔
      ∃ p : MvPolynomial (Option (J ⊕ H)) (ℕ → ℝ),
        ∀ᶠ j in (V : Filter (ℕ × E)), simpleAt (f j) (t j) (z j) (atN j.1 p) := by
  let y := fun j i => Option.elim i (z j) (Sum.elim (f j) (t j))
  let arg := fun i => Option.elim i (star V z) (Sum.elim (vec V f) (vec V t))
  have hy : vec V y = arg := by
    funext i
    rcases i with _ | (k | l) <;> rfl
  have tr (p : MvPolynomial (Option (J ⊕ H)) (ℕ → ℝ)) :
      (aeval arg (MvPolynomial.map (toBase V) p) = 0 ∧
        aeval arg (pderiv none (MvPolynomial.map (toBase V) p)) ≠ 0) ↔
      ∀ᶠ j in (V : Filter (ℕ × E)), simpleAt (f j) (t j) (z j) (atN j.1 p) := by
    rw [← hy, pderiv_map, ne_eq, eval_toBase_eq_zero, eval_toBase_eq_zero,
      ← Ultrafilter.eventually_not, ← eventually_and]
    simp only [simpleAt, atN, pderiv_map, y, ne_eq]
  constructor
  · intro h
    obtain ⟨P, hP⟩ := certificate_pair h
    obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective (toBase V) (toBase_surjective V) P
    exact ⟨p, (tr p).mp hP⟩
  · rintro ⟨p, hp⟩
    refine algebraic_of_simple (y := Sum.elim (vec V f) (vec V t))
      ((le_adj _ _).trans (le_adj _ _)) ?_ _ ((tr p).mpr hp)
    rintro (k | l)
    · exact le_adj _ _ (mem_adj ((mem_vals ..).mpr ⟨k, rfl⟩))
    · exact mem_adj ((mem_vals ..).mpr ⟨l, rfl⟩)

/- ## Certifying relative rank and forming sheets -/

private theorem vec_surjective (V : Ultrafilter (ℕ × E)) :
    Function.Surjective (vec (J := H) V) := by
  have hs : Function.Surjective (star V) := fun z => Germ.inductionOn z fun x => ⟨x, rfl⟩
  intro b
  choose x hx using fun k => hs (b k)
  exact ⟨fun j k => x k j, funext hx⟩

/-- Represent a relative basis by real tuples, padding to the given rank bound. -/
private theorem spanning_tuple [Fintype T] {F : Subfield (Star V)} {x : T → Star V} {i : ℕ}
    (hr : rk F (vals x) ≤ i) :
    ∃ t : ℕ × E → Fin i → ℝ, ∀ k, x k ∈ acl (adj F (vals (vec V t))) := by
  obtain ⟨b, -, -, hb⟩ := rk_basis F (vals x)
  let b' := Function.extend (Fin.castLE hr) b (fun _ => 0)
  have hadj : adj F (vals b) ≤ adj F (vals b') := by
    refine adj_le (le_adj ..) (fun z hz => ?_)
    obtain ⟨k, rfl⟩ := (mem_vals ..).mp hz
    exact mem_adj ((mem_vals ..).mpr ⟨Fin.castLE hr k,
      (Fin.castLE_injective hr).extend_apply b (fun _ => 0) k⟩)
  obtain ⟨t, ht⟩ := vec_surjective V b'
  refine ⟨t, fun k => ?_⟩
  rw [ht]
  exact acl_mono hadj (hb _ ((mem_vals ..).mpr ⟨k, rfl⟩))

variable [Fintype J] [Fintype T]

/-- A relative rank bound holds iff some fixed collection of certificates holds
on a large set. In particular, the bound transfers to any ultrafilter on this set. -/
private theorem rank_iff_band (V : Ultrafilter (ℕ × E)) (f : ℕ × E → J → ℝ)
    (x : ℕ × E → T → ℝ) {i : ℕ} :
    rk (adj (base V) (vals (vec V f))) (vals (vec V x)) ≤ i ↔
      ∃ (t : ℕ × E → Fin i → ℝ) (p : T → MvPolynomial (Option (J ⊕ Fin i)) (ℕ → ℝ)),
        {j | ∀ k, simpleAt (f j) (t j) (x j k) (atN j.1 (p k))} ∈ (V : Filter (ℕ × E)) := by
  constructor
  · intro hr
    obtain ⟨t, ht⟩ := spanning_tuple hr
    choose p hp using fun k => (seq_certificate V f t (fun j => x j k)).mp (ht k)
    exact ⟨t, p, eventually_all.mpr hp⟩
  · rintro ⟨t, p, hp⟩
    have hle := rk_vals_le (adj (base V) (vals (vec V f))) (vec V t)
    rw [Fintype.card_fin] at hle
    refine le_trans (rk_le ?_) hle
    intro z hz
    obtain ⟨k, rfl⟩ := (mem_vals ..).mp hz
    apply (seq_certificate V f t (fun j => x j k)).mpr
    exact ⟨p k, mem_of_superset hp (fun j hj => hj k)⟩

/-- A relative rank bound over parameters at an endpoint gives real sheets with
uniformly bounded degree at that endpoint. -/
theorem sheet_of_alg (V : Ultrafilter (ℕ × E)) (a : E → A) (u : ℕ → A → J → ℝ)
    (x : ℕ × E → T → ℝ) {i : ℕ}
    (hr : rk (adj (base V) (vals (vec V (fun j => u j.1 (a j.2))))) (vals (vec V x)) ≤ i) :
    ∃ S ∈ (V : Filter (ℕ × E)), Sheet a S x i := by
  obtain ⟨t, p, hp⟩ := (rank_iff_band V (fun j => u j.1 (a j.2)) x).mp hr
  choose Q hdeg hQ using fun n v k => specialize (atN n (p k)) (u n v)
  refine ⟨_, hp, Finset.univ.sup (fun k => (p k).totalDegree), t, Q, ?_, ?_⟩
  · intro n v k
    exact (hdeg n v k).trans ((degree_atN_le n (p k)).trans
      (Finset.le_sup (f := fun l => (p l).totalDegree) (Finset.mem_univ k)))
  · intro j hj k
    obtain ⟨he, hd⟩ := hQ j.1 (a j.2) k (x j k) (t j)
    exact ⟨he.trans (hj k).1, hd.trans_ne (hj k).2⟩

/- ## Avoiding bounded-degree hypersurfaces -/

/-- A positive fraction captured by bounded-degree hypersurfaces would give
another wide ultrafilter, with a nontrivial polynomial relation over its base. -/
private theorem avoid_of_independent {S : Set (ℕ × E)} (x : ℕ × E → T → ℝ)
    (hs : ∀ᶠ n in (U : Filter ℕ), (s n).Nonempty)
    (hi : ∀ W : Ultrafilter (ℕ × E), Wide U s W → S ∈ (W : Filter (ℕ × E)) →
      AlgebraicIndependent (base W) (vec W x)) : Avoid U s S x := by
  classical
  intro D c hc
  by_contra h
  have hbad : ∀ᶠ n in (U : Filter ℕ),
      ∃ P : {P : MvPolynomial T ℝ // P.totalDegree ≤ D}, P.1 ≠ 0 ∧
        c * (s n).card ≤ ((s n).filter fun e => (n,e) ∈ S ∧ eval (x (n,e)) P.1 = 0).card := by
    filter_upwards [Ultrafilter.eventually_not.mpr h] with n hn
    push Not at hn
    obtain ⟨P, hne, hdeg, hle⟩ := hn
    exact ⟨⟨P, hdeg⟩, hne, hle⟩
  obtain ⟨P, hP⟩ := hbad.choice
  have hm : Mass U s {j | j ∈ S ∧ eval (x j) (P j.1).1 = 0} :=
    ⟨c, hc, hP.mono fun n hn => by simpa only [Set.mem_ofPred_eq] using hn.2⟩
  obtain ⟨W, hW, hw⟩ := hm.exists_wide hs
  have hI := hi W hW (mem_of_superset hw fun _ hj => hj.1)
  obtain ⟨p, hp⟩ := lift_bounded (fun n => (P n).1) (fun n => (P n).2)
  have he : aeval (vec W x) (MvPolynomial.map (toBase W) p) = 0 := by
    apply (eval_toBase_eq_zero ..).mpr
    filter_upwards [hw] with j hj
    rw [hp]
    exact hj.2
  have hzero := eventually_zero_atN p (algebraicIndependent_iff.mp hI _ he)
  have hne := hW.eventually (hP.mono fun n hn => hn.1)
  obtain ⟨j, hj, hj'⟩ := (hzero.and hne).exists
  exact hj' ((hp j.1).symm.trans hj)

/-- A tuple independent over the base and algebraic over the generic data
avoids hypersurfaces on a large set of edges. -/
theorem GenericEdge.avoid {f : ℕ × E → J → ℝ} (h : GenericEdge U s f V)
    (x : ℕ × E → T → ℝ)
    (halg : ∀ i, vec V x i ∈ acl (adj (base V) (vals (vec V f))))
    (hind : AlgebraicIndependent (base V) (vec V x)) :
    ∃ S ∈ (V : Filter (ℕ × E)), Avoid U s S x := by
  let F := base V
  let X := vals (vec V x)
  let Y := vals (vec V f)
  let m := rk (adj F X) Y
  have hz : rk (adj F Y) X = 0 := by
    apply rk_zero.mpr
    intro z hz
    obtain ⟨i, rfl⟩ := (mem_vals (vec V x) z).mp hz
    exact halg i
  have hi : rk F X = Fintype.card T := rk_vals_eq.mpr hind
  have hsum : dg V f = Fintype.card T + m := by
    calc
      dg V f = rk F (Y ∪ X) := by rw [rk_union, hz, add_zero]; rfl
      _ = Fintype.card T + m := by rw [Finset.union_comm, rk_union, hi]
  -- Use certificates for a basis of the remaining `m` degrees of freedom over `x`.
  obtain ⟨t, p, hp⟩ := (rank_iff_band V x f (i := m)).mp le_rfl
  refine ⟨_, hp, avoid_of_independent x ?_ ?_⟩
  · rw [← h.toWide.proj, Ultrafilter.coe_map, eventually_map]
    exact h.toWide.support.mono fun j hj => ⟨j.2, hj⟩
  · intro W hW hw
    have hr := (rank_iff_band W x f (i := m)).mpr ⟨t, p, hw⟩
    have hle : dg W f ≤ dg W x + m := by
      calc
        dg W f ≤ rk (base W) (vals (vec W x) ∪ vals (vec W f)) :=
          rk_mono (Finset.subset_union_right ..)
        _ ≤ dg W x + m := by rw [rk_union]; exact Nat.add_le_add_left hr _
    have hmin := (h.minimal W hW).trans hle
    rw [hsum] at hmin
    exact rk_vals_eq.mp (le_antisymm (rk_vals_le ..) (Nat.le_of_add_le_add_right hmin))

/-- Minimality persists for every wide choice on a sufficiently small band. -/
theorem GenericEdge.stable {f : ℕ × E → J → ℝ} (h : GenericEdge U s f V) :
    ∃ S ∈ (V : Filter (ℕ × E)), ∀ W, Wide U s W → S ∈ (W : Filter (ℕ × E)) →
      GenericEdge U s f W := by
  let z : ℕ × E → Empty → ℝ := fun _ => Empty.elim
  have hz (W : Ultrafilter (ℕ × E)) : adj (base W) (vals (vec W z)) = base W := by
    refine le_antisymm (adj_le le_rfl ?_) (le_adj _ _)
    intro a ha
    obtain ⟨j,_⟩ := (mem_vals ..).mp ha
    exact j.elim
  obtain ⟨t,p,hp⟩ := (rank_iff_band V z f (i := dg V f)).mp (by rw [hz]; exact le_rfl)
  refine ⟨_,hp,fun W hW hw => ⟨hW,?_⟩⟩
  have hr := (rank_iff_band W z f (i := dg V f)).mpr ⟨t,p,hw⟩
  rw [hz] at hr
  exact fun Z hZ => hr.trans (h.minimal Z hZ)

end Erdos1083
