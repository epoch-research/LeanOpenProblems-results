import Submission.KummerPieces
import Submission.FiberJet31

/-! # Bounded weighted alternatives to an isolated component

If all weighted tests of a component vanish on a sibling, the ordinary degree-bounded
Hilbert function of the full Kummer lift of the component does not change upon adjoining
the entire lift of that sibling. Sharp upper and isolated-component lower bounds then force
a strict decrease in the sum of the alternative degrees.
-/

namespace Erdos1083.KummerAlternatives

open MvPolynomial Erdos1083.KummerPieces
noncomputable section

variable {σ K : Type*} [Fintype σ] [Field K]

local notation "R" => MvPolynomial σ K

abbrev hilb (P : Ideal R) (D : ℕ) : ℕ :=
  Module.finrank K ((restrictTotalDegree σ K D).map (Ideal.Quotient.mkₐ K P).toLinearMap)

abbrev liftRad (w : σ → ℕ) (P : Ideal R) : Ideal R :=
  (P.map (lift w).toRingHom).radical

/-- Lifted *reduced* union, with no hypothesis of radicality on the chosen equations. -/
noncomputable def unionIdeal (w : σ → ℕ) (S : Finset (Ideal R)) : Ideal R :=
  ⨅ P : S, liftRad w P.val

/-- Tests of weighted degree `≤D` that vanish on the parent cannot distinguish `Q`. -/
def indist (w : σ → ℕ) (D : ℕ) (P Q : Ideal R) : Prop :=
  ∀ f ∈ P, (lift w f).totalDegree ≤ D → f ∈ Q

/-- All siblings from `S` other than the parent on which every weighted test vanishes. -/
noncomputable def alternatives (w : σ → ℕ) (D : ℕ) (P : Ideal R) (S : Finset (Ideal R)) :
    Finset (Ideal R) := by
  classical
  exact (S.erase P).filter (indist w D P)

lemma mem_alternatives_iff {w : σ → ℕ} {D : ℕ} {P Q : Ideal R} {S : Finset (Ideal R)} :
    Q ∈ alternatives w D P S ↔ Q ∈ S ∧ Q ≠ P ∧ indist w D P Q := by
  classical
  simp [alternatives, and_assoc, and_left_comm]

/-- Escaping every other sibling is a conclusion rather than a hypothesis. -/
theorem exists_escape (w : σ → ℕ) (D : ℕ) (P Q : Ideal R) (S : Finset (Ideal R))
    (hQS : Q ∈ S) (hne : Q ≠ P) (hB : Q ∉ alternatives w D P S) :
    ∃ f ∈ P, (lift w f).totalDegree ≤ D ∧ f ∉ Q := by
  classical
  have h : ¬ indist w D P Q := fun h => hB (mem_alternatives_iff.mpr ⟨hQS,hne,h⟩)
  simpa [indist] using h

lemma totalDegree_lift_le_weight (w : σ → ℕ) (f : R) :
    (lift w f).totalDegree ≤ weightedTotalDegree w f := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [lift_monomial]
  apply (totalDegree_monomial_le _ _).trans
  apply le_trans _ (le_weightedTotalDegree w hm)
  rw [Finsupp.sum_fintype _ (fun _ a => id a) (fun _ => rfl), Finsupp.weight_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  simp [Nat.mul_comm]

private lemma piece_deg_le (w : σ → ℕ) (hw : ∀ j, 0 < w j) (e : Index w) (f : R) :
    weightedTotalDegree w (piece w hw e f) ≤ f.totalDegree := by
  apply Finset.sup_le
  intro m hm
  have h := piece_weight_le w hw e f hm
  rw [Finsupp.weight_eq_sum]
  have he : ∑ i, m i • w i = ∑ i, w i * m i := by
    apply Finset.sum_congr rfl
    intro i _
    simp [Nat.mul_comm]
  rw [he]
  exact (Nat.le_add_left _ _).trans h

private lemma full_grid [IsAlgClosed K] [CharZero K] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (y : σ → K) (hy : ∀ i, w i ≠ 1 → y i ≠ 0) (f : R)
    (hz : ∀ z : σ → K, (∀ i, z i ^ w i = y i) → eval z f = 0) (e : Index w) :
    eval y (piece w hw e f) = 0 := by
  classical
  let S i : Finset K := if w i = 1 then {y i} else Polynomial.nthRootsFinset (w i) (y i)
  have hs (i) : w i ≤ (S i).card := by
    by_cases h : w i = 1
    · simp [S, h]
    · have : NeZero ((w i : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr (hw i).ne'⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (w i)
      simp only [S, if_neg h, Polynomial.nthRootsFinset, ← Multiset.toFinset_eq (hζ.nthRoots_nodup (hy i h)),
        Finset.card_mk, hζ.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq (y i) (hw i)), le_refl]
  have hpow (i z) (h : z ∈ S i) : z ^ w i = y i := by
    by_cases h' : w i = 1
    · simpa [S, h'] using h
    · exact (Polynomial.mem_nthRootsFinset (hw i) _).mp (by simpa [S,h'] using h)
  exact (vanishes_on_fiber_iff w hw y S hs hpow f).mp (fun z h => hz z (fun i => hpow i _ (h i))) e

/-- On a prime component not trapped in a heavy coordinate hyperplane, membership in the
radical of the full lifted ideal forces every one of the residue pieces into the prime.
A single multiplication by the product of the heavy variables handles the boundary. -/
theorem piece_mem_of_liftRad [IsAlgClosed K] [CharZero K]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (P : Ideal R) [hP : P.IsPrime]
    (hoff : ∀ i, w i ≠ 1 → X i ∉ P) (f : R) (hf : f ∈ liftRad w P) (e : Index w) :
    piece w hw e f ∈ P := by
  classical
  let T := Finset.univ.filter fun i => w i ≠ 1
  let H : R := ∏ i ∈ T, X i
  have hH : H ∉ P := by
    intro h
    obtain ⟨i, hi, hin⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hoff i (Finset.mem_filter.mp hi).2 hin
  apply Or.resolve_left (b := piece w hw e f ∈ P) _ hH
  apply hP.mem_or_mem
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P]
  intro y hy
  rw [map_mul]
  by_cases hb : aeval y H = 0
  · rw [hb, zero_mul]
  · apply mul_eq_zero.mpr; right
    have hy' (i) (hi : w i ≠ 1) : y i ≠ 0 := by
      intro h
      apply hb
      simp only [H, map_prod, aeval_X]
      exact Finset.prod_eq_zero (i := i) (s := T) (f := y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) h
    have hz (z : σ → K) (hpow : ∀ i, z i ^ w i = y i) : eval z f = 0 := by
      let J := RingHom.ker (eval z)
      have hmap : P.map (lift w).toRingHom ≤ J := by
        apply Ideal.map_le_iff_le_comap.mpr
        intro p hp
        change eval z (lift w p) = 0
        rw [eval_lift]
        simpa only [hpow, aeval_eq_eval] using hy p hp
      have hle : liftRad w P ≤ J := (Ideal.radical_mono hmap).trans_eq (RingHom.ker_isPrime (eval z)).radical
      exact hle hf
    exact full_grid w hw y hy' f hz e

/-- Reconstruction in the actual extended ideal, not just its radical. -/
theorem mem_map_of_all_pieces (w : σ → ℕ) (hw : ∀ i, 0 < w i) (Q : Ideal R) (f : R)
    (h : ∀ e : Index w, piece w hw e f ∈ Q) : f ∈ Q.map (lift w).toRingHom := by
  rw [← reconstruct w hw f]
  apply Ideal.sum_mem
  intro e _
  exact (Q.map (lift w).toRingHom).mul_mem_left _ (Ideal.mem_map_of_mem _ (h e))

/-- A prime off the relevant branch hyperplanes has a reduced full Kummer pullback. -/
theorem radical_eq_map [IsAlgClosed K] [CharZero K]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (P : Ideal R) [P.IsPrime] (hoff : ∀ i, w i ≠ 1 → X i ∉ P) :
    liftRad w P = P.map (lift w).toRingHom :=
  le_antisymm (fun f hf => mem_map_of_all_pieces w hw P f (piece_mem_of_liftRad w hw P hoff f hf))
    Ideal.le_radical

private lemma rank_range_compare {M A B : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (φ : M →ₗ[K] A) (ψ : M →ₗ[K] B) (h : φ.ker ≤ ψ.ker) :
    Module.finrank K ψ.range ≤ Module.finrank K φ.range := by
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := LinearMap.finrank_range_add_finrank_ker ψ
  have h3 := Submodule.finrank_mono h
  omega

theorem hilb_compare (I J : Ideal R) (D : ℕ)
    (h : ∀ f : R, f.totalDegree ≤ D → f ∈ I → f ∈ J) : hilb J D ≤ hilb I D := by
  let V := restrictTotalDegree σ K D
  let φ := (Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict V
  let ψ := (Ideal.Quotient.mkₐ K J).toLinearMap.domRestrict V
  have hk : φ.ker ≤ ψ.ker := by
    intro p hp
    change Ideal.Quotient.mk I p.val = 0 at hp
    change Ideal.Quotient.mk J p.val = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h _ ((mem_restrictTotalDegree _ _ _).mp p.2)
      (Ideal.Quotient.eq_zero_iff_mem.mp hp))
  have h1 : ψ.range = (restrictTotalDegree σ K D).map (Ideal.Quotient.mkₐ K J).toLinearMap :=
    LinearMap.range_domRestrict _ _
  have h2 : φ.range = (restrictTotalDegree σ K D).map (Ideal.Quotient.mkₐ K I).toLinearMap :=
    LinearMap.range_domRestrict _ _
  exact (congrArg (fun U : Submodule K _ => Module.finrank K U) h1.symm).le.trans
    ((rank_range_compare φ ψ hk).trans (congrArg (fun U : Submodule K _ => Module.finrank K U) h2).le)

private abbrev rel (I : Ideal R) (D : ℕ) : Submodule K (restrictTotalDegree σ K D) :=
  ((Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict (restrictTotalDegree σ K D)).ker

omit [Fintype σ] in
private lemma mem_rel (I : Ideal R) (D : ℕ) (p : restrictTotalDegree σ K D) :
    p ∈ rel I D ↔ p.val ∈ I := Ideal.Quotient.eq_zero_iff_mem

private lemma hilb_add_rel (I : Ideal R) (D : ℕ) :
    hilb I D + Module.finrank K (rel I D) = Module.finrank K (restrictTotalDegree σ K D) := by
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict (restrictTotalDegree σ K D)
  have hr : f.range = (restrictTotalDegree σ K D).map (Ideal.Quotient.mkₐ K I).toLinearMap :=
    LinearMap.range_domRestrict _ _
  have h := LinearMap.finrank_range_add_finrank_ker f
  rwa [hr] at h

private lemma hilb_inf_le (I J : Ideal R) (D : ℕ) : hilb (I ⊓ J) D ≤ hilb I D + hilb J D := by
  have hi := hilb_add_rel I D
  have hj := hilb_add_rel J D
  have hmeet := hilb_add_rel (I⊓J) D
  have he : rel (I⊓J) D = rel I D ⊓ rel J D := by
    ext f; simp only [mem_rel, Submodule.mem_inf]
  have hf := Submodule.finrank_sup_add_finrank_inf_eq (rel I D) (rel J D)
  have hs := (rel I D ⊔ rel J D).finrank_le
  rw [he] at hmeet
  omega

/-- Ordinary Hilbert upper bound for any finite union of affine loci from its individual
component Hilbert functions. -/
theorem hilb_intersection_le_sum (S : Finset (Ideal R)) (D : ℕ) :
    hilb (⨅ q : S, q.val) D ≤ ∑ q ∈ S, hilb q D := by
  classical
  have he : (⨅ q : S, q.val) = S.inf id := by
    simp [Finset.inf_eq_iInf, iInf_subtype]
  rw [he]
  clear he
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty, Finset.sum_empty]
    have h := hilb_add_rel (⊤ : Ideal R) D
    have htop : rel (⊤ : Ideal R) D = ⊤ := by ext p; simp only [mem_rel, Submodule.mem_top]
    rw [htop, finrank_top] at h
    omega
  | insert p s hps ih =>
    rw [Finset.inf_insert, Finset.sum_insert hps]
    exact (hilb_inf_le _ _ _).trans (Nat.add_le_add_left ih _)

/-- The actual upstairs component index set. This is definitionally
`Affine.components (P.map (lift w).toRingHom)` from the affine degree API. -/
noncomputable abbrev liftComponents (w : σ → ℕ) (P : Ideal R) : Finset (Ideal R) :=
  (Ideal.finite_minimalPrimes_of_isNoetherianRing R (P.map (lift w).toRingHom)).toFinset

lemma liftRad_eq_iInf (w : σ → ℕ) (P : Ideal R) : liftRad w P = ⨅ q : liftComponents w P, q.val := by
  ext f
  change f ∈ (P.map (lift w).toRingHom).radical ↔ _
  rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf, Ideal.mem_iInf]
  constructor
  · intro h q
    exact h ((Set.Finite.mem_toFinset _).mp q.2)
  · intro h q hq
    exact h ⟨q, (Set.Finite.mem_toFinset _).mpr hq⟩

/-- Ordinary radical Hilbert upper bound on all components of the full preimage. -/
theorem hilb_liftRad_le_sum (w : σ → ℕ) (P : Ideal R) (D : ℕ) :
    hilb (liftRad w P) D ≤ ∑ q ∈ liftComponents w P, hilb q D := by
  rw [liftRad_eq_iInf]
  exact hilb_intersection_le_sum _ _

/-- Bounded upstairs equations of the parent vanish on the full lifts of all its
indistinguishable siblings. -/
theorem hilb_union_eq_parent [IsAlgClosed K] [CharZero K] (w : σ → ℕ) (hw : ∀ j, 0 < w j)
    (P : Ideal R) [P.IsPrime] (hoff : ∀ i, w i ≠ 1 → X i ∉ P) (S : Finset (Ideal R)) (D : ℕ) :
    hilb (unionIdeal w (insert P (alternatives w D P S))) D = hilb (liftRad w P) D := by
  classical
  apply le_antisymm
  · apply hilb_compare
    intro f hf hm
    apply Ideal.mem_iInf.mpr
    intro q
    obtain h|h := Finset.mem_insert.mp q.2
    · simpa only [h] using hm
    · have hi := (mem_alternatives_iff.mp h).2.2
      apply Ideal.le_radical
      apply mem_map_of_all_pieces
      intro e
      exact hi _ (piece_mem_of_liftRad w hw P hoff f hm _) ((totalDegree_lift_le_weight _ _).trans ((piece_deg_le w hw e f).trans hf))
  · apply hilb_compare
    intro f _ hf
    exact Ideal.mem_iInf.mp hf ⟨P, Finset.mem_insert_self _ _⟩

/-- The summed degrees of *all* minimal components over `P`; the function `deg` is ordinary
upstairs affine degree, so this is the degree used by the invariant descent. -/
noncomputable abbrev totalLiftDegree (w : σ → ℕ) (deg : Ideal R → ℕ) (P : Ideal R) : ℕ :=
  ∑ q ∈ liftComponents w P, deg q

/-- The root-count and Hilbert bounds from ordinary generic slicing give quantitative
redirection and escape in the downstairs weighted system. `S` may be any subfamily of
same-dimension siblings, e.g. the whole dimension stratum of the system's minimal primes.
For `hlower`, it suffices to provide the standard isolated-component lower bound for all
finite upstairs families over the selected parents; `hupper` is the usual sharp bound only
for the individual components above the distinguished parent. -/
theorem bound_alternatives [IsAlgClosed K] [CharZero K] (w : σ → ℕ) (hw : ∀ j, 0 < w j)
    (P : Ideal R) [P.IsPrime] (hoff : ∀ i, w i ≠ 1 → X i ∉ P) (S : Finset (Ideal R))
    (k s t : ℕ) (deg : Ideal R → ℕ) (ht : 5*k*(s+k) ≤ t)
    (hcomap : ∀ p ∈ insert P S, ∀ q ∈ liftComponents w p, q.comap (lift w).toRingHom = p)
    (hupper : ∀ q ∈ liftComponents w P, hilb q (s+t) ≤ deg q * (k+(s+t)).choose (s+t))
    (hlower : ∀ U : Finset (Ideal R), (∀ q ∈ U, ∃ p ∈ insert P S, q ∈ liftComponents w p) →
      (∑ q ∈ U, deg q)*(k+t).choose t ≤ hilb (⨅ q : U, q.val) (s+t)) :
    4 * ∑ p ∈ alternatives w (s+t) P S, totalLiftDegree w deg p ≤ totalLiftDegree w deg P := by
  classical
  let B := alternatives w (s+t) P S
  let T := insert P B
  let U := T.biUnion (liftComponents w)
  have hnot : P ∉ B := fun h => (mem_alternatives_iff.mp h).2.1 rfl
  have hsub : T ⊆ insert P S := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_alternatives_iff.mp hp).1
  have hdis : (T : Set (Ideal R)).PairwiseDisjoint (liftComponents w) := by
    intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro q hqa hqb
    exact hne ((hcomap a (hsub ha) q hqa).symm.trans (hcomap b (hsub hb) q hqb))
  have hU := hlower U (fun q hq => by
    obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
    exact ⟨p, hsub hp, hqp⟩)
  have heq (T : Finset (Ideal R)) : unionIdeal w T = ⨅ q : T.biUnion (liftComponents w), q.val := by
    ext f
    simp only [unionIdeal, Ideal.mem_iInf]
    constructor
    · intro h q
      obtain ⟨p,hp,hq⟩ := Finset.mem_biUnion.mp q.2
      have hh := h ⟨p,hp⟩
      rw [liftRad_eq_iInf] at hh
      exact Ideal.mem_iInf.mp hh ⟨q.val,hq⟩
    · intro h p
      rw [liftRad_eq_iInf, Ideal.mem_iInf]
      intro q
      exact h ⟨q.val, Finset.mem_biUnion.mpr ⟨p.val,p.2,q.2⟩⟩
  have hdeg : ∑ q ∈ U, deg q = totalLiftDegree w deg P + ∑ p ∈ B, totalLiftDegree w deg p := by
    change ∑ q ∈ T.biUnion _, deg q = _
    rw [Finset.sum_biUnion hdis]
    exact Finset.sum_insert hnot
  have hUp : hilb (unionIdeal w T) (s+t) ≤ totalLiftDegree w deg P * (k+(s+t)).choose (s+t) := by
    rw [hilb_union_eq_parent w hw P hoff S (s+t), totalLiftDegree, Finset.sum_mul]
    exact (hilb_liftRad_le_sum w P _).trans (Finset.sum_le_sum hupper)
  rw [hdeg] at hU
  apply FiberRank.four_alternatives_le k s t _ _ ht
  exact hU.trans (heq T ▸ hUp)

/-- Uniform schedule for both relative alternative and first-jet bounds. For `L≥1`,
any preliminary loss `s≤(2m+1)L` (the doubled isolated-point separator degree) is
absorbed in a constant multiple `G L` of the original equation degree. -/
theorem degree_schedule (m k L G s : ℕ) (hL : 0 < L) (hk : k ≤ m)
    (hs : s ≤ (2*m+1)*L) (hG : 16*(m+1)^2 ≤ G) : s ≤ G*L ∧ 5*k*(s+k) ≤ G*L-s := by
  have hmL : m ≤ m*L := Nat.le_mul_of_pos_right _ hL
  have ha : s+k ≤ (3*m+1)*L := by nlinarith only [hs, hk, hmL]
  have h1 := Nat.mul_le_mul hk ha
  have h2 := Nat.mul_le_mul_right L hG
  have h3 : s + 5*k*(s+k) ≤ G*L := by
    nlinarith only [hs, h1, h2, Nat.zero_le (m*L), Nat.zero_le L, Nat.zero_le (m*m*L)]
  omega

/-- Same-dimension stratum of the actual system's finite minimal-prime family. -/
noncomputable def stratum (dim : Ideal R → ℕ) (I : Ideal R) (k : ℕ) : Finset (Ideal R) := by
  classical
  exact (I.finite_minimalPrimes_of_isNoetherianRing R).toFinset.filter fun q => dim q = k

@[simp] theorem mem_stratum (dim : Ideal R → ℕ) (I q : Ideal R) (k : ℕ) :
    q ∈ stratum dim I k ↔ q ∈ I.minimalPrimes ∧ dim q = k := by
  classical
  simp [stratum]

private lemma choose_flip (a b : ℕ) : (a+b).choose b = (b+a).choose a := by
  rw [Nat.add_comm a b, Nat.choose_symm_add]

/-- Scheduled form for the invariant descent. The root-separation input here is exactly an
ordinary Hilbert bound on **any subset** of the `dim(P)`-dimensional minimal components of
the lifted system. Its additive offset `card σ * L` is the isolated-root bound on a system
of ordinary degree at most `L`. No data concerning which siblings will be alternatives is
needed when producing those ordinary estimates. -/
theorem alternatives_at_scale [IsAlgClosed K] [CharZero K]
    (w : σ → ℕ) (hw : ∀ j, 0 < w j) (I P : Ideal R) (hP : P ∈ I.minimalPrimes)
    (hoff : ∀ i, w i ≠ 1 → X i ∉ P) (dim deg : Ideal R → ℕ) (L G : ℕ) (hL : 0 < L)
    (hk : dim P ≤ Fintype.card σ) (hG : 16*(Fintype.card σ + 1)^2 ≤ G)
    (hprimes : ∀ p ∈ I.minimalPrimes, ∀ q ∈ liftComponents w p,
      q.comap (lift w).toRingHom = p ∧ q ∈ (I.map (lift w).toRingHom).minimalPrimes ∧ dim q = dim p)
    (hupper : ∀ q ∈ liftComponents w P, ∀ n, hilb q n ≤ deg q * (n+dim q).choose (dim q))
    (hlower : ∀ (U : Finset (Ideal R)) (n : ℕ),
      (∀ q ∈ U, q ∈ (I.map (lift w).toRingHom).minimalPrimes ∧ dim q = dim P) →
      (∑ q ∈ U, deg q)*(n+dim P).choose (dim P) ≤ hilb (⨅ q : U, q.val) (Fintype.card σ * L+n)) :
    2 * ∑ p ∈ alternatives w (G*L) P (stratum dim I (dim P)), totalLiftDegree w deg p ≤
      totalLiftDegree w deg P := by
  classical
  have _ : P.IsPrime := hP.isPrime
  let S := stratum dim I (dim P)
  let s := Fintype.card σ * L
  let t := G*L - s
  have hdeg : s ≤ (2*Fintype.card σ+1)*L := Nat.mul_le_mul_right L (by omega)
  have hsch := degree_schedule _ _ _ _ _ hL hk hdeg hG
  have hsum : s + t = G*L := Nat.add_sub_of_le hsch.1
  have hstr (p : Ideal R) (hp : p ∈ insert P S) : p ∈ I.minimalPrimes ∧ dim p = dim P := by
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact ⟨hP,rfl⟩
    · exact (mem_stratum ..).mp hp
  have hup (q : Ideal R) (hq : q ∈ liftComponents w P) :
      hilb q (s+t) ≤ deg q * (dim P + (s+t)).choose (s+t) := by
    simpa only [(hprimes P hP q hq).2.2, choose_flip (s+t)] using hupper q hq (s+t)
  have hlo (U : Finset (Ideal R)) (hU : ∀ q ∈ U, ∃ p ∈ insert P S, q ∈ liftComponents w p) :
      (∑ q ∈ U, deg q) * (dim P + t).choose t ≤ hilb (⨅ q : U, q.val) (s+t) := by
    rw [← choose_flip t (dim P)]
    apply hlower
    intro q hq
    obtain ⟨p,hp,hqp⟩ := hU _ hq
    obtain ⟨hpI,hpk⟩ := hstr _ hp
    exact ⟨(hprimes _ hpI _ hqp).2.1,(hprimes _ hpI _ hqp).2.2.trans hpk⟩
  have hfinal := bound_alternatives w hw P hoff S (dim P) s t deg hsch.2
    (fun p hp q hq => (hprimes p (hstr _ hp).1 q hq).1) hup hlo
  rw [hsum] at hfinal
  exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans hfinal

end
end Erdos1083.KummerAlternatives

#print axioms Erdos1083.KummerAlternatives.bound_alternatives

#print axioms Erdos1083.KummerAlternatives.alternatives_at_scale
