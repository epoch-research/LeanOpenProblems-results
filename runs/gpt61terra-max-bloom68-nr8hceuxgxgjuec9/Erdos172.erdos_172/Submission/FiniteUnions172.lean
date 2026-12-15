import Mathlib
import Submission.SupportArithmetic172

/-!
Finite unions from Mathlib Hindman and compactness.  Squarefree numbers
encode finite sets by prime support: a squarefree product forces its
factors to have disjoint supports.  This is a Ramsey ingredient of the
support-reservoir argument, not a sum-product theorem.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace FiniteUnions172

open Hindman

theorem fp_repr {M : Type*} [CommMonoid M] (a : Stream' M) {x : M}
    (hx : x ∈ Hindman.FP a) :
    ∃ F : Finset ℕ, F.Nonempty ∧ x = ∏ i ∈ F, a.get i := by
  classical
  induction hx with
  | head' a =>
    refine ⟨{0}, by simp, ?_⟩
    simp only [Finset.prod_singleton]
  | tail' a x hx ih =>
    obtain ⟨F, hF, hprod⟩ := ih
    refine ⟨F.image Nat.succ, Finset.image_nonempty.mpr hF, ?_⟩
    rw [Finset.prod_image Nat.succ_injective.injOn]
    simpa [Stream'.get_tail, Nat.succ_eq_add_one] using hprod
  | cons' a x hx ih =>
    obtain ⟨F, hF, hprod⟩ := ih
    have hzero : 0 ∉ F.image Nat.succ := by simp
    refine ⟨insert 0 (F.image Nat.succ), by simp, ?_⟩
    rw [Finset.prod_insert hzero, Finset.prod_image Nat.succ_injective.injOn]
    have hprod' : x = ∏ i ∈ F, a.get (i+1) := by
      simpa only [Stream'.get_tail] using hprod
    simpa only [Nat.succ_eq_add_one] using congrArg (fun z => a.head * z) hprod'

noncomputable def primeStream : Stream' ℕ := fun i => Nat.nth Nat.Prime i

theorem primeStream_prime (i : ℕ) : Nat.Prime (primeStream.get i) :=
  Nat.prime_nth_prime i

theorem primeStream_inj : Function.Injective primeStream.get :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective

theorem fp_prime_good {x : ℕ} (hx : x ∈ Hindman.FP primeStream) :
    Squarefree x ∧ 1 < x := by
  obtain ⟨F, hF, hprod⟩ := fp_repr primeStream hx
  rw [hprod]
  constructor
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      apply Nat.coprime_iff_isRelPrime.mp
      apply (Nat.coprime_primes (primeStream_prime i) (primeStream_prime j)).mpr
      exact fun h => hij (primeStream_inj h)
    · intro i hi
      exact (primeStream_prime i).squarefree
  · obtain ⟨i, hi⟩ := hF
    have hpos : 0 < ∏ i ∈ F, primeStream.get i :=
      Finset.prod_pos (fun j hj => (primeStream_prime j).pos)
    have hdiv : primeStream.get i ∣ ∏ j ∈ F, primeStream.get j :=
      Finset.dvd_prod_of_mem primeStream.get hi
    have hle := Nat.le_of_dvd hpos hdiv
    have hp := (primeStream_prime i).one_lt
    omega

theorem infinite_unions (r : ℕ) (f : Finset ℕ → Fin r) :
    ∃ A : ℕ → Finset ℕ, (∀ i, (A i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      ∃ c : Fin r, ∀ I : Finset ℕ, I.Nonempty → f (I.biUnion A) = c := by
  classical
  let cell (c : Fin r) : Set ℕ := {x | Squarefree x ∧ 1 < x ∧ f x.primeFactors = c}
  let S : Set (Set ℕ) := Set.range cell
  have hS : S.Finite := Set.finite_range cell
  have hcover : Hindman.FP primeStream ⊆ ⋃₀ S := by
    intro x hx
    have hh := fp_prime_good hx
    exact Set.mem_sUnion.mpr ⟨cell (f x.primeFactors), ⟨f x.primeFactors, rfl⟩,
      hh.1, hh.2, rfl⟩
  obtain ⟨C, hC, b, hb⟩ := Hindman.FP_partition_regular primeStream S hS hcover
  obtain ⟨c, rfl⟩ := hC
  have hsingle (i : ℕ) : Squarefree (b.get i) ∧ 1 < b.get i ∧
      f (b.get i).primeFactors = c := hb (Hindman.FP.singleton b i)
  let A : ℕ → Finset ℕ := fun i => (b.get i).primeFactors
  have hAne : ∀ i, (A i).Nonempty := fun i => Nat.nonempty_primeFactors.mpr (hsingle i).2.1
  have hAdis : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · have hsq : Squarefree (b.get i * b.get j) := (hb (Hindman.FP.mul_two b i j h)).1
      exact (Nat.coprime_of_squarefree_mul hsq).disjoint_primeFactors
    · have hsq : Squarefree (b.get j * b.get i) := (hb (Hindman.FP.mul_two b j i h)).1
      exact (Nat.coprime_of_squarefree_mul hsq).disjoint_primeFactors.symm
  refine ⟨A, hAne, hAdis, c, ?_⟩
  intro I hI
  have hp := (hb (Hindman.FP.finsetProd b I hI)).2.2
  have h0 : ∀ i ∈ I, b.get i ≠ 0 := by
    intro i hi
    have h := (hsingle i).2.1
    omega
  rw [SupportArithmetic172.support_finset_prod I b.get h0] at hp
  exact hp

/-- A bounded disjoint-unions witness.  All members of every block are < N. -/
def Good (r m N : ℕ) (f : Finset ℕ → Fin r) : Prop :=
  ∃ A : Fin m → Finset ℕ, (∀ i, (A i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ i x, x ∈ A i → x < N) ∧
    ∃ c : Fin r, ∀ I : Finset (Fin m), I.Nonempty → f (I.biUnion A) = c

/-- The witness condition depends on finitely many coordinates of a coloring. -/
theorem good_open (r m N : ℕ) : IsOpen {f : Finset ℕ → Fin r | Good r m N f} := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro f hf
  obtain ⟨A, hne, hdis, hbound, c, hc⟩ := hf
  let W : Set (Finset ℕ → Fin r) := {g | ∀ I : Finset (Fin m), I.Nonempty →
    g (I.biUnion A) = c}
  have hW : IsOpen W := by
    have hWeq : W = ⋂ I : Finset (Fin m), ⋂ _ : I.Nonempty,
        (fun g : Finset ℕ → Fin r => g (I.biUnion A)) ⁻¹' {c} := by
      ext g
      simp [W]
    rw [hWeq]
    apply isOpen_iInter_of_finite
    intro I
    apply isOpen_iInter_of_finite
    intro _
    exact (isOpen_discrete ({c} : Set (Fin r))).preimage
      (continuous_apply (I.biUnion A) : Continuous
        (fun g : Finset ℕ → Fin r => g (I.biUnion A)))
  refine ⟨W, ?_, hW, hc⟩
  intro g hg
  exact ⟨A, hne, hdis, hbound, c, hg⟩

/-- Increasing the ground-set bound preserves a finite-unions witness. -/
theorem good_mono {r m N N' : ℕ} (hNN' : N ≤ N')
    {f : Finset ℕ → Fin r} (hf : Good r m N f) : Good r m N' f := by
  obtain ⟨A, hne, hdis, hbound, c, hc⟩ := hf
  refine ⟨A, hne, hdis, ?_, c, hc⟩
  intro i x hx
  exact (hbound i x hx).trans_le hNN'

/-- Infinite finite unions supplies some bound depending on the coloring. -/
theorem exists_good (r m : ℕ) (f : Finset ℕ → Fin r) : ∃ N, Good r m N f := by
  classical
  obtain ⟨B, hBne, hBdis, c, hc⟩ := infinite_unions r f
  let A : Fin m → Finset ℕ := fun i => B i.val
  let U : Finset ℕ := Finset.univ.biUnion A
  let N : ℕ := U.sup id + 1
  refine ⟨N, A, ?_, ?_, ?_, c, ?_⟩
  · intro i
    exact hBne i.val
  · intro i j hij
    exact hBdis i.val j.val (Fin.val_injective.ne hij)
  · intro i x hx
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    have hxle : x ≤ U.sup id := Finset.le_sup (f := id) hxU
    dsimp [N]
    omega
  · intro I hI
    have hIn : (I.image Fin.val).Nonempty := Finset.image_nonempty.mpr hI
    have h := hc (I.image Fin.val) hIn
    simpa [A, Finset.image_biUnion] using h

/-- Uniform finite-unions theorem, with nonempty *disjoint* blocks.  `N`
depends only on the number of colors and the desired number of blocks. -/
theorem finite_unions (r m : ℕ) : ∃ N, ∀ f : Finset ℕ → Fin r, Good r m N f := by
  classical
  let U (N : ℕ) : Set (Finset ℕ → Fin r) := {f | Good r m N f}
  have hUopen : ∀ N, IsOpen (U N) := fun N => good_open r m N
  have hcover : Set.univ ⊆ ⋃ N, U N := by
    intro f _
    exact Set.mem_iUnion.mpr (exists_good r m f)
  have hdir : Directed (· ⊆ ·) U := by
    apply directed_of_isDirected_le
    intro i j hij f hf
    exact good_mono hij hf
  obtain ⟨N, hN⟩ := isCompact_univ.elim_directed_cover U hUopen hcover hdir
  exact ⟨N, fun f => hN (Set.mem_univ f)⟩

/-- Finite unions directly over a finite ground type. -/
theorem finite_unions_fin (r m : ℕ) : ∃ n, ∀ f : Finset (Fin n) → Fin r,
    ∃ A : Fin m → Finset (Fin n), (∀ i, (A i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      ∃ c : Fin r, ∀ I : Finset (Fin m), I.Nonempty → f (I.biUnion A) = c := by
  classical
  obtain ⟨n, hn⟩ := finite_unions r m
  refine ⟨n, ?_⟩
  intro f
  let lift (F : Finset ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val ∈ F)
  let g : Finset ℕ → Fin r := fun F => f (lift F)
  obtain ⟨A, hne, hdis, hbound, c, hc⟩ := hn g
  let B : Fin m → Finset (Fin n) := fun i => lift (A i)
  have hBne : ∀ i, (B i).Nonempty := by
    intro i
    obtain ⟨x, hx⟩ := hne i
    refine ⟨⟨x, hbound i x hx⟩, ?_⟩
    simp [B, lift, hx]
  have hBdis : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxi : x.val ∈ A i := by simpa [B, lift] using hx
    have hxj : x.val ∈ A j := by simpa [B, lift] using hy
    exact (Finset.disjoint_left.mp (hdis i j hij) hxi) hxj
  refine ⟨B, hBne, hBdis, c, ?_⟩
  intro I hI
  have hlift : lift (I.biUnion A) = I.biUnion B := by
    ext x
    simp [lift, B, Finset.mem_biUnion]
  have h := hc I hI
  change f (lift (I.biUnion A)) = c at h
  simpa [hlift] using h

/-- The finite-unions theorem with any finite color type. -/
theorem finite_unions_finite_type {κ : Type*} [Finite κ] (m : ℕ) :
    ∃ n, ∀ f : Finset (Fin n) → κ,
      ∃ A : Fin m → Finset (Fin n), (∀ i, (A i).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        ∃ c : κ, ∀ I : Finset (Fin m), I.Nonempty → f (I.biUnion A) = c := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let equiv : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  obtain ⟨n, hn⟩ := finite_unions_fin (Fintype.card κ) m
  refine ⟨n, ?_⟩
  intro f
  obtain ⟨A, hne, hdis, c, hc⟩ := hn (fun F => equiv (f F))
  refine ⟨A, hne, hdis, equiv.symm c, ?_⟩
  intro I hI
  have h := congrArg equiv.symm (hc I hI)
  simpa using h

#print axioms fp_repr
#print axioms fp_prime_good
#print axioms infinite_unions
#print axioms finite_unions
#print axioms finite_unions_fin
#print axioms finite_unions_finite_type

end FiniteUnions172
