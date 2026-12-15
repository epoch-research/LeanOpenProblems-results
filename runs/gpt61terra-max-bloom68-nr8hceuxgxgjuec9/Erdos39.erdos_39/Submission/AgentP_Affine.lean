import Submission.AgentP_Compatible
import Submission.AgentP_Stages

/-!
# Concrete affine logarithm stages

The variable-radix digits here are the actual representatives of affine
principal-unit logarithms, not hypothetical compatible exponents. Each raw
stage is Sidon and the marker category theorem applies to their global union.
Deleting conflict edges gives a single globally Sidon set. No lower bound on
its size is claimed in this file.
-/

namespace AgentP

/-- Multiplication by a unit and translation preserve injectivity. -/
theorem unit_affine_injective {R : Type*} [CommRing R] (u : Rˣ) (v : R) :
    Function.Injective (fun x : R => (u : R) * x + v) := by
  intro x y h
  exact u.isUnit.mul_left_cancel (add_right_cancel h)

/-- Multiplication by a unit and translation preserve all Sidon two-sums. -/
theorem unit_affine_sidon {R : Type*} [CommRing R] (u : Rˣ) (v : R)
    (S : Set R) (hS : IsSidon S) :
    IsSidon ((fun x : R => (u : R) * x + v) '' S) := by
  intro a ha b hb c hc d hd hsum
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  obtain ⟨z, hz, rfl⟩ := hc
  obtain ⟨w, hw, rfl⟩ := hd
  have heq : (u : R) * (x+z) + (v+v) = (u : R) * (y+w) + (v+v) := by
    calc
      _ = ((u : R) * x + v) + ((u : R) * z + v) := by ring
      _ = ((u : R) * y + v) + ((u : R) * w + v) := hsum
      _ = _ := by ring
  have hraw : x+z=y+w := u.isUnit.mul_left_cancel (add_right_cancel heq)
  rcases hS x hx y hy z hz w hw hraw with h | h
  · exact Or.inl ⟨congrArg (fun t => (u : R)*t+v) h.1,
      congrArg (fun t => (u : R)*t+v) h.2⟩
  · exact Or.inr ⟨congrArg (fun t => (u : R)*t+v) h.1,
      congrArg (fun t => (u : R)*t+v) h.2⟩

/-- Product of all block bases below position `i`. -/
def sourceWeight (B : ℕ → ℕ) (i : ℕ) : ℕ := ∏ t ∈ Finset.range i, B t

/-- A block of the canonical natural representative, least significant first. -/
def sourceDigit (B : ℕ → ℕ) (x i : ℕ) : ℕ := x / sourceWeight B i % B i

/-- Exact mixed-radix reconstruction holds even before taking a limit. -/
theorem sourceDigit_reconstruct (B : ℕ → ℕ) (x k : ℕ) :
    (∑ i ∈ Finset.range k, sourceWeight B i * sourceDigit B x i) =
      x % sourceWeight B k := by
  induction k with
  | zero => simp [sourceWeight, Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [sourceWeight, Finset.prod_range_succ, sourceDigit]
    exact Nat.mod_mul.symm

/-- The log precision after a list of block widths. -/
def precision (width : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, width i

/-- The product of the source bases is the expected prime power. -/
theorem prime_block_weight (p : ℕ) (width : ℕ → ℕ) (k : ℕ) :
    sourceWeight (fun i => p ^ width i) k = p ^ precision width k := by
  induction k with
  | zero => simp [sourceWeight, precision]
  | succ k ih =>
    simp only [sourceWeight, Finset.prod_range_succ] at ih ⊢
    simp only [precision, Finset.sum_range_succ, pow_add] at ih ⊢
    rw [ih]

/-- A general stagewise affine transform of the canonical coherent log.
A common p-adic affine transform is a special case when these reductions
are compatible as the precision varies. -/
noncomputable def stageAffineLog
    (p : ℕ) (width : ℕ → ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (U : ∀ k, (ZMod (p ^ precision width k))ˣ)
    (V : ∀ k, ZMod (p ^ precision width k)) (k x : ℕ) :
    ZMod (p ^ precision width k) :=
  (U k : ZMod (p ^ precision width k)) *
    principalLogTotal p (precision width k) hp hp2 x + V k

/-- Its actual block digits. -/
noncomputable def stageAffineDigits
    (p : ℕ) (width : ℕ → ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (U : ∀ k, (ZMod (p ^ precision width k))ˣ)
    (V : ∀ k, ZMod (p ^ precision width k)) (k x i : ℕ) : ℕ :=
  sourceDigit (fun i => p ^ width i) (stageAffineLog p width hp hp2 U V k x).val i

/-- Each actual affine-log stage is a finite Sidon set. -/
theorem actual_affine_prime_stage_sidon
    (p : ℕ) (width : ℕ → ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (U : ∀ k, (ZMod (p ^ precision width k))ˣ)
    (V : ∀ k, ZMod (p ^ precision width k))
    (H : ℕ → Finset ℕ) (k : ℕ)
    (hprime : ∀ x ∈ H k, x.Prime)
    (hprincipal : ∀ x ∈ H k, x % p = 1)
    (hbound : ∀ x ∈ H k, ∀ y ∈ H k, x*y < p ^ (precision width k + 1)) :
    IsSidon (markedStage (fun i => p ^ width i)
      (stageAffineDigits p width hp hp2 U V) H k : Set ℕ) := by
  classical
  let P := precision width k
  let B : ℕ → ℕ := fun i => p ^ width i
  let f : ℕ → ZMod (p ^ P) := stageAffineLog p width hp hp2 U V k
  have hB : ∀ i, 0 < B i := by intro i; exact pow_pos hp.pos _
  have hD : ∀ x ∈ H k, ∀ i, stageAffineDigits p width hp hp2 U V k x i < B i := by
    intro x hx i
    exact Nat.mod_lt _ (hB i)
  have hbelow : ∀ x ∈ H k, x < p ^ (P+1) := by
    intro x hx
    have hp2x := (hprime x hx).two_le
    have hxx := hbound x hx x hx
    dsimp [P] at hxx ⊢
    nlinarith
  have hinj : ∀ x ∈ H k, ∀ y ∈ H k, f x = f y → x = y := by
    intro x hx y hy heq
    have hlog := unit_affine_injective (U k) (V k) heq
    exact principalLogZMod_injective_below p P x y hp hp2
      (hprincipal x hx) (hprincipal y hy) (hbelow x hx) (hbelow y hy) hlog
  have hbase : IsSidon ((fun x : ℕ =>
      (principalLogTotal p P hp hp2 x : ZMod (p ^ P))) '' (H k : Set ℕ)) := by
    apply principal_prime_logs_sidon hp hp2 P _ _
    · intro x hx
      exact hprime x hx
    · intro x hx y hy
      exact hbound x hx y hy
    · intro x hx
      exact (principalLogTotal_spec p P x hp hp2 (hprincipal x hx)).2
  have hs : IsSidon (f '' (H k : Set ℕ)) := by
    have haff := unit_affine_sidon (U k) (V k) _ hbase
    simpa only [Set.image_image, Function.comp_apply, f, stageAffineLog] using haff
  have hrec : ∀ x ∈ H k,
      f x = ((∑ i ∈ Finset.range k, sourceWeight B i *
        stageAffineDigits p width hp hp2 U V k x i : ℕ) : ZMod (p ^ P)) := by
    intro x hx
    have hmod : 0 < p ^ P := pow_pos hp.pos _
    let : NeZero (p ^ P) := ⟨hmod.ne'⟩
    have hval : (f x).val < p ^ P := ZMod.val_lt (f x)
    have heq := sourceDigit_reconstruct B (f x).val k
    have hweight : sourceWeight B k = p ^ P := prime_block_weight p width k
    rw [hweight, Nat.mod_eq_of_lt hval] at heq
    dsimp only [stageAffineDigits]
    change f x = ((∑ i ∈ Finset.range k, sourceWeight B i * sourceDigit B (f x).val i : ℕ) : ZMod (p ^ P))
    rw [heq]
    exact (ZMod.natCast_zmod_val (f x)).symm
  exact markedStage_sidon_of_reconstruction B _ H k (p ^ P) (sourceWeight B) f
    hB hD hinj hs hrec

/-- The whole infinite tower of finite affine-log candidate stages. -/
noncomputable def actualPrimeStages
    (p : ℕ) (width : ℕ → ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (U : ∀ k, (ZMod (p ^ precision width k))ˣ)
    (V : ∀ k, ZMod (p ^ precision width k)) (H : ℕ → Finset ℕ) :
    ℕ → Finset ℕ :=
  markedStage (fun i => p ^ width i) (stageAffineDigits p width hp hp2 U V) H

/-- Every equality in the tower identifies the two stage lengths, even when
the affine transforms vary independently with the stage. -/
theorem actualPrimeStages_categories
    (p : ℕ) (width : ℕ → ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (U : ∀ k, (ZMod (p ^ precision width k))ˣ)
    (V : ∀ k, ZMod (p ^ precision width k)) (H : ℕ → Finset ℕ) :
    ∀ i k j l, ∀ a ∈ actualPrimeStages p width hp hp2 U V H i,
      ∀ c ∈ actualPrimeStages p width hp hp2 U V H k,
      ∀ b ∈ actualPrimeStages p width hp hp2 U V H j,
      ∀ d ∈ actualPrimeStages p width hp hp2 U V H l,
      a+c=b+d → (i=j ∧ k=l) ∨ (i=l ∧ k=j) := by
  apply markedStage_categories
  · intro t
    exact pow_pos hp.pos _
  · intro k x hx t
    exact Nat.mod_lt _ (pow_pos hp.pos _)

/-- A single global Sidon set is obtained by deleting one endpoint of every
actual conflict in each high stage. There is no assertion of density here. -/
theorem actual_affine_prime_global_deletion_sidon
    (p : ℕ) (width : ℕ → ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (U : ∀ k, (ZMod (p ^ precision width k))ˣ)
    (V : ∀ k, ZMod (p ^ precision width k)) (H : ℕ → Finset ℕ)
    (hprime : ∀ k x, x ∈ H k → x.Prime)
    (hprincipal : ∀ k x, x ∈ H k → x % p = 1)
    (hbound : ∀ k x, x ∈ H k → ∀ y, y ∈ H k →
      x*y < p ^ (precision width k + 1)) :
    IsSidon (⋃ i, (conflictFreeStage (actualPrimeStages p width hp hp2 U V H) i : Set ℕ)) := by
  apply conflictDeletion_global_sidon
  · intro k
    exact actual_affine_prime_stage_sidon p width hp hp2 U V H k
      (hprime k) (hprincipal k) (hbound k)
  · exact actualPrimeStages_categories p width hp hp2 U V H

/-- When all stages beyond `start` have at least one prime label, the same
single filtered set is infinite as well as Sidon. This remains qualitative. -/
theorem actual_affine_prime_global_infinite_sidon
    (p : ℕ) (width : ℕ → ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (U : ∀ k, (ZMod (p ^ precision width k))ˣ)
    (V : ∀ k, ZMod (p ^ precision width k)) (H : ℕ → Finset ℕ) (start : ℕ)
    (hprime : ∀ k x, x ∈ H k → x.Prime)
    (hprincipal : ∀ k x, x ∈ H k → x % p = 1)
    (hbound : ∀ k x, x ∈ H k → ∀ y, y ∈ H k →
      x*y < p ^ (precision width k + 1))
    (htail : ∀ i, (H (i+start)).Nonempty) :
    let A := ⋃ i, (conflictFreeStage (actualPrimeStages p width hp hp2 U V H) i : Set ℕ)
    A.Infinite ∧ IsSidon A := by
  dsimp only
  constructor
  · apply conflictDeletion_infinite_of_nonempty_tail _ start
      (actualPrimeStages_categories p width hp hp2 U V H)
    intro i
    obtain ⟨x, hx⟩ := htail i
    refine ⟨markedCode (fun j => p ^ width j)
      (stageAffineDigits p width hp hp2 U V (i+start) x) (i+start), ?_⟩
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  · exact actual_affine_prime_global_deletion_sidon p width hp hp2 U V H
      hprime hprincipal hbound

#print axioms unit_affine_sidon
#print axioms sourceDigit_reconstruct
#print axioms prime_block_weight
#print axioms actual_affine_prime_stage_sidon
#print axioms actualPrimeStages_categories
#print axioms actual_affine_prime_global_deletion_sidon
#print axioms actual_affine_prime_global_infinite_sidon

end AgentP
