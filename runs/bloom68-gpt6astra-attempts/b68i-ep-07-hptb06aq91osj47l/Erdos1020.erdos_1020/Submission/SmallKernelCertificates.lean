import Submission.KernelCertificate413

/-!
# Small exact weighted-kernel certificates

These are only the kernels for `(n,r,k) = (7,2,3)` and `(10,3,3)`.
The actual finite-family and hypergraph bridges are in `Submission.SmallKernels`.
All certificate checks use ordinary `decide`, hence kernel reduction; the Python
search is not trusted. The reusable `EMCKernelCertificate.sound` theorem is the
only branch-tree soundness argument used here.
-/
namespace EMCSmallKernelCertificate

open EMCKernelCertificate (valid sound)
namespace RankTwo

abbrev Code := Fin 15

def edgeData : Array (ℕ × ℕ) := #[
  (1, 2),
  (1, 3),
  (1, 4),
  (1, 5),
  (1, 6),
  (2, 3),
  (2, 4),
  (2, 5),
  (2, 6),
  (3, 4),
  (3, 5),
  (3, 6),
  (4, 5),
  (4, 6),
  (5, 6)
]

def edge (a : Code) : ℕ × ℕ := edgeData[a.val]!

def below (a b : Code) : Prop :=
  (edge a).1 ≤ (edge b).1 ∧
  (edge a).2 ≤ (edge b).2

instance : DecidableRel below := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))

def edgeSet (a : Code) : Finset ℕ :=
  {(edge a).1, (edge a).2}

def forbidden (a b c : Code) : Prop :=
  Disjoint (edgeSet a) (edgeSet b) ∧
  Disjoint (edgeSet a) (edgeSet c) ∧
  Disjoint (edgeSet b) (edgeSet c)

instance (a b c : Code) : Decidable (forbidden a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- One plus the terminal consecutive run ending at the largest kernel vertex. -/
def weight (a : Code) : ℕ :=
  1 + (if (edge a).2 = 6 then 1 + (if (edge a).1 = 5 then 1 + 0 else 0) else 0)

private def cert0 : EMCKernelCertificate.Tree Code := .leaf
private def cert1 : EMCKernelCertificate.Tree Code := .leaf
private def cert2 : EMCKernelCertificate.Tree Code := .leaf
private def cert3 : EMCKernelCertificate.Tree Code := .branch 4 7 9 cert0 cert1 cert2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid_cert :
    valid below forbidden weight 11 Finset.univ cert3 = true := by
  decide

/-- The exact weighted upper bound for the 15-code kernel. -/
theorem weighted_kernel (F : Finset Code)
    (hdown : ∀ a e, below a e → e ∈ F → a ∈ F)
    (hfree : ∀ a b c, forbidden a b c → a ∈ F → b ∈ F → c ∈ F → False) :
    F.sum weight ≤ 11 :=
  sound below forbidden weight 11 F hdown hfree cert3 Finset.univ
    valid_cert (Finset.subset_univ F)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma codes_are_sets : ∀ a : Code,
    edgeSet a ⊆ Finset.Icc 1 6 ∧ (edgeSet a).card = 2 := by
  decide

/-- A strictly decreasing key of the underlying set, proving no code collisions. -/
def key (a : Code) : ℕ :=
  (edgeSet a).sum (fun v => 2^(6-v))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma key_strictAnti : StrictAnti key := by
  rw [Fin.strictAnti_iff_succ_lt]
  decide

lemma codes_injective : Function.Injective edgeSet := by
  intro a b hab
  apply key_strictAnti.injective
  simp only [key, hab]

end RankTwo

namespace RankThree

abbrev Code := Fin 84

def edgeData : Array (ℕ × ℕ × ℕ) := #[
  (1, 2, 3),
  (1, 2, 4),
  (1, 2, 5),
  (1, 2, 6),
  (1, 2, 7),
  (1, 2, 8),
  (1, 2, 9),
  (1, 3, 4),
  (1, 3, 5),
  (1, 3, 6),
  (1, 3, 7),
  (1, 3, 8),
  (1, 3, 9),
  (1, 4, 5),
  (1, 4, 6),
  (1, 4, 7),
  (1, 4, 8),
  (1, 4, 9),
  (1, 5, 6),
  (1, 5, 7),
  (1, 5, 8),
  (1, 5, 9),
  (1, 6, 7),
  (1, 6, 8),
  (1, 6, 9),
  (1, 7, 8),
  (1, 7, 9),
  (1, 8, 9),
  (2, 3, 4),
  (2, 3, 5),
  (2, 3, 6),
  (2, 3, 7),
  (2, 3, 8),
  (2, 3, 9),
  (2, 4, 5),
  (2, 4, 6),
  (2, 4, 7),
  (2, 4, 8),
  (2, 4, 9),
  (2, 5, 6),
  (2, 5, 7),
  (2, 5, 8),
  (2, 5, 9),
  (2, 6, 7),
  (2, 6, 8),
  (2, 6, 9),
  (2, 7, 8),
  (2, 7, 9),
  (2, 8, 9),
  (3, 4, 5),
  (3, 4, 6),
  (3, 4, 7),
  (3, 4, 8),
  (3, 4, 9),
  (3, 5, 6),
  (3, 5, 7),
  (3, 5, 8),
  (3, 5, 9),
  (3, 6, 7),
  (3, 6, 8),
  (3, 6, 9),
  (3, 7, 8),
  (3, 7, 9),
  (3, 8, 9),
  (4, 5, 6),
  (4, 5, 7),
  (4, 5, 8),
  (4, 5, 9),
  (4, 6, 7),
  (4, 6, 8),
  (4, 6, 9),
  (4, 7, 8),
  (4, 7, 9),
  (4, 8, 9),
  (5, 6, 7),
  (5, 6, 8),
  (5, 6, 9),
  (5, 7, 8),
  (5, 7, 9),
  (5, 8, 9),
  (6, 7, 8),
  (6, 7, 9),
  (6, 8, 9),
  (7, 8, 9)
]

def edge (a : Code) : ℕ × ℕ × ℕ := edgeData[a.val]!

def below (a b : Code) : Prop :=
  (edge a).1 ≤ (edge b).1 ∧
  (edge a).2.1 ≤ (edge b).2.1 ∧
  (edge a).2.2 ≤ (edge b).2.2

instance : DecidableRel below := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def edgeSet (a : Code) : Finset ℕ :=
  {(edge a).1, (edge a).2.1, (edge a).2.2}

def forbidden (a b c : Code) : Prop :=
  Disjoint (edgeSet a) (edgeSet b) ∧
  Disjoint (edgeSet a) (edgeSet c) ∧
  Disjoint (edgeSet b) (edgeSet c)

instance (a b c : Code) : Decidable (forbidden a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- One plus the terminal consecutive run ending at the largest kernel vertex. -/
def weight (a : Code) : ℕ :=
  1 + (if (edge a).2.2 = 9 then 1 + (if (edge a).2.1 = 8 then 1 + (if (edge a).1 = 7 then 1 + 0 else 0) else 0) else 0)

private def cert0 : EMCKernelCertificate.Tree Code := .leaf
private def cert1 : EMCKernelCertificate.Tree Code := .leaf
private def cert2 : EMCKernelCertificate.Tree Code := .leaf
private def cert3 : EMCKernelCertificate.Tree Code := .branch 22 38 56 cert0 cert1 cert2
private def cert4 : EMCKernelCertificate.Tree Code := .leaf
private def cert5 : EMCKernelCertificate.Tree Code := .leaf
private def cert6 : EMCKernelCertificate.Tree Code := .leaf
private def cert7 : EMCKernelCertificate.Tree Code := .branch 17 41 58 cert4 cert5 cert6
private def cert8 : EMCKernelCertificate.Tree Code := .leaf
private def cert9 : EMCKernelCertificate.Tree Code := .leaf
private def cert10 : EMCKernelCertificate.Tree Code := .leaf
private def cert11 : EMCKernelCertificate.Tree Code := .branch 26 44 49 cert8 cert9 cert10
private def cert12 : EMCKernelCertificate.Tree Code := .branch 23 38 55 cert3 cert7 cert11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid_cert :
    valid below forbidden weight 64 Finset.univ cert12 = true := by
  decide

/-- The exact weighted upper bound for the 84-code kernel. -/
theorem weighted_kernel (F : Finset Code)
    (hdown : ∀ a e, below a e → e ∈ F → a ∈ F)
    (hfree : ∀ a b c, forbidden a b c → a ∈ F → b ∈ F → c ∈ F → False) :
    F.sum weight ≤ 64 :=
  sound below forbidden weight 64 F hdown hfree cert12 Finset.univ
    valid_cert (Finset.subset_univ F)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma codes_are_sets : ∀ a : Code,
    edgeSet a ⊆ Finset.Icc 1 9 ∧ (edgeSet a).card = 3 := by
  decide

/-- A strictly decreasing key of the underlying set, proving no code collisions. -/
def key (a : Code) : ℕ :=
  (edgeSet a).sum (fun v => 2^(9-v))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma key_strictAnti : StrictAnti key := by
  rw [Fin.strictAnti_iff_succ_lt]
  decide

lemma codes_injective : Function.Injective edgeSet := by
  intro a b hab
  apply key_strictAnti.injective
  simp only [key, hab]

end RankThree

end EMCSmallKernelCertificate
