import Submission.Flag7CatalogComplete

/-!
# Uniqueness of the seven-vertex graph catalog

A permutation-invariant multiset of neighborhood-degree codes distinguishes
all 107 entries. The table of codes is untrusted: Lean evaluates it on the
actual catalog and checks that its entries are pairwise distinct. Together with
`covers7`, this gives a complete and duplicate-free catalog of triangle-free
graphs on seven positions, independently of any external graph generator.
-/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace FiniteFlagAlgebra.Flag7CatalogUnique
open Finset FiniteFlagAlgebra.Flag7Catalog
open scoped BigOperators

/-- Vertex degree, computed from the adjacency table. -/
def degree {n : ℕ} (G : Graph n) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if G i j then 1 else 0

/-- Encode the multiset of the degrees of a vertex’s neighbors. -/
def vertexCode {n : ℕ} (G : Graph n) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if G i j then 8 ^ degree G j else 0

/-- The multiset of all neighborhood-degree codes is an isomorphism invariant. -/
def signature {n : ℕ} (G : Graph n) : Multiset ℕ :=
  (List.ofFn (vertexCode G) : Multiset ℕ)

theorem degree_iso {n : ℕ} (G H : Graph n) (σ : Equiv.Perm (Fin n))
    (h : ∀ i j, G i j = H (σ i) (σ j)) (i : Fin n) :
    degree G i = degree H (σ i) := by
  unfold degree
  calc
    (∑ j, if G i j then 1 else 0) = ∑ j, if H (σ i) (σ j) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [h i j]
    _ = ∑ j, if H (σ i) j then 1 else 0 :=
      Equiv.sum_comp σ (fun j => if H (σ i) j then 1 else 0)

theorem vertexCode_iso {n : ℕ} (G H : Graph n) (σ : Equiv.Perm (Fin n))
    (h : ∀ i j, G i j = H (σ i) (σ j)) (i : Fin n) :
    vertexCode G i = vertexCode H (σ i) := by
  unfold vertexCode
  calc
    (∑ j, if G i j then 8 ^ degree G j else 0) =
      ∑ j, if H (σ i) (σ j) then 8 ^ degree H (σ j) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [h i j, degree_iso G H σ h j]
    _ = ∑ j, if H (σ i) j then 8 ^ degree H j else 0 :=
      Equiv.sum_comp σ (fun j => if H (σ i) j then 8 ^ degree H j else 0)

theorem signature_iso {n : ℕ} (G H : Graph n) (h : Iso G H) :
    signature G = signature H := by
  obtain ⟨σ, hσ⟩ := h
  unfold signature
  have hf : vertexCode G = vertexCode H ∘ σ := by
    funext i
    exact vertexCode_iso G H σ hσ i
  rw [hf]
  exact Quot.sound (σ.ofFn_comp_perm (vertexCode H))

/-- A table of candidate isomorphism invariants. -/
def candidates : Fin 107 → Multiset ℕ := ![
  ([0, 0, 0, 0, 0, 0, 0] : Multiset ℕ),
  ([0, 0, 0, 0, 0, 8, 8] : Multiset ℕ),
  ([0, 0, 0, 0, 16, 64, 64] : Multiset ℕ),
  ([0, 0, 0, 24, 512, 512, 512] : Multiset ℕ),
  ([0, 0, 32, 4096, 4096, 4096, 4096] : Multiset ℕ),
  ([0, 40, 32768, 32768, 32768, 32768, 32768] : Multiset ℕ),
  ([48, 262144, 262144, 262144, 262144, 262144, 262144] : Multiset ℕ),
  ([0, 0, 0, 8, 8, 8, 8] : Multiset ℕ),
  ([0, 0, 0, 64, 64, 72, 72] : Multiset ℕ),
  ([0, 0, 8, 8, 16, 64, 64] : Multiset ℕ),
  ([0, 0, 64, 80, 512, 512, 520] : Multiset ℕ),
  ([0, 8, 8, 24, 512, 512, 512] : Multiset ℕ),
  ([0, 64, 88, 4096, 4096, 4096, 4104] : Multiset ℕ),
  ([8, 8, 32, 4096, 4096, 4096, 4096] : Multiset ℕ),
  ([64, 96, 32768, 32768, 32768, 32768, 32776] : Multiset ℕ),
  ([0, 0, 0, 128, 128, 128, 128] : Multiset ℕ),
  ([0, 0, 128, 136, 512, 576, 576] : Multiset ℕ),
  ([0, 16, 16, 64, 64, 64, 64] : Multiset ℕ),
  ([0, 64, 72, 80, 512, 512, 576] : Multiset ℕ),
  ([0, 128, 144, 4096, 4096, 4160, 4160] : Multiset ℕ),
  ([16, 24, 64, 64, 512, 512, 512] : Multiset ℕ),
  ([64, 72, 88, 4096, 4096, 4096, 4160] : Multiset ℕ),
  ([128, 152, 32768, 32768, 32768, 32832, 32832] : Multiset ℕ),
  ([0, 512, 512, 512, 512, 528, 528] : Multiset ℕ),
  ([512, 512, 536, 4096, 4096, 4096, 4112] : Multiset ℕ),
  ([0, 0, 192, 192, 1024, 1024, 1024] : Multiset ℕ),
  ([0, 136, 136, 512, 512, 1024, 1024] : Multiset ℕ),
  ([0, 192, 200, 4096, 4608, 4608, 4608] : Multiset ℕ),
  ([80, 80, 512, 512, 512, 512, 1024] : Multiset ℕ),
  ([136, 144, 512, 4096, 4096, 4608, 4608] : Multiset ℕ),
  ([192, 208, 32768, 32768, 33280, 33280, 33280] : Multiset ℕ),
  ([0, 256, 256, 8192, 8192, 8192, 8192] : Multiset ℕ),
  ([200, 200, 4096, 4096, 8192, 8192, 8192] : Multiset ℕ),
  ([256, 264, 32768, 36864, 36864, 36864, 36864] : Multiset ℕ),
  ([320, 320, 65536, 65536, 65536, 65536, 65536] : Multiset ℕ),
  ([0, 0, 64, 64, 72, 72, 128] : Multiset ℕ),
  ([0, 8, 8, 8, 8, 8, 8] : Multiset ℕ),
  ([0, 8, 8, 64, 64, 72, 72] : Multiset ℕ),
  ([0, 64, 64, 136, 512, 520, 520] : Multiset ℕ),
  ([8, 8, 8, 8, 16, 64, 64] : Multiset ℕ),
  ([8, 8, 64, 80, 512, 512, 520] : Multiset ℕ),
  ([64, 64, 144, 4096, 4096, 4104, 4104] : Multiset ℕ),
  ([0, 512, 512, 576, 576, 584, 584] : Multiset ℕ),
  ([64, 72, 80, 128, 512, 512, 576] : Multiset ℕ),
  ([512, 576, 592, 4096, 4096, 4160, 4168] : Multiset ℕ),
  ([0, 0, 128, 128, 128, 128, 128] : Multiset ℕ),
  ([0, 128, 128, 136, 512, 576, 576] : Multiset ℕ),
  ([128, 128, 144, 4096, 4096, 4160, 4160] : Multiset ℕ),
  ([0, 64, 64, 72, 72, 128, 128] : Multiset ℕ),
  ([0, 8, 8, 128, 128, 128, 128] : Multiset ℕ),
  ([0, 64, 128, 192, 520, 576, 576] : Multiset ℕ),
  ([16, 64, 64, 64, 64, 72, 72] : Multiset ℕ),
  ([64, 64, 72, 136, 512, 520, 576] : Multiset ℕ),
  ([8, 8, 128, 136, 512, 576, 576] : Multiset ℕ),
  ([64, 128, 200, 4096, 4104, 4160, 4160] : Multiset ℕ),
  ([64, 512, 512, 512, 520, 528, 584] : Multiset ℕ),
  ([512, 640, 648, 4096, 4608, 4608, 4616] : Multiset ℕ),
  ([0, 192, 192, 576, 576, 1024, 1024] : Multiset ℕ),
  ([136, 136, 512, 512, 576, 576, 1024] : Multiset ℕ),
  ([192, 200, 576, 4096, 4160, 4608, 4608] : Multiset ℕ),
  ([64, 136, 192, 512, 520, 1024, 1024] : Multiset ℕ),
  ([8, 8, 192, 192, 1024, 1024, 1024] : Multiset ℕ),
  ([64, 192, 256, 4104, 4608, 4608, 4608] : Multiset ℕ),
  ([512, 704, 704, 8192, 8192, 8192, 8200] : Multiset ℕ),
  ([256, 256, 4160, 4160, 8192, 8192, 8192] : Multiset ℕ),
  ([0, 512, 640, 640, 1024, 1024, 1032] : Multiset ℕ),
  ([1024, 1024, 1040, 4096, 4096, 4224, 4224] : Multiset ℕ),
  ([0, 128, 128, 128, 128, 128, 128] : Multiset ℕ),
  ([0, 576, 576, 576, 576, 640, 640] : Multiset ℕ),
  ([128, 128, 128, 136, 512, 576, 576] : Multiset ℕ),
  ([576, 576, 648, 4096, 4160, 4160, 4224] : Multiset ℕ),
  ([128, 512, 512, 576, 576, 584, 584] : Multiset ℕ),
  ([512, 512, 512, 584, 584, 1024, 1032] : Multiset ℕ),
  ([0, 1024, 1024, 1088, 1088, 1088, 1088] : Multiset ℕ),
  ([512, 512, 1024, 1032, 1032, 1088, 1088] : Multiset ℕ),
  ([1024, 1088, 1096, 4096, 4608, 4672, 4672] : Multiset ℕ),
  ([16, 64, 64, 128, 128, 128, 128] : Multiset ℕ),
  ([64, 72, 128, 192, 576, 576, 576] : Multiset ℕ),
  ([128, 128, 256, 4160, 4160, 4160, 4160] : Multiset ℕ),
  ([128, 512, 512, 528, 576, 576, 640] : Multiset ℕ),
  ([128, 192, 192, 576, 576, 1024, 1024] : Multiset ℕ),
  ([576, 640, 704, 4160, 4608, 4608, 4672] : Multiset ℕ),
  ([192, 512, 584, 640, 1024, 1024, 1024] : Multiset ℕ),
  ([1024, 1152, 1152, 8192, 8192, 8256, 8256] : Multiset ℕ),
  ([256, 640, 640, 4608, 4608, 4608, 4608] : Multiset ℕ),
  ([0, 1536, 1536, 1536, 1536, 1536, 1536] : Multiset ℕ),
  ([1536, 1536, 1544, 4096, 5120, 5120, 5120] : Multiset ℕ),
  ([1088, 1088, 1152, 4608, 4608, 5120, 5120] : Multiset ℕ),
  ([1536, 1600, 1600, 8192, 8704, 8704, 8704] : Multiset ℕ),
  ([2048, 2048, 2048, 12288, 12288, 12288, 12288] : Multiset ℕ),
  ([8, 8, 64, 64, 72, 72, 128] : Multiset ℕ),
  ([64, 64, 64, 192, 520, 520, 520] : Multiset ℕ),
  ([64, 64, 72, 72, 128, 128, 128] : Multiset ℕ),
  ([64, 512, 520, 576, 576, 584, 640] : Multiset ℕ),
  ([8, 8, 128, 128, 128, 128, 128] : Multiset ℕ),
  ([64, 128, 128, 192, 520, 576, 576] : Multiset ℕ),
  ([192, 192, 576, 576, 576, 576, 1024] : Multiset ℕ),
  ([512, 576, 576, 584, 640, 1024, 1088] : Multiset ℕ),
  ([128, 128, 128, 128, 128, 128, 128] : Multiset ℕ),
  ([128, 576, 576, 576, 576, 640, 640] : Multiset ℕ),
  ([512, 576, 576, 640, 640, 1024, 1032] : Multiset ℕ),
  ([640, 640, 1024, 1024, 1024, 1088, 1088] : Multiset ℕ),
  ([64, 520, 640, 640, 1024, 1024, 1088] : Multiset ℕ),
  ([512, 1024, 1032, 1088, 1088, 1536, 1536] : Multiset ℕ),
  ([576, 576, 1024, 1088, 1088, 1088, 1088] : Multiset ℕ),
  ([1024, 1088, 1088, 1536, 1536, 1536, 1536] : Multiset ℕ),
  ([640, 640, 640, 1024, 1024, 1024, 1536] : Multiset ℕ)]

/-- The table exactly evaluates the graph invariants, by kernel reduction. -/
theorem candidates_valid : ∀ i : Fin 107, signature (reps7 i) = candidates i := by
  intro i
  fin_cases i <;> decide +kernel

/-- All 107 graph signatures are distinct. -/
theorem candidates_nodup : (List.ofFn candidates).Nodup := by
  decide +kernel

theorem candidates_injective : Function.Injective candidates :=
  List.nodup_ofFn.mp candidates_nodup

/-- Distinct catalog entries cannot be isomorphic. -/
theorem reps7_iso_iff_eq (i j : Fin 107) : Iso (reps7 i) (reps7 j) ↔ i = j := by
  constructor
  · intro h
    apply candidates_injective
    rw [← candidates_valid i, ← candidates_valid j]
    exact signature_iso _ _ h
  · rintro rfl
    exact ⟨Equiv.refl _, fun _ _ => rfl⟩
/-- Every explicit catalog representative is simple. -/
theorem reps7_simple (i : Fin 107) : Simple (reps7 i) :=
  graphOfCode_simple 7 (codes7 i)

/-- Every explicit catalog representative is triangle-free. -/
theorem reps7_triangleFree : ∀ i : Fin 107, TriangleFree (reps7 i) := by
  intro i
  unfold TriangleFree
  fin_cases i <;> decide +kernel

/-- Isomorphism is symmetric, with the inverse permutation as witness. -/
theorem iso_symm {n : ℕ} {G H : Graph n} (h : Iso G H) : Iso H G := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, ?_⟩
  intro i j
  simpa using (hσ (σ.symm i) (σ.symm j)).symm

/-- Every simple triangle-free seven-vertex graph is isomorphic to exactly
one representative. -/
theorem unique_cover (G : Graph 7) (hs : Simple G) (ht : TriangleFree G) :
    ∃! i : Fin 107, Iso G (reps7 i) := by
  obtain ⟨i, hi⟩ := covers7 G hs ht
  refine ⟨i, hi, ?_⟩
  intro j hj
  exact (reps7_iso_iff_eq j i).mp (iso_trans (iso_symm hj) hi)

end FiniteFlagAlgebra.Flag7CatalogUnique
