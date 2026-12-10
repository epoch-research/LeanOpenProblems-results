import Submission.E713.PLBRows

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Move the partial permutation matchings from the vertex index set to the
finset of translations required by `Repair.exists_repair`. -/
noncomputable section
open scoped Classical
open Erdos713Partial.Prism.Repair
namespace Erdos713Partial.Prism.PLB

private def imageEquiv {A B : Type} [Fintype A] (f : A ↪ B) : A ≃ (Finset.univ.map f : Finset B) :=
  Equiv.ofBijective (fun a ↦ ⟨f a, Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ eq ↦ f.injective (Subtype.ext_iff.mp eq), fun s ↦ by
      obtain ⟨a,_,ha⟩ := Finset.mem_map.mp s.property
      exact ⟨a, Subtype.ext ha⟩⟩

private lemma partial_of_embeddings {P A : Type} [Group P] [Fintype A] {D : BiDist P}
    {S : Finset P} {δ : ℝ} {g : P} (u v : A ↪ ↥S)
    (size : (1-δ)*(S.card : ℝ) ≤ Nat.card A)
    (close : ∀ a, D.d (g*(u a : P)) (v a : P) ≤ δ) : PartialMatch D S g δ := by
  let e := imageEquiv u
  refine ⟨Finset.univ.map u, e.symm.toEmbedding.trans v, ?_, ?_⟩
  · simpa [Nat.card_eq_fintype_card] using size
  · intro s; obtain ⟨a,rfl⟩ := e.surjective s
    change D.d (g * (u a : P)) (v (e.symm (e a)) : P) ≤ δ
    rw [e.symm_apply_apply]; exact close a

/-- Finite repair, with the label embedding indexed by *retained vertices*.
All close triples of retained rows, not just the matched ones, are preserved. -/
lemma repaired_rows {X : Type} [Fintype X] [Nonempty X] {t : Table X} {b : Base X}
    {I : Finset X} {ε θ δ : ℝ} (B : Budget t b I ε θ δ) :
    ∃ (K : Type) (_ : Group K) (_ : Fintype K) (φ : ↥I ↪ K),
      I.card ≤ Nat.card K ∧ (Nat.card K : ℝ) ≤ I.card / (1-2*δ) ∧
      ∀ x y z : I, (hamming X).d (perm t b x * perm t b y) (perm t b z) ≤ δ → φ x * φ y = φ z := by
  let P := perm t b
  let f : ↥I ↪ Equiv.Perm X := ⟨fun x ↦ P x, fun x y eq ↦ Subtype.ext (B.inj x.2 y.2 eq)⟩
  let S := Finset.univ.map f
  let e : ↥I ≃ ↥S := imageEquiv f
  have hcard : S.card = I.card := by simp [S]
  have hne : S.Nonempty := by rw [← Finset.card_pos, hcard]; exact B.nonempty.card_pos
  have sep (s s' : S) (ne : s ≠ s') : 1-δ ≤ (hamming X).d (s : Equiv.Perm X) s' := by
    obtain ⟨x,rfl⟩ := e.surjective s; obtain ⟨y,rfl⟩ := e.surjective s'
    exact B.separation x.2 y.2 (fun eq ↦ ne (congrArg e (Subtype.ext eq)))
  have rows (s : S) : PartialMatch (hamming X) S (s : Equiv.Perm X) δ := by
    obtain ⟨x,rfl⟩ := e.surjective s
    let A := {y // Live t b I ε x y}
    let input : A ↪ ↥I := ⟨fun y ↦ ⟨y.1,y.2.1⟩, fun _ _ eq ↦ Subtype.ext (congrArg (fun z : ↥I ↦ (z : X)) eq)⟩
    let output : A ↪ ↥I := ⟨fun y ↦ ⟨P x y.1,y.2.2.1⟩, fun _ _ eq ↦ Subtype.ext ((P x).injective (Subtype.ext_iff.mp eq))⟩
    apply partial_of_embeddings (input.trans e.toEmbedding) (output.trans e.toEmbedding)
    · rw [hcard]; exact B.live_size x.2
    · intro a; exact a.2.2.2.xy.trans B.close
  obtain ⟨K,grp,fin,φ,hlo,hhi,hm⟩ := exists_repair (hamming X) S δ hne B.small sep rows
  rw [hcard] at hlo hhi
  exact ⟨K,grp,fin,e.toEmbedding.trans φ,hlo,hhi, fun x y z ↦ hm (e x) (e y) (e z)⟩

end Erdos713Partial.Prism.PLB
