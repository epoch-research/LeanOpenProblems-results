import Submission.Upper.CleanPaths

/-! Finite role-colouring by an explicit repair injection. -/
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper
open Finset Function
open scoped Classical

/-- A finite family of injectively indexed configurations admits a colouring
which realizes any prescribed role pattern on a `q^r` fraction of the family.
The proof is an actual finite counting argument: remember overwritten colours
while repairing each configuration, then inject into the coloured incidences. -/
theorem exists_many_prescribed_colors {A V : Type*} [DecidableEq A]
    [Fintype V] [DecidableEq V] (s : Finset A) (q r : ℕ) (hq : 0 < q)
    (v : A → Fin r ↪ V) (label : Fin r → Fin q) :
    ∃ c : V → Fin q, s.card ≤ q^r *
      (s.filter (fun a => ∀ i, c (v a i) = label i)).card := by
  classical
  let patch (a : A) (c : V → Fin q) (x : V) : Fin q :=
    if h : ∃ i, v a i = x then label h.choose else c x
  have patch_at (a : A) (c : V → Fin q) (i : Fin r) :
      patch a c (v a i) = label i := by
    dsimp [patch]
    rw [dif_pos ⟨i, rfl⟩]
    exact congrArg label ((v a).injective (Exists.choose_spec (p := fun j => v a j = v a i) ⟨i, rfl⟩))
  let S (c : V → Fin q) := s.filter (fun a => ∀ i, c (v a i) = label i)
  let f : s × (V → Fin q) → Σ c : V → Fin q, S c × (Fin r → Fin q) := fun z =>
    ⟨patch z.1.val z.2, ⟨⟨z.1.val, mem_filter.mpr ⟨z.1.property, patch_at _ _⟩⟩,
      fun i => z.2 (v z.1.val i)⟩⟩
  have hf : Injective f := by
    rintro ⟨a, c⟩ ⟨b, d⟩ he
    have hab : a = b := Subtype.ext (congrArg
      (fun z : Σ c : V → Fin q, S c × (Fin r → Fin q) => z.2.1.val) he)
    subst b
    have hp : patch a.val c = patch a.val d := congrArg Sigma.fst he
    have hl : (fun i => c (v a.val i)) = (fun i => d (v a.val i)) := congrArg
      (fun z : Σ c : V → Fin q, S c × (Fin r → Fin q) => z.2.2) he
    congr 1
    funext x
    by_cases hx : ∃ i, v a.val i = x
    · obtain ⟨i, rfl⟩ := hx
      exact congrFun hl i
    · have hh := congrFun hp x
      simpa only [patch, dif_neg hx] using hh
  let : Nonempty (V → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  obtain ⟨c, _, hc⟩ := (univ : Finset (V → Fin q)).exists_max_image
    (fun c => (S c).card) univ_nonempty
  refine ⟨c, ?_⟩
  have hcard := Fintype.card_le_of_injective f hf
  have hsum : (∑ d : V → Fin q, (S d).card * q^r) ≤
      Fintype.card (V → Fin q) * ((S c).card * q^r) := by
    calc
      _ ≤ ∑ _d : V → Fin q, (S c).card * q^r :=
        sum_le_sum fun d hd => Nat.mul_le_mul_right _ (hc d hd)
      _ = _ := by simp
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_sigma,
    Fintype.card_fun, Fintype.card_fin] at hcard
  simp only [Fintype.card_fun, Fintype.card_fin] at hsum
  have hh := hcard.trans hsum
  apply Nat.le_of_mul_le_mul_left (c := q ^ Fintype.card V) _ (pow_pos hq _)
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hh

end Erdos571.Upper
