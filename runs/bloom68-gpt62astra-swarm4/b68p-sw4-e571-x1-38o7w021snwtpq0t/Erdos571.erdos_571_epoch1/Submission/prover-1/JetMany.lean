import Submission.Pattern

/-!
# Many stationary jets from a disjoint packing

The uniform bound for regular zeros limits the number of copies without a nonzero
stationary direction. On the remaining copies, the directions can be scaled independently.
-/

namespace Erdos571

/-- Scalar multiplication commutes with reading a motion, since fixed coordinates have motion zero. -/
@[simp] theorem jetMotion_smul {A J V K : Type*} [Zero K] [SMulZeroClass A K]
    (s : J → V ⊕ K) (a : A) (h : V → K) : jetMotion s (a • h) = a • jetMotion s h := by
  funext j
  cases hs : s j <;> simp [jetMotion, hs]

namespace Pattern

open MvPolynomial

variable {R U E K : Type*} (T : Pattern R U E)

/-- One internal vertex suffices to distinguish the placements of different copies. -/
private theorem injective_copies_of_pack {L : Type*} [Nonempty U] {r : R → E → K}
    {x : L → U × E → K} (hx : Function.Injective (pack r x)) : Function.Injective x := by
  obtain ⟨u⟩ := ‹Nonempty U›
  intro l m he
  have h : pack r x (.inr (l, u)) = pack r x (.inr (m, u)) :=
    funext fun e => congrFun he (u, e)
  exact congrArg Prod.fst (Sum.inr.inj (hx h))

/-- Passing to a subfamily of copies preserves disjointness, including from the roots. -/
private theorem injective_pack_reindex {L M : Type*} {r : R → E → K} {x : L → U × E → K}
    (hx : Function.Injective (pack r x)) (f : M ↪ L) : Function.Injective (pack r (x ∘ f)) := by
  have he : pack r (x ∘ f) = pack r x ∘ Sum.map id (Prod.map f id) := by
    funext z
    cases z <;> rfl
  rw [he]
  exact hx.comp (Function.injective_id.sumMap (f.injective.prodMap Function.injective_id))

/-- Removing the regular copies leaves enough singular copies for one jet witness. -/
private theorem nonempty_jetWitness_of_many_hits [Fintype U] [Nonempty U] [Fintype E]
    [Field K] [Fintype K] {L : Type*} [Fintype L] {k D : ℕ} {r : R → E → K}
    {x : L → U × E → K} {P : U → restrictTotalDegree (Bool × E) K D} {v : U → K}
    (hx : Function.Injective (pack r x)) (hit : T.Hits D r x P v)
    (hsize : (1 + Fintype.card (U × E) * D) ^ Fintype.card (U × E) + k ≤ Fintype.card L) :
    Nonempty (T.JetWitness k D r P v) := by
  classical
  let s (ie : U × E) := T.subs r ie.2
  let Q (ie : U × E) := (P ie.1).val - C (v ie.1)
  have hD (ie : U × E) : (Q ie).totalDegree ≤ D :=
    (totalDegree_sub_C_le _ _).trans ((mem_restrictTotalDegree _ _ _).1 (P ie.1).property)
  let regular (l : L) := ∀ h : U × E → K,
    (∀ i e, directionalEval (T.pt r (x l) e) (T.motion r h e) (P i).val = 0) → h = 0
  have hbound := card_regular_good_solutions_le s Q D hD
  simp only [s, Q, Prod.forall, map_sub, eval_C, sub_eq_zero, directionalEval_sub,
    directionalEval_C, sub_zero] at hbound
  have hreg : Fintype.card {l // regular l} ≤
      (1 + Fintype.card (U × E) * D) ^ Fintype.card (U × E) := by
    rw [← Nat.card_eq_fintype_card]
    refine le_trans ?_ hbound
    exact Nat.card_le_card_of_injective
      (fun l : {l // regular l} => ⟨x l, fun i e => hit i l e, l.property⟩)
      (fun _ _ he => Subtype.ext (injective_copies_of_pack hx (congrArg Subtype.val he)))
  have hsing : Fintype.card (Fin k) ≤ Fintype.card {l // ¬ regular l} := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hsing
  let f : Fin k ↪ L := j.trans (Function.Embedding.subtype _)
  have tangent (l : Fin k) : ∃ h : U × E → K,
      (∀ i e, directionalEval (T.pt r (x (f l)) e) (T.motion r h e) (P i).val = 0) ∧ h ≠ 0 := by
    have hn : ¬ regular (f l) := (j l).property
    obtain ⟨h, hh⟩ := not_forall.mp hn
    exact ⟨h, Classical.not_imp.mp hh⟩
  choose h hd hn using tangent
  exact ⟨⟨(x ∘ f, h), injective_pack_reindex hx f,
    ⟨fun i l e => hit i (f l) e, fun i l e => hd l i e⟩, hn⟩⟩

/-- A bad packing larger than the regular-zero bound by `k` gives at least `(#K - 1)^k`
ordered jet witnesses, by independently scaling the `k` nonzero stationary directions. -/
theorem pow_le_card_jetWitness_of_bad [Fintype U] [Nonempty U] [Fintype E] [Field K] [Fintype K]
    (k D : ℕ) (r : R → E → K) (P : U → restrictTotalDegree (Bool × E) K D) (v : U → K) :
    let n := Fintype.card U * Fintype.card E
    let B := (1 + n * D) ^ n
    T.Bad (B + k) D r P v → (Fintype.card K - 1) ^ k ≤ Nat.card (T.JetWitness k D r P v) := by
  intro n B ⟨x, hx, hh⟩
  obtain ⟨⟨⟨y, h⟩, hy, ⟨hit, hd⟩, hn⟩⟩ := T.nonempty_jetWitness_of_many_hits (k := k) hx hh
    (by simp [B, n, Fintype.card_prod])
  let scale (a : Fin k → Kˣ) : T.JetWitness k D r P v := by
    refine ⟨(y, fun l => (a l : K) • h l), hy, ⟨hit, ?_⟩,
      fun l => smul_ne_zero (a l).ne_zero (hn l)⟩
    intro i l e
    simp only [motion, jetMotion_smul, directionalEval_smul_dir]
    rw [hd i l e, mul_zero]
  have inj : Function.Injective scale := by
    intro a b he
    funext l
    apply Units.ext
    exact smul_left_injective K (hn l) (congrArg (fun w : T.JetWitness k D r P v => w.val.2 l) he)
  calc
    _ = Nat.card (Fin k → Kˣ) := by
      rw [Nat.card_fun, Nat.card_units, Nat.card_eq_fintype_card (α := K), Nat.card_fin]
    _ ≤ _ := Nat.card_le_card_of_injective scale inj

end Pattern

end Erdos571
