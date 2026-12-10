import FormalConjecturesUtil

/-!
# Ordered Erdős–Rado thinning for pairs

For a prescribed well-order `Θ` and palette `K`, the source ordinal can be chosen
before the coloring. Two end-homogeneous thinnings suffice, in arities one and zero.
-/

namespace Erdos595ER

universe u

open Cardinal

noncomputable section

section Construction

variable {Θ A K : Type u} {n : ℕ}
variable [LinearOrder Θ] [WellFoundedLT Θ] [LinearOrder A] [WellFoundedLT A]

/-- Points strictly above the displayed history, with the specified colors on that history. -/
private def candidates {B : Type u} (d : (Fin n → A) → A → K) (s : B → A)
    (p : (Fin n → B) → K) : Set A :=
  {a | (∀ j, s j < a) ∧ ∀ q, d (s ∘ q) a = p q}

section

variable [Nonempty A]

private def pick (S : Set A) : A := by
  classical
  exact if h : S.Nonempty then wellFounded_lt.min S h else Classical.choice ‹Nonempty A›

private theorem pick_le {S : Set A} {a : A} (h : a ∈ S) : pick S ≤ a := by
  rw [pick, dif_pos ⟨a, h⟩]
  exact wellFounded_lt.min_le h

private theorem pick_mem {S : Set A} (h : S.Nonempty) : pick S ∈ S := by
  rw [pick, dif_pos h]
  exact wellFounded_lt.min_mem _ _

/-- Try to approximate `z`, choosing the least candidate at each stage. What happens
on an empty candidate set is irrelevant, but the default must not depend on `z`. -/
private def path (d : (Fin n → A) → A → K) (z : A) : Θ → A :=
  WellFoundedLT.fix fun i prev =>
    let s := fun j : Set.Iio i => prev j.1 j.2
    pick (candidates d s (fun q => d (s ∘ q) z))

private def trace (d : (Fin n → A) → A → K) (z : A) (q : Fin n → Θ) : K :=
  d (path d z ∘ q) z

private def stage (d : (Fin n → A) → A → K) (z : A) (i : Θ) : Set A :=
  candidates d (fun j : Set.Iio i => path d z j.1)
    (fun q => trace d z (fun t => (q t).1))

private theorem path_step (d : (Fin n → A) → A → K) (z : A) (i : Θ) :
    path d z i = pick (stage d z i) :=
  WellFoundedLT.fix_eq _ i

/-- Once the full color profile is fixed, the sequence no longer depends on the master. -/
private theorem path_eq_of_trace_eq (d : (Fin n → A) → A → K) {z w : A}
    (h : trace (Θ := Θ) d z = trace d w) : path (Θ := Θ) d z = path d w := by
  funext i
  apply WellFoundedLT.induction i
  intro i ih
  have hs : (fun j : Set.Iio i => path d z j.1) = (fun j : Set.Iio i => path d w j.1) :=
    funext fun j => ih j.1 j.2
  rw [path_step d z i, path_step d w i]
  unfold stage
  rw [hs, h]

private theorem exists_master (hsize : #(((Fin n → Θ) → K) × Θ) < #A)
    (d : (Fin n → A) → A → K) : ∃ z : A, ∀ i : Θ, path d z i ≠ z := by
  classical
  by_contra! hits
  choose idx hi using hits
  let code (z : A) := (trace (Θ := Θ) d z, idx z)
  have hinj : Function.Injective code := by
    intro z w hzw
    have ht : trace (Θ := Θ) d z = trace d w := congrArg Prod.fst hzw
    have he : idx z = idx w := congrArg Prod.snd hzw
    calc
      z = path d z (idx z) := (hi z).symm
      _ = path d w (idx w) := by rw [path_eq_of_trace_eq d ht, he]
      _ = w := hi w
  exact hsize.not_ge (Cardinal.mk_le_of_injective hinj)

end

/-- **End-homogeneity** in any sufficiently large well-order. Each tuple of earlier
points has the same color at the next selected point as at the common master `z`.
No ordering or distinctness assumption on the entries of the earlier tuple is needed. -/
theorem endHomogeneous_of_lt (hsize : #(((Fin n → Θ) → K) × Θ) < #A)
    (d : (Fin n → A) → A → K) :
    ∃ (e : Θ ↪o A) (z : A), (∀ i, e i < z) ∧
      ∀ (i : Θ) (q : Fin n → Θ), (∀ t, q t < i) →
        d (fun t => e (q t)) (e i) = d (fun t => e (q t)) z := by
  have : Nonempty A := Cardinal.mk_ne_zero_iff.mp (lt_of_le_of_lt zero_le hsize).ne'
  obtain ⟨z, hz⟩ := exists_master hsize d
  have good (i : Θ) : path d z i < z ∧ path d z i ∈ stage d z i := by
    apply WellFoundedLT.induction i
    intro i ih
    have hm : z ∈ stage d z i := ⟨fun j => (ih j.1 j.2).1, fun _ => rfl⟩
    refine ⟨lt_of_le_of_ne ?_ (hz i), ?_⟩
    · rw [path_step d z i]
      exact pick_le hm
    · rw [path_step d z i]
      exact pick_mem ⟨z, hm⟩
  have hs : StrictMono (path (Θ := Θ) d z) := fun _ j hij => (good j).2.1 ⟨_, hij⟩
  refine ⟨OrderEmbedding.ofStrictMono _ hs, z, fun i => (good i).1, ?_⟩
  intro i q hq
  exact (good i).2.2 (fun t => ⟨q t, hq t⟩)

end Construction

/-- A source ordinal for one step of end-homogeneous thinning. -/
def endOrdinal (n : ℕ) (Θ K : Type u) : Ordinal.{u} :=
  (Order.succ #(((Fin n → Θ) → K) × Θ)).ord

/-- The explicit-source form of `endHomogeneous_of_lt`. -/
theorem endHomogeneous (n : ℕ) (Θ K : Type u) [LinearOrder Θ] [WellFoundedLT Θ]
    (d : (Fin n → (endOrdinal n Θ K).ToType) → (endOrdinal n Θ K).ToType → K) :
    ∃ (e : Θ ↪o (endOrdinal n Θ K).ToType) (z : (endOrdinal n Θ K).ToType),
      (∀ i, e i < z) ∧ ∀ (i : Θ) (q : Fin n → Θ), (∀ t, q t < i) →
        d (fun t => e (q t)) (e i) = d (fun t => e (q t)) z := by
  apply endHomogeneous_of_lt _ d
  rw [endOrdinal, Cardinal.mk_ord_toType]
  exact Order.lt_succ _

/-- Every pair coloring of this source is homogeneous on an increasing copy of `Θ`. -/
theorem exists_pairs (Θ K : Type u) [LinearOrder Θ] [WellFoundedLT Θ] :
    ∃ a : Ordinal.{u}, ∀ d : a.ToType → a.ToType → K,
      ∃ (e : Θ ↪o a.ToType) (k : K), ∀ i j : Θ, i < j → d (e i) (e j) = k := by
  let B := (endOrdinal 0 Θ K).ToType
  refine ⟨endOrdinal 1 B K, ?_⟩
  intro d
  obtain ⟨v, z, _, hv⟩ := endHomogeneous 1 B K (fun q x => d (q 0) x)
  obtain ⟨w, y, _, hw⟩ := endHomogeneous 0 Θ K (fun _ j => d (v j) z)
  refine ⟨w.comp v, d (v y) z, ?_⟩
  intro i j hij
  exact (hv (w j) (fun _ => w i) (fun _ => w.strictMono hij)).trans
    (hw i Fin.elim0 (fun t => Fin.elim0 t))

end

end Erdos595ER
