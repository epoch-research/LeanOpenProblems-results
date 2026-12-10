import FormalConjecturesUtil

/-!
A finite-exponent Erdős--Rado bound via the usual end-homogeneous sequence argument.
We use the type of well-founded Skolem terms instead of an explicit cardinal bound
for the hull.  Cantor's theorem supplies a point outside the hull.
-/

namespace Erdos595.ER

universe u

noncomputable section

section EndHomogeneous

variable (A C : Type u) [LinearOrder A]

private abbrev Pred (i : A) := {j : A // j < i}

/-- A term naming a witness for a realizable complete last-point color profile. -/
private inductive Term : Type u
  | node (i : A) (p : Finset (Pred A i) → C) (arg : Pred A i → Term) : Term

private abbrev Host := Set (Term A C)

variable {A C}

private def ProfileRealized (d : Finset (Host A C) → C) {i : A}
    (v : Pred A i → Host A C) (p : Finset (Pred A i) → C) (x : Host A C) : Prop :=
  letI := Classical.decEq (Host A C)
  (∀ j, x ≠ v j) ∧ ∀ s : Finset (Pred A i), d (insert x (s.image v)) = p s

private def ev (d : Finset (Host A C) → C) : Term A C → Host A C
  | .node _ p arg => Classical.epsilon (ProfileRealized d (fun j => ev d (arg j)) p)

private def build [WellFoundedLT A] (d : Finset (Host A C) → C) (x : Host A C) : A → Term A C :=
  letI := Classical.decEq (Host A C)
  wellFounded_lt.fix (fun i r =>
    let arg := fun j : Pred A i => r j.1 j.2
    Term.node i (fun s => d (insert x (s.image (fun j => ev d (arg j))))) arg)

private def val [WellFoundedLT A] (d : Finset (Host A C) → C) (x : Host A C) (a : A) : Host A C :=
  ev d (build d x a)

private theorem val_spec [WellFoundedLT A] (d : Finset (Host A C) → C) (x : Host A C)
    (hx : ∀ t : Term A C, ev d t ≠ x) (a : A) :
    (∀ j : Pred A a, val d x a ≠ val d x j) ∧
      ∀ s : Finset (Pred A a),
        d (insert (val d x a) (s.image (fun j : Pred A a => val d x j.1))) =
          d (insert x (s.image (fun j : Pred A a => val d x j.1))) := by
  classical
  let arg := fun j : Pred A a => build d x j.1
  let v := fun j : Pred A a => ev d (arg j)
  let p := fun s : Finset (Pred A a) => d (insert x (s.image v))
  have hbuild : build d x a = Term.node a p arg := by
    unfold build
    rw [WellFounded.fix_eq]; rfl
  have hx' : ProfileRealized d v p x := ⟨fun j => (hx (arg j)).symm, fun _ => rfl⟩
  have hh := Classical.epsilon_spec (p := ProfileRealized d v p) ⟨x, hx'⟩
  have hval : val d x a = Classical.epsilon (ProfileRealized d v p) := by
    rw [val, hbuild, ev]
  rw [hval]
  exact hh

/-- Step up one exponent by adding a last point indistinguishable from a fixed
point `x` on all its predecessors. -/
private theorem endHomogeneous [WellFoundedLT A] (d : Finset (Host A C) → C) :
    ∃ (f : A ↪ Host A C) (g : Finset A → C),
      ∀ (a : A) (s : Finset A), (∀ b ∈ s, b < a) →
        d (insert (f a) (s.map f)) = g s := by
  classical
  have hns := Function.cantor_surjective (ev d)
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨x, hx⟩ := hns
  let v := val d x
  have key := val_spec d x hx
  have hinj : Function.Injective v := by
    intro i j hij
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((key j).1 ⟨i, h⟩ hij.symm)
    · exact h
    · exact False.elim ((key i).1 ⟨j, h⟩ hij)
  let f : A ↪ Host A C := ⟨v, hinj⟩
  refine ⟨f, fun s => d (insert x (s.map f)), ?_⟩
  intro a s hs
  let t := s.subtype (fun j => j < a)
  have ht : t.image (fun j => val d x j.1) = s.map f := by
    rw [← Finset.subtype_map_of_mem hs, Finset.map_map]
    exact (Finset.map_eq_image ((Function.Embedding.subtype (fun j => j < a)).trans f) t).symm
  have h := (key a).2 t
  rw [ht] at h
  exact h

end EndHomogeneous

/-- For any input and color types and any finite exponent, there is a host with
an Erdős--Rado partition relation for sets of that exponent. -/
theorem exists_partition (n : ℕ) (C S : Type u) :
    ∃ X : Type u, ∀ d : Finset X → C, ∃ (f : S ↪ X) (i : C),
      ∀ t : Finset S, t.card = n → d (t.map f) = i := by
  classical
  induction n with
  | zero =>
    refine ⟨S, fun d => ⟨Function.Embedding.refl S, d ∅, ?_⟩⟩
    intro t h
    simp [(Finset.card_eq_zero.mp h)]
  | succ n ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨o, wo⟩ := exists_wellFoundedLT A
    let _ := o
    let _ := wo
    refine ⟨Host A C, ?_⟩
    intro d
    obtain ⟨v, g, hg⟩ := endHomogeneous d
    obtain ⟨f, i, hi⟩ := hA g
    refine ⟨f.trans v, i, ?_⟩
    intro t ht
    have hne : (t.map f).Nonempty := Finset.card_ne_zero.mp (by simp [ht])
    let a := (t.map f).max' hne
    have ha : a ∈ t.map f := Finset.max'_mem _ _
    obtain ⟨b, hb, he⟩ := Finset.mem_map.mp ha
    let s := (t.erase b).map f
    have hs : ∀ z ∈ s, z < a := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      have hwb := Finset.mem_erase.mp hw
      refine lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_map.mpr ⟨w, hwb.2, rfl⟩)) ?_
      exact (fun q => hwb.1 (f.injective (q.trans he.symm)))
    have heq : t.map (f.trans v) = insert (v a) (s.map v) := by
      rw [← he, ← Finset.map_map, ← Finset.map_insert, ← Finset.map_insert]
      rw [Finset.insert_erase hb]
    rw [heq, hg _ _ hs]
    exact hi _ (by simpa [Finset.card_erase_of_mem hb] using congrArg Nat.pred ht)

end

end Erdos595.ER
#print axioms Erdos595.ER.exists_partition

namespace Erdos595.ER

universe u

/-- Ordered variant: a homogeneous embedded copy of any prescribed well-order. -/
theorem exists_ordered_partition (n : ℕ) (C S : Type u) [LinearOrder S] [WellFoundedLT S] :
    ∃ (X : Type u) (_ : LinearOrder X), WellFoundedLT X ∧
      ∀ d : Finset X → C, ∃ (f : S ↪o X) (i : C),
        ∀ t : Finset S, t.card = n → d (t.map f.toEmbedding) = i := by
  classical
  obtain ⟨X, hX⟩ := exists_partition n C (Set S)
  obtain ⟨lo, wo⟩ := exists_wellFoundedLT X
  let _ := lo
  let _ := wo
  refine ⟨X, lo, wo, ?_⟩
  intro d
  obtain ⟨f, i, hf⟩ := hX d
  let r := InvImage (fun x y : X => x < y) f
  let h : r ↪r (fun x y : X => x < y) := RelEmbedding.preimage f _
  let _ : IsWellOrder _ r := h.isWellOrder
  cases InitialSeg.total (fun s t : S => s < t) r with
  | inl g =>
    let e := g.toRelEmbedding.toEmbedding.trans f
    have he : StrictMono e := fun _ _ hst => g.map_rel_iff.mpr hst
    refine ⟨OrderEmbedding.ofStrictMono e he, i, ?_⟩
    intro t ht
    change d (t.map e) = i
    rw [show t.map e = (t.map g.toRelEmbedding.toEmbedding).map f by rw [Finset.map_map]]
    exact hf _ (by simpa using ht)
  | inr g => exact False.elim (Function.cantor_injective g g.toRelEmbedding.injective)

end Erdos595.ER

namespace Erdos595.ER

universe u

/-- Ordered partition relation stated directly for colorings of increasing tuples. -/
theorem exists_tuple_partition (n : ℕ) (C S : Type u) [Nonempty C] [LinearOrder S]
    [WellFoundedLT S] : ∃ (X : Type u) (_ : LinearOrder X), WellFoundedLT X ∧
      ∀ d : (Fin n ↪o X) → C, ∃ (f : S ↪o X) (i : C),
        ∀ t : Fin n ↪o S, d (t.trans f) = i := by
  classical
  obtain ⟨X, lo, wo, hX⟩ := exists_ordered_partition n C S
  let _ := lo
  refine ⟨X, lo, wo, ?_⟩
  intro d
  let c : Finset X → C := fun s => if h : s.card = n then d (s.orderEmbOfFin h)
    else Classical.choice ‹Nonempty C›
  obtain ⟨f, i, hf⟩ := hX c
  refine ⟨f, i, ?_⟩
  intro t
  let s := Finset.univ.map t.toEmbedding
  have hs : s.card = n := by simp [s]
  have hs' : (s.map f.toEmbedding).card = n := by simpa using hs
  have h := hf s hs
  simp only [c, dif_pos hs'] at h
  rw [show t.trans f = (s.map f.toEmbedding).orderEmbOfFin hs' from
    Finset.orderEmbOfFin_unique' _ (fun j => Finset.mem_map.mpr
      ⟨t j, Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩, rfl⟩)]
  exact h

end Erdos595.ER
