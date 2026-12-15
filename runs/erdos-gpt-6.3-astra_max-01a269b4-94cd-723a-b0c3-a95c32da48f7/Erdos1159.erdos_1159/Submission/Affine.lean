import FormalConjecturesUtil

/-!
A family of functions whose pairwise differences are bijective gives a
projective plane. We take the dual orientation: an affine line (or the
line at infinity) of the usual model is a point of this plane.
-/

open Configuration

namespace Erdos1159.Affine

inductive Label (K : Type) where
  | pair (a b : K)
  | side (a : K)
  | tip
  deriving Fintype

open Label

variable {K : Type} [AddCommGroup K]

def On (f : K → K → K) : Label K → Label K → Prop
  | pair m b, pair x y => y = f m x + b
  | pair m _, side u => m = u
  | pair _ _, tip => False
  | side v, pair x _ => v = x
  | side _, side _ => False
  | side _, tip => True
  | tip, pair _ _ => False
  | tip, side _ => True
  | tip, tip => True

@[instance_reducible]
def incidence (f : K → K → K) : Membership (Label K) (Label K) :=
  ⟨fun l p => On f p l⟩

/-- The affine graph of one slice and any translate of a different
slice meet in exactly one point. -/
def DifferenceProperty (f : K → K → K) : Prop :=
  ∀ {m n : K}, m ≠ n → Function.Bijective (fun x => f m x - f n x)

variable (f : K → K → K)

private theorem pair_pair (hf : DifferenceProperty f) (m b n d : K)
    (h : pair m b ≠ pair n d) :
    ∃! l, On f (pair m b) l ∧ On f (pair n d) l := by
  by_cases e : m = n
  · subst n
    have hbd : b ≠ d := by intro he; exact h (congrArg (pair m) he)
    refine ⟨side m, ⟨rfl, rfl⟩, ?_⟩
    rintro (⟨x,y⟩|u|⟨⟩) ⟨h₁, h₂⟩
    · change y = f m x + b at h₁
      change y = f m x + d at h₂
      exact (hbd (add_left_cancel (h₁.symm.trans h₂))).elim
    · exact congrArg side (Eq.symm h₁)
    · exact False.elim h₁
  · obtain ⟨x, hx⟩ := (hf e).2 (d - b)
    change f m x - f n x = d - b at hx
    have hx' := sub_eq_sub_iff_add_eq_add.mp hx
    rw [add_comm d] at hx'
    refine ⟨pair x (f m x + b), ⟨rfl, hx'⟩, ?_⟩
    rintro (⟨z,y⟩|u|⟨⟩) ⟨h₁, h₂⟩
    · change y = f m z + b at h₁
      change y = f n z + d at h₂
      have hz : f m z - f n z = d - b := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm d, ← h₁, ← h₂]
      have hzx : z = x := (hf e).1 (hz.trans hx.symm)
      rw [h₁, hzx]
    · change m = u at h₁
      change n = u at h₂
      exact (e (h₁.trans h₂.symm)).elim
    · exact False.elim h₁

private theorem commonLine (hf : DifferenceProperty f) (p q : Label K) (h : p ≠ q) :
    ∃! l, On f p l ∧ On f q l := by
  cases p <;> cases q
  · exact pair_pair f hf _ _ _ _ h
  · rename_i m b x
    refine ⟨pair x (f m x + b), ⟨rfl, rfl⟩, ?_⟩
    intro l hl
    cases l <;> simp [On] at hl ⊢
    exact ⟨hl.2.symm, hl.1.trans (by rw [hl.2])⟩
  · rename_i m b
    refine ⟨side m, ⟨rfl, trivial⟩, ?_⟩
    intro l hl
    cases l <;> simp [On] at hl ⊢
    exact hl.symm
  · rename_i x m b
    refine ⟨pair x (f m x + b), ⟨rfl, rfl⟩, ?_⟩
    intro l hl
    cases l <;> simp [On] at hl ⊢
    exact ⟨hl.1.symm, hl.2.trans (by rw [hl.1])⟩
  · rename_i a b
    refine ⟨tip, ⟨trivial, trivial⟩, ?_⟩
    intro l hl
    cases l <;> simp [On] at hl ⊢
    exact (h (congrArg side (hl.1.trans hl.2.symm))).elim
  · refine ⟨tip, ⟨trivial, trivial⟩, ?_⟩
    intro l hl
    cases l <;> simp [On] at hl ⊢
  · rename_i m b
    refine ⟨side m, ⟨trivial, rfl⟩, ?_⟩
    intro l hl
    cases l <;> simp [On] at hl ⊢
    exact hl.symm
  · refine ⟨tip, ⟨trivial, trivial⟩, ?_⟩
    intro l hl
    cases l <;> simp [On] at hl ⊢
  · exact (h rfl).elim

variable [Nontrivial K] [Fintype K]

@[instance_reducible]
noncomputable def dualPlane (hf : DifferenceProperty f) :
    @ProjectivePlane (Label K) (Label K) (incidence f) := by
  letI := incidence f
  have ex (p q : Label K) (h : p ≠ q) : ∃! l, p ∈ l ∧ q ∈ l :=
    commonLine f hf p q h
  letI : HasLines (Label K) (Label K) := {
    exists_point := by
      intro l
      cases l with
      | pair x y => exact ⟨tip, id⟩
      | side a => exact ⟨side 0, id⟩
      | tip => exact ⟨pair 0 0, id⟩
    exists_line := by
      intro p
      cases p with
      | pair x y => exact ⟨tip, id⟩
      | side a => exact ⟨side 0, id⟩
      | tip => exact ⟨pair 0 0, id⟩
    eq_or_eq := by
      intro p q l l' hp hq hp' hq'
      exact or_iff_not_imp_left.mpr fun h => (ex p q h).unique ⟨hp, hq⟩ ⟨hp', hq'⟩
    mkLine := fun {p q} h => (ex p q h).exists.choose
    mkLine_ax := fun {p q} h => (ex p q h).exists.choose_spec
  }
  letI : HasPoints (Label K) (Label K) := HasLines.hasPoints rfl
  exact {
    (inferInstance : HasPoints (Label K) (Label K)),
    (inferInstance : HasLines (Label K) (Label K)) with
    exists_config := by
      obtain ⟨u, hu⟩ := exists_ne (0 : K)
      obtain ⟨v, hv⟩ := exists_ne (f 0 0 + 0)
      exact ⟨pair u 0, tip, pair 0 0, pair 0 v, side 0, tip,
        hu, id, id, trivial, trivial, hv, rfl, id⟩ }

/-- In the dual of any plane constructed this way, a bounded blocker selects
at most `C` intercepts of each slope and at most `C` vertical lines. -/
theorem intercepts (hf : DifferenceProperty f) {C : ℕ}
    (h : ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ _ : ProjectivePlane P L, ∃ S : Set P, ∀ l : L,
        1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C) :
    ∃ (V : Set K) (D : K → Set K), V.ncard ≤ C ∧ (∀ m, (D m).ncard ≤ C) ∧
      ∀ x y : K, (x ∉ V → ∃ m, y - f m x ∈ D m) ∧
        {m | y - f m x ∈ D m}.ncard ≤ C := by
  let inst := incidence f
  obtain ⟨S, hS⟩ := h (Label K) (Label K) (incidence f) inferInstance inferInstance (dualPlane f hf)
  refine ⟨{x | side x ∈ S}, fun m => {b | pair m b ∈ S}, ?_, ?_, ?_⟩
  · refine le_trans ?_ (hS tip).2
    exact Set.ncard_le_ncard_of_injOn side (fun _ hx => ⟨hx, trivial⟩)
      (fun _ _ _ _ h' => side.inj h')
  · intro m
    refine le_trans ?_ (hS (side m)).2
    exact Set.ncard_le_ncard_of_injOn (pair m) (fun _ hb => ⟨hb, rfl⟩)
      (fun _ _ _ _ h' => (pair.inj h').2)
  · intro x y
    constructor
    · intro hx
      obtain ⟨p, hp, hp'⟩ := (Set.ncard_pos (Set.toFinite _)).mp (hS (pair x y)).1
      cases p with
      | pair m b =>
        change y = f m x + b at hp'
        refine ⟨m, ?_⟩
        rwa [hp', add_sub_cancel_left]
      | side v =>
        change v = x at hp'
        exact (hx (hp' ▸ hp)).elim
      | tip => exact False.elim hp'
    · refine le_trans ?_ (hS (pair x y)).2
      refine Set.ncard_le_ncard_of_injOn (fun m => pair m (y - f m x)) ?_
        (fun _ _ _ _ h' => (pair.inj h').1)
      intro m hm
      refine ⟨hm, ?_⟩
      change y = f m x + (y - f m x)
      abel

end Erdos1159.Affine
