import Submission.E713.PTFCut

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rotations cover all failures by `64 * 2 * 32` canonical tests.  Symmetry of the
comparison lets us exchange the two old positions, so only the distinguished arc itself
needs to be reversed. -/
namespace Erdos713Partial.Prism.PTF

variable {X E : Type} (g : SymArcs X E) {b : ℕ} (c : Conflicts g b)

abbrev Tests := Ix × Bool × Fin 32

def tag : Bool → E → E → Prop
  | false, e, a => c.edge e a
  | true, e, a => c.vert (g.dst e) (g.src a)

theorem tag_cap (t : Bool) (x : X) (a : E) : num (fun e ↦ g.src e = x ∧ tag g c t e a) ≤ b := by
  cases t
  · exact c.ec x a
  · exact c.vc x (g.src a)

def rot (r : Ix) (f : Cycles g) : Cycles g :=
  ⟨fun i ↦ f.1 (r+i), fun i ↦ (f.2 (r+i)).trans (congrArg (fun j ↦ g.src (f.1 j)) (add_assoc ..))⟩

private theorem rot_inj (r : Ix) : Function.Injective (rot g r) := by
  intro f f' h; apply Subtype.ext; funext i
  have he := congrArg (fun p : Cycles g ↦ p.1 (-r+i)) h
  simpa only [rot, ← add_assoc, add_neg_cancel, zero_add] using he

private theorem offsets : ∀ d : Ix, d = 0 ∨ (∃ k, d = 1 + lo k) ∨ ∃ k, -d = 1 + lo k := by
  decide

private theorem orient {i j : Ix} (hij : i ≠ j) :
    (∃ k, j = (i+1) + lo k) ∨ ∃ k, i = (j+1) + lo k := by
  rcases offsets (j-i) with hz | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact (hij (sub_eq_zero.mp hz).symm).elim
  · left; refine ⟨k, ?_⟩
    calc j = i + (j-i) := by abel
         _ = _ := by rw [hk, add_assoc]
  · right; refine ⟨k, ?_⟩
    calc i = j + -(j-i) := by abel
         _ = _ := by rw [hk, add_assoc]

private theorem endpos (i : Ix) : (i+1)+63 = i := by
  rw [add_assoc]; change i+0 = i; exact add_zero i

private theorem covers (hn : ¬∃ f : Cycles g, Clean c f) (f : Cycles g) :
    ∃ t : Tests, Bad g (tag g c t.2.1) t.2.2 (rot g t.1 f) := by
  classical
  have hbad : ∃ i j, i ≠ j ∧ (c.edge (f.1 i) (f.1 j) ∨ c.vert (g.src (f.1 i)) (g.src (f.1 j))) := by
    by_contra none
    exact hn ⟨f, fun i j hij ↦ ⟨fun he ↦ none ⟨i, j, hij, Or.inl he⟩,
      fun hv ↦ none ⟨i, j, hij, Or.inr hv⟩⟩⟩
  have hforward : ∃ (i : Ix) (k : Fin 32), c.edge (f.1 i) (f.1 ((i+1)+lo k)) ∨
      c.vert (g.src (f.1 i)) (g.src (f.1 ((i+1)+lo k))) := by
    obtain ⟨i, j, hij, h⟩ := hbad
    rcases orient hij with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst j; exact ⟨i, k, h⟩
    · subst i; exact ⟨j, k, h.imp (fun he ↦ c.edge_symm he) (fun hv ↦ c.vert_symm hv)⟩
  rcases hforward with ⟨i, k, he | hv⟩
  · refine ⟨(i+1, false, k), ?_⟩
    simpa only [Bad, tag, rot, endpos, c.rev_iff] using he
  · refine ⟨(i+1, true, k), ?_⟩
    simpa only [Bad, tag, rot, endpos, g.dst_rev] using hv

noncomputable def fails (t : Tests) := num (Bad g (tag g c t.2.1) t.2.2)

theorem cover_card [Fintype E] (hn : ¬∃ f : Cycles g, Clean c f) :
    Nat.card (Cycles g) ≤ ∑ t : Tests, fails g c t := by
  classical
  choose t ht using covers g c hn
  let All := Σ i : Tests, {p : Cycles g // Bad g (tag g c i.2.1) i.2.2 p}
  let F : Cycles g → All := fun f ↦ ⟨t f, rot g (t f).1 f, ht f⟩
  have inj : Function.Injective F := by
    intro f f' h
    have ht' : t f = t f' := congrArg Sigma.fst h
    have hr : rot g (t f).1 f = rot g (t f').1 f' := congrArg (fun z : All ↦ z.2.1) h
    rw [ht'] at hr
    exact rot_inj g _ hr
  exact (Nat.card_le_card_of_injective F inj).trans_eq Nat.card_sigma

end Erdos713Partial.Prism.PTF
