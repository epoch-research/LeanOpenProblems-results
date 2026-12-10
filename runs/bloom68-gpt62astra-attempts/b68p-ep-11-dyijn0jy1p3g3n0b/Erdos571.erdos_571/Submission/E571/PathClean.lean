import Submission.E571.PathTools

/-! Lightness by testing the two intervals on either side of each possible blocking pin. -/
noncomputable section
open SimpleGraph Function Filter
open scoped Classical Topology BigOperators
namespace Erdos571.Upper
open PathTools

namespace PathTools

/-- A cover by at most `Nat.card I` tests, each accepting at most `D` objects. -/
theorem card_le_cover {X I : Type*} [Finite X] [Finite I] (P : I → X → Prop)
    (hc : ∀ x, ∃ i, P i x) {D : ℕ} (hb : ∀ i, Nat.card {x // P i x} ≤ D) :
    Nat.card X ≤ Nat.card I * D := by
  choose key hk using hc
  apply card_le_fibers key
  intro i
  exact (Nat.card_le_card_of_injective
    (fun x : {x // key x = i} => (⟨x.1, Eq.mp (congrArg (fun j => P j x.val) x.prop) (hk x.val)⟩ : {x // P i x}))
    (fun _ _ h => Subtype.ext (congrArg (fun t : {x // P i x} => t.val) h))).trans (hb i)

/-- Failure of Model's avoidance test is exactly the existence of a small blocker. -/
theorem blocker_of_not_link {V : Type*} {G : SimpleGraph V} {q A : ℕ} {u v : V}
    (h : ¬ Link G q A u v) : ∃ S : Finset V, S.card ≤ A ∧
      ∀ f : (Path q).Copy G, f 0 = u → f (Fin.last q) = v → ∃ c : Cut q, f c.val ∈ S := by
  classical
  unfold Link at h
  push Not at h
  obtain ⟨S, hS, h⟩ := h
  refine ⟨S, hS, fun f hu hv => ?_⟩
  obtain ⟨x,hx,hx',hh⟩ := h f hu hv
  exact ⟨⟨x,hx,hx'⟩, hh⟩

/-- Bound one end-pair bucket using a blocker and two good subpaths for each cut. -/
theorem card_pinned_splits {V : Type*} [Finite V] {G : SimpleGraph V} {q : ℕ}
    (P : (Fin (q+1) → V) → Prop) (L : ∀ c : Cut q, (Fin (c.left+1) → V) → Prop)
    (R : ∀ c : Cut q, (Fin (c.right+1) → V) → Prop) (u v : V) (S : Finset V)
    {BL BR : ℕ}
    (hl : ∀ c z, Nat.card {f : Path c.left →g G // L c f ∧ f 0 = u ∧ f (Fin.last c.left) = z} ≤ BL)
    (hr : ∀ c z, Nat.card {f : Path c.right →g G // R c f ∧ f 0 = z ∧ f (Fin.last c.right) = v} ≤ BR)
    (hg : ∀ f : Path q →g G, P f → ∀ c, L c (f ∘ c.pre) ∧ R c (f ∘ c.post))
    (hit : ∀ f : Path q →g G, P f → f 0 = u → f (Fin.last q) = v → ∃ c : Cut q, f c.val ∈ S) :
    Nat.card {f : Path q →g G // P f ∧ f 0 = u ∧ f (Fin.last q) = v} ≤
      Nat.card (Cut q) * S.card * (BL * BR) := by
  classical
  let X := {f : Path q →g G // P f ∧ f 0 = u ∧ f (Fin.last q) = v}
  let Test (t : Cut q × S) (x : X) := x.val t.1.val = t.2.val
  have hc (x : X) : ∃ t, Test t x := by
    obtain ⟨c, hc⟩ := hit x.1 x.2.1 x.2.2.1 x.2.2.2
    exact ⟨⟨c, x.val c.val, hc⟩, rfl⟩
  have hb (t : Cut q × S) : Nat.card {x // Test t x} ≤ BL * BR := by
    rcases t with ⟨c,z⟩
    let Y := {f : Path c.left →g G // L c f ∧ f 0 = u ∧ f (Fin.last c.left) = z.val}
    let Z := {f : Path c.right →g G // R c f ∧ f 0 = z.val ∧ f (Fin.last c.right) = v}
    let split (p : {x // Test (c,z) x}) : Y × Z := by
      let f := p.val.val
      have hz : f c.val = z.val := p.prop
      exact (⟨f.comp c.pre.toHom, (hg _ p.val.prop.1 c).1, by simpa using p.val.prop.2.1,
          by simpa using hz⟩,
        ⟨f.comp c.post.toHom, (hg _ p.val.prop.1 c).2, by simpa using hz, by simpa using p.val.prop.2.2⟩)
    have hi : Injective split := fun _ _ e => Subtype.ext (Subtype.ext (c.ext_intervals
      (congrArg (fun x : Y × Z => x.1.val) e) (congrArg (fun x : Y × Z => x.2.val) e)))
    exact (Nat.card_le_card_of_injective split hi).trans (by rw [Nat.card_prod]; exact Nat.mul_le_mul (hl c z) (hr c z))
  simpa [Nat.card_prod, Nat.card_eq_fintype_card] using card_le_cover Test hc hb
end PathTools

namespace HostSeq
variable {β : ℝ} (H : HostSeq β)

/-- At lengths zero and one the ordered ends already determine the walk. -/
theorem light_of_le_one {q : ℕ} (hq : q ≤ 1) : H.Light q := by
  intro ε hε
  refine ⟨1,fun _ f => Injective f,(H.rare_iff _ _).mp (H.rare_noninjective (isTree q)) ε hε,
    fun _ _ h => h, fun i u v => Finite.card_le_one_iff_subsingleton.mpr ⟨?_⟩⟩
  intro f g
  apply Subtype.ext; apply RelHom.ext; intro x
  by_cases he : x = 0
  · subst x; exact f.2.2.1.trans g.2.2.1.symm
  · have hv : x.val ≠ 0 := fun e => he (Fin.ext e)
    have he : x = Fin.last q := Fin.ext (by change x.val = q; have := x.isLt; omega)
    subst x; exact f.2.2.2.trans g.2.2.2.symm

theorem light_one : H.Light 1 := H.light_of_le_one le_rfl

/-- Delete ample ends, collisions, and failures on either side of every possible pin.
The end-pair bound is uniform even at indices before the eventual mass estimates. -/
theorem light_of_thin {q : ℕ} (thin : H.Thin q q)
    (lower : ∀ l, 1 ≤ l → l < q → H.Light l) : H.Light q := by
  classical
  intro ε hε
  let m := (Nat.card (Cut q) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let δ := ε / (4 * (m+1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hεδ : δ * (4 * (m+1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨A,hA⟩ := thin δ hδ
  choose bl gl hgl hbl using fun c : Cut q => lift_light H (lower _ c.left_pos c.left_lt) c.pre hδ
  choose br gr hgr hbr using fun c : Cut q => lift_light H (lower _ c.right_pos c.right_lt) c.post hδ
  let bl' := ∑ c, bl c
  let br' := ∑ c, br c
  let amp (i : ℕ) (f : Fin (q+1) → H.V i) := Link (H.G i) q A (f 0) (f (Fin.last q))
  let badL (i : ℕ) (f : Fin (q+1) → H.V i) := ∃ c, ¬gl c i (f ∘ c.pre)
  let badR (i : ℕ) (f : Fin (q+1) → H.V i) := ∃ c, ¬gr c i (f ∘ c.post)
  let good (i : ℕ) (f : Fin (q+1) → H.V i) := Injective f ∧ ¬amp i f ∧ ¬badL i f ∧ ¬badR i f
  refine ⟨Nat.card (Cut q) * A * (bl' * br'), good, ?_, fun _ _ h => h.1, ?_⟩
  · have hi := (H.rare_iff _ _).mp (H.rare_noninjective (isTree q)) δ hδ
    filter_upwards [hi,hA,eventually_all.mpr hgl,eventually_all.mpr hgr] with i hi ha hl hr
    have hl' : H.mass (Path q) badL i ≤ m * δ := H.mass_exists_le_card_mul _ _ i (fun c => (hl c).le)
    have hr' : H.mass (Path q) badR i ≤ m * δ := H.mass_exists_le_card_mul _ _ i (fun c => (hr c).le)
    have h₁ := H.mass_or_le (Path q) (fun _ f => ¬Injective f) amp i
    have h₂ := H.mass_or_le (Path q) badL badR i
    have h₃ := H.mass_or_le (Path q) (fun i f => ¬Injective f ∨ amp i f) (fun i f => badL i f ∨ badR i f) i
    have hb := H.mass_mono (Path q) (P := fun i f => ¬good i f)
      (Q := fun i f => (¬Injective f ∨ amp i f) ∨ (badL i f ∨ badR i f)) i (fun f h => by dsimp only [good] at h; tauto)
    change H.mass (Path q) amp i < δ at ha
    nlinarith [mul_nonneg hm hδ.le]
  · intro i u v
    by_cases h : Link (H.G i) q A u v
    · have : IsEmpty {f : Path q →g H.G i // good i f ∧ f 0 = u ∧ f (Fin.last q) = v} :=
        ⟨fun f => f.2.1.2.1 (by dsimp only [amp]; rw [f.2.2.1,f.2.2.2]; exact h)⟩
      simp
    obtain ⟨S,hS,hb⟩ := blocker_of_not_link h
    apply (card_pinned_splits (good i) (fun c => gl c i) (fun c => gr c i) u v S
      (BL := bl') (BR := br') ?_ ?_ ?_ ?_).trans
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)
    · intro c z; exact (hbl c i u z).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
    · intro c z; exact (hbr c i z v).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
    · intro f hf c
      exact ⟨by by_contra hn; exact hf.2.2.1 ⟨c,hn⟩, by by_contra hn; exact hf.2.2.2 ⟨c,hn⟩⟩
    · intro f hf hu hv; exact hb (f.toCopy hf.1) hu hv

end HostSeq
end Erdos571.Upper
