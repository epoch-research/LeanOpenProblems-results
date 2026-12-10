import Submission.LiftCycle

/-! # Projections on a finite edge set and their chosen sections -/
namespace EG.Lift
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

/-- This is an ordinary finset image, not a multigraph. -/
def project (f : V → V) (A : Edges V) : Edges V := A.image (Sym2.map f)

@[simp] theorem project_id (A : Edges V) : project id A = A := by simp [project,Sym2.map_id]

theorem project_comp (f g : V → V) (A : Edges V) :
    project g (project f A) = project (g ∘ f) A := by simp [project,image_image,Sym2.map_comp]

theorem project_union (f : V → V) (A B : Edges V) : project f (A ∪ B) = project f A ∪ project f B :=
  image_union A B

/-- Choose a section of `f` on its image of the finite source. The default
outside the image is immaterial; it avoids any nonemptiness assumption. -/
def back {α : Type*} (A : Finset α) (f : α → α) (z : α) : α := by
  classical exact if h : ∃ x ∈ A, f x = z then h.choose else z

section
variable {α : Type*} [DecidableEq α] {A : Finset α} {f : α → α}
theorem back_spec {z : α} (hz : z ∈ A.image f) : back A f z ∈ A ∧ f (back A f z) = z := by
  classical
  have h := mem_image.mp hz
  simpa [back,h] using h.choose_spec

theorem back_apply (hinj : Set.InjOn f A) {x : α} (hx : x ∈ A) : back A f (f x) = x :=
  let h := back_spec (mem_image_of_mem f hx); hinj h.1 hx h.2

/-- One original per parallel class. Charge a discarded original `x` to the
unordered pair consisting of `x` and its (non-discarded) representative. -/
theorem select_retained (A : Finset α) (f : α → α) (bad : Finset (Sym2 α))
    (hbad : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x = f y → s(x,y) ∈ bad) :
    ∃ R ⊆ A, R.image f = A.image f ∧ Set.InjOn f R ∧ (A \ R).card ≤ bad.card := by
  classical
  let M := A.image f
  let b := back A f
  let R := M.image b
  have hb {z} (hz : z ∈ M) : b z ∈ A ∧ f (b z) = z := back_spec hz
  have inv {x} (hx : x ∈ R) : b (f x) = x := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx; rw [(hb hz).2]
  have rs : R ⊆ A := by rintro _ h; obtain ⟨z,hz,rfl⟩ := mem_image.mp h; exact (hb hz).1
  have rep {x} (hx : x ∈ A) : b (f x) ∈ R := mem_image_of_mem b (mem_image_of_mem f hx)
  refine ⟨R,rs,?_,fun x hx y hy he => (inv hx).symm.trans ((congrArg b he).trans (inv hy)),?_⟩
  · apply Subset.antisymm (image_mono f rs)
    intro z hz; exact mem_image.mpr ⟨_,mem_image_of_mem b hz,(hb hz).2⟩
  · apply card_le_card_of_injOn (fun x => s(x,b (f x)))
    · intro x hx; obtain ⟨ha,hr⟩ := mem_sdiff.mp hx
      exact hbad x ha _ (rs (rep ha)) (fun eq => hr (eq ▸ rep ha)) (hb (mem_image_of_mem f ha)).2.symm
    · intro x hx y hy he; rcases Sym2.eq_iff.mp he with h | h
      · exact h.1
      · exact False.elim ((mem_sdiff.mp hx).2 (h.1 ▸ rep (mem_sdiff.mp hy).1))
end

/-- Collapse a single private set to `p`. -/
def squash (Q : Finset V) (p x : V) := if x ∈ Q then p else x

@[simp] theorem squash_mem {Q : Finset V} {p x : V} (hx : x ∈ Q) : squash Q p x = p := by simp [squash,hx]
@[simp] theorem squash_out {Q : Finset V} {p x : V} (hx : x ∉ Q) : squash Q p x = x := by simp [squash,hx]

theorem squash_eq_p {Q : Finset V} {p x : V} (hp : p ∈ Q) : squash Q p x = p ↔ x ∈ Q := by
  by_cases h : x ∈ Q <;> simp [squash,h]; exact fun he => h (he ▸ hp)

theorem squash_eq_out {Q : Finset V} {p x z : V} (hz : z ≠ p) (he : squash Q p x = z) :
    x = z ∧ x ∉ Q := by
  by_cases h : x ∈ Q
  · exact False.elim (hz (he.symm.trans (squash_mem h)))
  · exact ⟨(squash_out h).symm.trans he,h⟩

section
variable (A : Edges V) (Q : Finset V) (p : V)
abbrev orig := back A (Sym2.map (squash Q p))

theorem orig_fixed {e : Sym2 V} (he : e ∈ project (squash Q p) A) (miss : p ∉ e) : orig A Q p e = e := by
  have hs := (back_spec he).2
  apply Eq.trans _ hs
  symm; calc Sym2.map (squash Q p) (orig A Q p e) = Sym2.map id (orig A Q p e) := by
               apply Sym2.map_congr; intro x hx
               apply squash_out; intro hq; apply miss
               rw [← hs]; exact Sym2.mem_map.mpr ⟨x,hx,squash_mem hq⟩
             _ = _ := by rw [Sym2.map_id]; rfl

private theorem star_fiber (hp : p ∈ Q) {z : V} (hz : z ≠ p) (e : Sym2 V)
    (he : Sym2.map (squash Q p) e = s(p,z)) : ∃ a ∈ Q, e = s(a,z) := by
  induction e using Sym2.ind with | _ x y =>
  rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact ⟨x,(squash_eq_p hp).mp hx,by rw [(squash_eq_out hz hy).1]⟩
  · exact ⟨y,(squash_eq_p hp).mp hy,by rw [(squash_eq_out hz hx).1,Sym2.eq_swap]⟩

/-- Original port in `Q` attached to the projected edge `s(p,z)`. -/
def port (z : V) : V := by
  classical exact if h : ∃ a ∈ Q, orig A Q p s(p,z) = s(a,z) then h.choose else p

theorem port_spec (hp : p ∈ Q) {z : V} (hz : z ≠ p) (he : s(p,z) ∈ project (squash Q p) A) :
    port A Q p z ∈ Q ∧ orig A Q p s(p,z) = s(port A Q p z,z) := by
  classical
  have h := star_fiber Q p hp hz _ (back_spec he).2
  simpa [port,h] using h.choose_spec

theorem image_vertex_out {z : V} {e : Sym2 V} (hz : z ≠ p) (he : e ∈ project (squash Q p) A)
    (hv : z ∈ e) : z ∉ Q := by
  obtain ⟨e',_,rfl⟩ := mem_image.mp he
  obtain ⟨x,_,hx⟩ := Sym2.mem_map.mp hv
  obtain ⟨rfl,h⟩ := squash_eq_out hz hx
  exact h
end
end
end EG.Lift
