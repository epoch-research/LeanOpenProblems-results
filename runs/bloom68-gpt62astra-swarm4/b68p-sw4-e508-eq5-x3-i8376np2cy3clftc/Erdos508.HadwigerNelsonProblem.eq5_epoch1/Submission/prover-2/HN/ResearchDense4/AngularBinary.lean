import Submission.HN.ResearchDense4.AngularCircle


namespace HN4.Angular
open Set Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X]

structure BinaryTrace (e : X ≃ₜ X) where
  s : Bool → Set X
  opened : ∀ b, IsOpen (s b)
  dense : Dense (s false ∪ s true)
  flip : ∀ b x, x ∈ s b → e x ∉ s b

namespace BinaryTrace
variable {e : X ≃ₜ X} (T : BinaryTrace e)

def reverse : BinaryTrace e.symm where
  s := T.s
  opened := T.opened
  dense := T.dense
  flip b x hx hy := T.flip b _ hy (by simpa using hx)

theorem advance (b : Bool) : closure (T.s b) ⊆ e ⁻¹' closure (T.s (!b)) := by
  have D := dense_preimage e T.dense
  apply closure_minimal _ (isClosed_closure.preimage e.continuous)
  apply (D.open_subset_closure_inter (T.opened b)).trans
  apply closure_minimal _ (isClosed_closure.preimage e.continuous)
  rintro x ⟨hx,hg⟩
  have hg' : e x ∈ T.s false ∨ e x ∈ T.s true := hg
  cases b
  · exact subset_closure (hg'.resolve_left (T.flip false x hx))
  · exact subset_closure (hg'.resolve_right (T.flip true x hx))


theorem closure_exchange (x : X) (b : Bool) : x ∈ closure (T.s b) ↔ e x ∈ closure (T.s (!b)) :=
  ⟨fun hx => T.advance b hx, fun hx => by
    have h := (T.reverse.advance (!b) hx)
    change e.symm (e x) ∈ closure (T.s (!!b)) at h
    simpa using h⟩


theorem switch_orbit [ConnectedSpace X] : ∃ x, ∀ n : ℕ, ∀ b : Bool, e^[n] x ∈ closure (T.s b) := by
  have cover (x : X) : x ∈ closure (T.s false) ∪ closure (T.s true) := by
    rw [← closure_union]; exact T.dense x
  have NE (b : Bool) : (closure (T.s b)).Nonempty := by
    obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
    rcases cover x with h | h <;> cases b
    · exact ⟨x,h⟩
    · exact ⟨e x,T.advance false h⟩
    · exact ⟨e x,T.advance true h⟩
    · exact ⟨x,h⟩
  obtain ⟨x,_,hx,hy⟩ := isPreconnected_closed_iff.mp (isPreconnected_univ (α := X)) _ _
    isClosed_closure isClosed_closure (fun x _ => cover x) (by simpa using NE false) (by simpa using NE true)
  refine ⟨x,?_⟩
  intro n
  induction n with
  | zero => intro b; cases b <;> assumption
  | succ n ih => intro b; simpa [Function.iterate_succ_apply'] using T.advance (!b) (ih (!b))


theorem forced_next {x : X} {b : Bool} (h : ∀ᶠ y in 𝓝 x, y ∉ T.s (!b)) :
    closure (T.s (!b)) ∈ 𝓝 (e x) := by
  obtain ⟨N,hN,ho,hx⟩ := mem_nhds_iff.mp h
  have H : N ⊆ closure (T.s b) := by
    apply (T.dense.open_subset_closure_inter ho).trans
    apply closure_mono
    rintro z ⟨hz,hz'⟩
    cases b
    · exact hz'.resolve_right (hN hz)
    · exact hz'.resolve_left (hN hz)
  rw [← e.map_nhds_eq,Filter.mem_map]
  exact mem_of_superset (ho.mem_nhds hx) (H.trans (T.advance b))
end BinaryTrace


theorem binary_two_flip {e : X ≃ₜ X} (T : BinaryTrace e) {x : X} {b c : Bool}
    (h₀ : ∀ᶠ y in 𝓝 x, y ∉ T.s (!b)) (h₂ : ∀ᶠ y in 𝓝 (e (e x)), y ∉ T.s (!c)) : b = c := by
  let G := T.s false ∪ T.s true
  have oG : IsOpen G := (T.opened false).union (T.opened true)
  have hG := T.dense.inter_of_isOpen_left (dense_preimage e T.dense) oG
  have H := hG.inter_of_isOpen_right (dense_preimage (e.trans e) T.dense) (oG.preimage (e.trans e).continuous)
  have h₂' := (e.trans e).continuous.continuousAt.tendsto.eventually h₂
  obtain ⟨y,⟨⟨h₁,h₂⟩,h₃⟩,h₄,h₅⟩ := H.inter_nhds_nonempty (h₀.and h₂')
  have split' (z) (hz : z ∈ G) : z ∈ T.s false ∨ z ∈ T.s true := hz
  have h1 := split' y h₁; have h2 := split' (e y) h₂; have h3 := split' (e (e y)) h₃
  cases b <;> cases c <;> try rfl
  · exact False.elim (T.flip true _ (h2.resolve_left (T.flip false _ (h1.resolve_right h₄))) (h3.resolve_left h₅))
  · exact False.elim (T.flip false _ (h2.resolve_right (T.flip true _ (h1.resolve_left h₄))) (h3.resolve_right h₅))
end HN4.Angular
