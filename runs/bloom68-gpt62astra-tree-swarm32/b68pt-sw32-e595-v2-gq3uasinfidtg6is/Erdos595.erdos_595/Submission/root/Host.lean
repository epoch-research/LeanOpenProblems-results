import Submission.Params
import Submission.Guard
import Submission.HostTree
import Submission.Clones

/-! Construction of the layered host for the shift-graph argument. -/

universe u
namespace Erdos595.Fusion
open E595Host

/-- There are arbitrarily many uniformly coloured rays over any family of
triangle-free patterns from the past. The types used at each stage code
all prescribed subsets of the past, and tags encode the twins. -/
theorem exists_host (A K B : Type u) [LinearOrder A] [WellFoundedLT A] [Nonempty A] :
    Nonempty (Host A K B) := by
  classical
  let R (P : Type u) : Type u := Classical.choose (exists_clone (P → ℕ) K B)
  have many (P : Type u) : Infinite (R P) ∧ ∀ p : K → R P → P → ℕ,
      ∃ f : K × B ↪ R P, ∀ k b b', p k (f (k,b)) = p k (f (k,b')) :=
    Classical.choose_spec (exists_clone (P → ℕ) K B)
  let V := Site A R
  let lev : V → A := Sigma.fst
  let W : V → Set V := want
  let G : SimpleGraph V := guardGraph lev W
  refine ⟨⟨V, G, lev, ?_, guard_cf4 lev W, fun h => guard_same lev W _ _ h, ?_⟩⟩
  · let i : A := Classical.choice inferInstance
    let : Infinite (R (Prior A R i)) := (many _).1
    exact Infinite.of_injective (fun r : R (Prior A R i) => root i ∅ r)
      (fun _ _ h => root_param_eq h)
  · intro i S hlow htri c
    let P := Prior A R i
    let bag (k : K) : Set P := {p | old p ∈ S k}
    let mk (k : K) (r : R P) : V := root i (bag k) r
    have hw (k : K) (r : R P) : W (mk k r) = S k :=
      want_root_eq (S k) (hlow k) r
    obtain ⟨f,hf⟩ := (many P).2 (fun k r p => c (mk k r) (old p))
    have inj : Function.Injective (fun kb : K × B => mk kb.1 (f kb)) :=
      fun _ _ h => f.injective (root_param_eq h)
    refine ⟨⟨_, inj⟩, fun _ _ => rfl, ?_, ?_⟩
    · intro k b x hx
      let y := mk k (f (k,b))
      change G.Adj y x ↔ x ∈ S k
      have e : W y = S k := hw k _
      have hL : ∀ v ∈ W y, lev v < lev y := by rw [e]; exact hlow k
      have hT : Clean G (W y) := by
        rw [e]
        intro a ha b hb d hd hab had hbd
        exact htri k a b d ha hb hd hab hbd had
      exact (guard_earlier_iff lev W x y hx hL hT).trans (by rw [e])
    · intro k b b' x hx
      let p : P := toPrior x (hlow _ _ hx)
      exact congrFun (hf k b b') p

end Erdos595.Fusion
