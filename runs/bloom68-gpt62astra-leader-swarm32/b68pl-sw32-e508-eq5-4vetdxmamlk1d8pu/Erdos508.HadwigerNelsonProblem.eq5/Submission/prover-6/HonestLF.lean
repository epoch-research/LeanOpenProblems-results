import Mathlib

/-! # Local finiteness reduction for honest interface cycles -/
noncomputable section
open Set Metric SimpleGraph
namespace HN.HonestLF

/-- Only three- and four-cycles remain if one vertex of a five-vertex graph is isolated. -/
theorem cycle_dichotomy (G : SimpleGraph (Fin 5)) (miss : Fin 5)
    (hmiss : ∀ j, ¬G.Adj miss j) (hcy : ¬G.IsAcyclic) :
    Nonempty ((cycleGraph 3).Copy G) ∨ Nonempty ((cycleGraph 4).Copy G) := by
  classical
  rw [isAcyclic_iff_free_cycleGraph] at hcy
  push Not at hcy
  obtain ⟨n,hn,hf⟩ := hcy
  obtain ⟨c⟩ := hf
  have hne : ∀ i, c i ≠ miss := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    replace hk : n = k + 2 := by omega
    subst n
    intro i he
    have ha : (cycleGraph (k+2)).Adj i (i+1) := cycleGraph_adj.mpr (.inr (by simp))
    exact hmiss (c (i+1)) (he ▸ c.toHom.map_rel' ha)
  let f (i : Fin n) : {j : Fin 5 // j ≠ miss} := ⟨c i,hne i⟩
  have hi : Function.Injective f := fun i j h => c.injective (congrArg Subtype.val h)
  have bound := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin, Fintype.card_subtype_compl (· = miss)] at bound
  simp at bound
  obtain rfl | rfl : n = 3 ∨ n = 4 := by omega
  · left; exact ⟨c⟩
  · right; exact ⟨c⟩

/-- Graph on the colours: an edge is an accumulating honest two-colour contact. -/
def graph (F : Fin 5 → Set ℂ) (x : ℂ) : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ x ∈ closure {z : ℂ | {k | z ∈ F k} = ({i,j} : Set (Fin 5))}
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

lemma adj_mem {F : Fin 5 → Set ℂ} (hF : ∀ i, IsClosed (F i)) {x : ℂ} {i j : Fin 5}
    (h : (graph F x).Adj i j) : x ∈ F i := by
  apply closure_minimal _ (hF i) h.2
  intro z hz
  change {k | z ∈ F k} = ({i,j} : Set (Fin 5)) at hz
  change i ∈ {k | z ∈ F k}
  simp [hz]

/-- A pair covers the full angular trace in the closed supports. -/
def Binary (F : Fin 5 → Set ℂ) (x : ℂ) (a b : Fin 5) : Prop :=
  ∀ u : Circle, x + (u:ℂ) ∈ F a ∪ F b

/-- Any finite union of separated classes meets a compact set in finitely many points. -/
lemma finite_of_separated_types {X ι : Type*} [PseudoMetricSpace X] [Finite ι]
    {S K : Set X} (hK : IsCompact K) (tag : S → ι)
    (ht : ∀ p q : S, tag p = tag q → dist p.1 q.1 < 1 → p = q) :
    (K ∩ S).Finite := by
  classical
  let B (z : X) := ball z (1/3)
  have hKB : K ⊆ ⋃ z : X, B z := fun y _ => mem_iUnion.mpr ⟨y,mem_ball_self (by norm_num)⟩
  obtain ⟨t,ht'⟩ := hK.elim_finite_subcover B (fun _ => isOpen_ball) hKB
  let group (z : X) (i : ι) := {y : X | y ∈ B z ∧ ∃ hy : y ∈ S, tag ⟨y,hy⟩ = i}
  have hgroup (z : X) (i : ι) : (group z i).Subsingleton := by
    rintro x ⟨hx,hxS,hxi⟩ y ⟨hy,hyS,hyi⟩
    have hd : dist x y < 1 := by
      have h1 : dist x z < 1/3 := hx
      have h2 : dist y z < 1/3 := hy
      linarith [dist_triangle_right x y z]
    exact congrArg Subtype.val (ht ⟨x,hxS⟩ ⟨y,hyS⟩ (hxi.trans hyi.symm) hd)
  refine (t.finite_toSet.biUnion (t := fun z => ⋃ i, group z i) (fun z _ =>
    Set.finite_iUnion (fun i => (hgroup z i).finite))).subset ?_
  intro x hx
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (ht' hx.1)
  exact mem_iUnion₂.mpr ⟨z,hz,mem_iUnion.mpr ⟨tag ⟨x,hx.2⟩,hxz,hx.2,rfl⟩⟩

/-- Assemble the finite graph and binary-circle inputs. -/
theorem finite_cyclic_roots (F : Fin 5 → Set ℂ) (hF : ∀ i, IsClosed (F i))
    (nofive : ∀ x, ∃ i, x ∉ F i)
    (htriangle : ∀ x, (cycleGraph 3).Copy (graph F x) → ∃ a b, a ≠ b ∧ Binary F x a b)
    (hquad : ∀ x, (cycleGraph 4).Copy (graph F x) → ∃ a b, a ≠ b ∧ Binary F x a b)
    (sep : ∀ {x y a b}, a ≠ b → Binary F x a b → Binary F y a b → dist x y < 1 → x = y)
    {K : Set ℂ} (hK : IsCompact K) : (K ∩ {x | ¬ (graph F x).IsAcyclic}).Finite := by
  classical
  let S := {x | ¬ (graph F x).IsAcyclic}
  have lab (x : S) : ∃ a b, a ≠ b ∧ Binary F x.1 a b := by
    obtain ⟨m,hm⟩ := nofive x
    rcases cycle_dichotomy _ m (fun _ h => hm (adj_mem hF h)) x.2 with h | h
    all_goals obtain ⟨g⟩ := h
    · exact htriangle x g
    · exact hquad x g
  choose a b hab hmask using lab
  refine finite_of_separated_types hK (fun x : S => (a x,b x)) ?_
  intro x y eq hlt
  apply Subtype.ext
  obtain ⟨h1,h2⟩ := Prod.mk.inj eq
  apply sep (hab x) (hmask x) _ hlt
  simpa only [h1,h2] using hmask y

end HN.HonestLF
