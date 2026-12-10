import Submission.NonFano.Gadget
import Submission.NonFano.Signal

/-! # Placing the gadget's named roles in a uniform star sample

There is one sample group per center. Within an atom we use the red and
blues 0 and 1; on a line its flags use distinct blue ports. In particular
the formal endpoint pair of a demand is recovered from its three sample
coordinates (red group, blue group, blue port).
-/

namespace NonFano.Gadget.SignalLayout
open StarTest Function SimpleGraph

/-- Sixteen atom groups and seven line groups. -/
noncomputable def group : Center ≃ Fin 23 := Fintype.equivFinOfCardEq (by decide)

private theorem flags_per_line (l : L) : Fintype.card {p : P // flag p l} ≤ 4 := by
  decide +revert

private noncomputable def linePorts (l : L) : {p : P // flag p l} ↪ Fin 4 :=
  (Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using flags_per_line l)).some

private noncomputable def flagPort (f : F) : Fin 4 :=
  linePorts f.val.2 ⟨f.val.1, f.property⟩

private noncomputable def color : Leaf → Option (Fin 4)
  | .red _ _ => none
  | .blue _ _ j => some (Fin.castLE (by decide) j)
  | .flag f => some (flagPort f)

/-- The actual branch index of a gadget leaf. -/
noncomputable def leafBranch (x : Leaf) : Branch 23 4 := (group (parent x), color x)

private theorem leaf_ext {x y : Leaf} (hp : parent x = parent y) (hc : color x = color y) : x = y := by
  rcases x with ⟨p,i⟩ | ⟨p,i,j⟩ | ⟨⟨p,l⟩,hp'⟩ <;>
    rcases y with ⟨q,k⟩ | ⟨q,k,b⟩ | ⟨⟨q,m⟩,hq'⟩ <;>
    simp_all [parent, color, flagPort]
  subst m
  exact congrArg Subtype.val ((linePorts l).injective hc)

theorem leafBranch_injective : Injective leafBranch := fun _ _ h =>
  leaf_ext (group.injective (congrArg Prod.fst h)) (congrArg Prod.snd h)

noncomputable abbrev redGroup (d : Demand) := group (parent d.start)
noncomputable abbrev blueGroup (d : Demand) := group (parent d.stop)

noncomputable def port : Demand → Fin 4
  | .alias _ _ _ b => Fin.castLE (by decide) b
  | .tie f _ => flagPort f
  | .cross l => flagPort (rightF l)

theorem start_branch (d : Demand) : leafBranch d.start = (redGroup d, none) := by cases d <;> rfl
theorem stop_branch (d : Demand) : leafBranch d.stop = (blueGroup d, some (port d)) := by cases d <;> rfl

private theorem endpoints_ext {d e : Demand} (hs : d.start = e.start) (ht : d.stop = e.stop) : d = e := by
  cases d <;> cases e <;> simp_all [Demand.start, Demand.stop, rightF, Ne.symm (pts_ne _)]
  case cross.tie l f i =>
    subst f; exact pts_ne l hs.1

/-- Each ordered red–blue pair is demanded at most once. In particular the
cross demand is not one of the ties of its terminal flag. -/
theorem demand_ext {d e : Demand} (hr : redGroup d = redGroup e) (hb : blueGroup d = blueGroup e)
    (hu : port d = port e) : d = e := by
  apply endpoints_ext <;> apply leafBranch_injective
  · simp only [start_branch, hr]
  · simp only [stop_branch, hb, hu]

theorem size_le_five (d : Demand) : d.size ≤ 5 := by
  cases d <;> simp [Demand.size]; split <;> decide

/-- The only same-group configurations are the two alias lists in an atom. -/
theorem internal_cases {d : Demand} (h : redGroup d = blueGroup d) :
    port d = 0 ∨ (port d = 1 ∧ d.size ≤ 4) := by
  have hp := group.injective h
  cases d with
  | «alias» p i j b =>
    have hij : i = j := (Center.atom.inj hp).2
    subst j
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, by simp [Demand.size]⟩
  | tie f i => cases hp
  | cross l => cases hp

/-- The fixed vertices (as opposed to private vertices) all have different slots. -/
private noncomputable def fixedSlots : Leaf ⊕ Center ↪ Slot 23 4 where
  toFun := Sum.elim (fun x => ((leafBranch x).1, some (leafBranch x).2)) (fun c => (group c, none))
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (leafBranch_injective (Prod.ext (congrArg (Prod.fst : Slot 23 4 → _) h)
        (Option.some.inj (congrArg (Prod.snd : Slot 23 4 → _) h))))
    · cases congrArg (Prod.snd : Slot 23 4 → _) h
    · cases congrArg (Prod.snd : Slot 23 4 → _) h
    · exact congrArg Sum.inr (group.injective (congrArg Prod.fst h))

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable abbrev neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (a : Sample 23 4 V) (d : Demand) : Finset V :=
  joint G (a (redGroup d)).red ((a (blueGroup d)).blue (port d))

/-- The common interface for the coarse and the separated embeddings. -/
theorem copy_of_packed (a : Sample 23 4 V) (hi : Injective (slot a))
    (hs : ∀ p : Branch 23 4, G.Adj (a p.1).center (branch a p)) (v : Priv ↪ V)
    (hav : ∀ p q, slot a p ≠ v q) (hn : ∀ q : Priv, v q ∈ neighbors G a q.1) : graph ⊑ G := by
  let fixed := fixedSlots.trans (⟨slot a, hi⟩ : Slot 23 4 ↪ V)
  let packed := (Equiv.sumAssoc Leaf Center Priv).symm.toEmbedding.trans
    (ThickUI.Aux.sumEmb fixed v (fun i q => hav (fixedSlots i) q))
  apply copy_of_labels G packed
  · intro x; exact (hs (leafBranch x)).symm
  · intro d j
    have hz := Finset.mem_inter.mp (hn ⟨d,j⟩)
    change G.Adj (branch a (leafBranch d.start)) (v ⟨d,j⟩) ∧ G.Adj (branch a (leafBranch d.stop)) (v ⟨d,j⟩)
    rw [start_branch, stop_branch]
    exact ⟨(G.mem_neighborFinset ..).mp hz.1, (G.mem_neighborFinset ..).mp hz.2⟩

end NonFano.Gadget.SignalLayout
