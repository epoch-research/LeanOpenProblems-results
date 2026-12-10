import Submission.CaptureBase

/-! # Central-square labelings and collision-free pin extension -/
namespace E713.Capture
open Finset SimpleGraph Function
open scoped Classical
noncomputable section

/-- Hub and three branches; the three columns of a branch are terminal, `v`, `w`. -/
abbrev Fan := Unit ⊕ Fin 3 × Fin 3
abbrev hub : Fan := .inl ()
abbrev branch (i j : Fin 3) : Fan := .inr (i,j)
def terminal : Fin 4 → Fan := Fin.cases hub (fun i => branch i 0)
@[simp] lemma terminal_zero : terminal 0 = hub := rfl
@[simp] lemma terminal_succ (i : Fin 3) : terminal i.succ = branch i 0 := rfl
abbrev Switch := GroupId × Fin 3
variable {V : Type*} {Γ G : SimpleGraph V}

def FanEdges (Γ : SimpleGraph V) (f : Fan → V) : Prop := ∀ i (j : Fin 2),
  Γ.Adj (f hub) (f (branch i j.succ)) ∧ Γ.Adj (f (branch i 0)) (f (branch i j.succ))

structure Central (Γ : SimpleGraph V) where
  label : GroupId × Fan ↪ V
  fan : ∀ g, FanEdges Γ (fun q => label (g,q))
  flag : ∀ p l, (p,l) ∈ flags → Γ.Adj (label (.inl p,terminal (pslot p l)))
    (label (.inr l,terminal (lslot p l)))

private abbrev Addr := (GroupId × Fan) ⊕ Switch ⊕ (Switch × Fin 6) × Bool
private def addr : HV → Addr
  | (g,.term s) => .inl (g,terminal s)
  | (g,.v i) => .inl (g,branch i 1)
  | (g,.w i) => .inl (g,branch i 2)
  | (g,.z i) => .inr (.inl (g,i))
  | (g,.a i j) => .inr (.inr (((g,i),j),false))
  | (g,.b i j) => .inr (.inr (((g,i),j),true))
private def readAddr : Addr → HV
  | .inl (g,.inl _) => (g,.term 0)
  | .inl (g,.inr (i,t)) => (g, ![Tag.term i.succ, .v i, .w i] t)
  | .inr (.inl (g,i)) => (g,.z i)
  | .inr (.inr (((g,i),j),false)) => (g,.a i j)
  | .inr (.inr (((g,i),j),true)) => (g,.b i j)
private lemma addr_inj : Injective addr := by
  apply LeftInverse.injective (g := readAddr)
  rintro ⟨g,t⟩; cases t with
  | term s => cases s using Fin.cases <;> rfl
  | _ => rfl

/-- All 45 spines and 270 pages are private even across groups. Only the page edges
need leave the central graph. -/
theorem pinExtension (R : PinReady Γ G) (C : Central Γ) : Nonempty (H.Copy G) := by
  let : Nonempty V := ⟨C.label (.inl 0,hub)⟩
  let used := univ.image C.label
  have hused : used.card ≤ 150 := card_image_le.trans (by simp [Fan,GroupId,Pt,Ln])
  let v (s : Switch) := C.label (s.1,branch s.2 1)
  have active (s : Switch) : ∃ u, Γ.Adj (v s) u := ⟨_, ((C.fan s.1 s.2 0).1).symm⟩
  obtain ⟨zz,hzz,hnz,hez⟩ := pack (I := Switch) (J := Unit) used 1000 (by
    simp [GroupId,Pt,Ln]; omega) (fun s z => G.Adj (v s) (z ()) ∧ Flexible G (v s) (z ())) (by
      intro s T hT; obtain ⟨z,hz,hvz,hflex⟩ := R.spine _ (active s) _ hT
      exact ⟨fun _ => z, fun _ _ _ => Subsingleton.elim .., fun _ => hz, hvz, hflex⟩)
  let z (s : Switch) := zz s ()
  let usedZ := used ∪ univ.image z
  have hzC (s : Switch) (q : GroupId × Fan) : z s ≠ C.label q := fun e => hnz s () (show z s ∈ used by rw [e]; exact mem_image_of_mem _ (mem_univ q))
  have huz : usedZ.card ≤ 195 := (card_union_le ..).trans (Nat.add_le_add hused
    (show (univ.image z).card ≤ 45 from card_image_le.trans (by simp [GroupId,Pt,Ln])))
  obtain ⟨ab,hab,hna,hea⟩ := pack (I := Switch × Fin 6) (J := Bool) usedZ 1000 (by
    simp [GroupId,Pt,Ln]; omega) (fun sj f => G.Adj (v sj.1) (f false) ∧ G.Adj (f false) (f true) ∧ G.Adj (f true) (z sj.1)) (by
      intro sj T hT; obtain ⟨a,ha,b,hb,h1,h2,h3⟩ := (hez sj.1).2 T hT
      refine ⟨(fun c => cond c b a), ?_, ?_, h1,h2,h3⟩
      · intro x y e; cases x <;> cases y <;> simp_all [h2.ne,Ne.symm h2.ne]
      · intro x; cases x <;> assumption)
  let f : Addr → V := Sum.elim C.label (Sum.elim z (uncurry ab))
  have haZ (sj : Switch × Fin 6) (b : Bool) (s : Switch) : ab sj b ≠ z s := fun e =>
    hna sj b (mem_union_right _ (e ▸ mem_image_of_mem _ (mem_univ s)))
  have haC (sj : Switch × Fin 6) (b : Bool) (q : GroupId × Fan) : ab sj b ≠ C.label q := fun e =>
    hna sj b (mem_union_left _ (e ▸ mem_image_of_mem _ (mem_univ q)))
  have iz : Injective z := fun s t e => congrArg Prod.fst (hzz (a₁ := (s,())) (a₂ := (t,())) e)
  have fi : Injective f := by
    intro x y e
    rcases x with q|s|⟨u,b⟩ <;> rcases y with q'|s'|⟨u',b'⟩
    all_goals simp only [f,Sum.elim_inl,Sum.elim_inr,uncurry_apply_pair] at e
    all_goals first | exact congrArg _ (C.label.injective e) | exact congrArg Sum.inr (congrArg Sum.inl (iz e))
                    | exact congrArg Sum.inr (congrArg Sum.inr (hab (a₁ := (_, _)) (a₂ := (_, _)) e))
                    | exact (hzC _ _ e).elim | exact (hzC _ _ e.symm).elim | exact (haC _ _ _ e).elim
                    | exact (haC _ _ _ e.symm).elim | exact (haZ _ _ _ e).elim | exact (haZ _ _ _ e.symm).elim
  have loc (g : GroupId) {s t : Tag} (ht : localRel s t) : G.Adj (f (addr (g,s))) (f (addr (g,t))) := by
    cases s <;> cases t <;> simp only [localRel] at ht <;> try exact ht.elim
    all_goals first
      | (obtain rfl | rfl := ht; exact R.sub (C.fan _ _ 0).1; exact R.sub (C.fan _ _ 0).2)
      | (obtain rfl | rfl := ht; exact R.sub (C.fan _ _ 1).1; exact R.sub (C.fan _ _ 1).2)
      | (obtain ⟨rfl,rfl⟩ := ht; exact (hea ((g,_),_)).2.1) | (subst_vars; exact (hez (g,_)).1)
      | (subst_vars; exact (hea ((g,_),_)).1) | (subst_vars; exact (hea ((g,_),_)).2.2)
  have rel {x y : HV} (h : (x.1 = y.1 ∧ localRel x.2 y.2) ∨ outerRel x y) : G.Adj (f (addr x)) (f (addr y)) := by
    obtain ⟨g,s⟩ := x; obtain ⟨k,t⟩ := y
    rcases h with ⟨rfl,h⟩|h
    · exact loc _ h
    · cases g <;> cases k <;> cases s <;> cases t <;> try exact False.elim h
      obtain ⟨h,rfl,rfl⟩ := h; exact R.sub (C.flag _ _ h)
  exact ⟨{ toHom := ⟨f ∘ addr, fun h => h.2.elim rel (fun e => (rel e).symm)⟩, injective' := fi.comp addr_inj }⟩

end
end E713.Capture
