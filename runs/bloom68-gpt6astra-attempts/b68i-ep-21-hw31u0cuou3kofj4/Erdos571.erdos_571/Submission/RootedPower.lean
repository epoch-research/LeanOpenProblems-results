import Submission.RootedGraphCore

/-! Root-agreeing powers. Only roots are shared; every nonroot carries a copy index.
Independence of the roots certifies that edges in different copies are distinct. -/

namespace RootedGraph
namespace Frame
variable {V E : Type*} (F : Frame V E)

abbrev PowerVertex (t : ℕ) := F.Root ⊕ (Fin t × F.Nonroot)

def project {t : ℕ} : F.PowerVertex t → V :=
  Sum.elim Subtype.val (fun p => p.2.val)

noncomputable def lift {t : ℕ} (i : Fin t) (v : V) : F.PowerVertex t := by
  classical
  exact if h : F.root v then .inl ⟨v, h⟩ else .inr (i, ⟨v, h⟩)

@[simp] theorem project_lift {t : ℕ} (i : Fin t) (v : V) :
    F.project (F.lift i v) = v := by
  classical
  simp only [lift]
  split_ifs <;> rfl

@[simp] theorem lift_root {t : ℕ} (i : Fin t) (v : F.Root) :
    F.lift i v.val = .inl v := by
  classical
  simp [lift, v.property]

@[simp] theorem lift_nonroot {t : ℕ} (i : Fin t) (v : F.Nonroot) :
    F.lift i v.val = .inr (i, v) := by
  classical
  simp [lift, v.property]

theorem lift_injective {t : ℕ} (i : Fin t) : Function.Injective (F.lift i) :=
  Function.LeftInverse.injective (F.project_lift i)

theorem lift_index {t : ℕ} {i j : Fin t} {v : V} (hv : ¬ F.root v)
    (h : F.lift i v = F.lift j v) : i = j := by
  classical
  have h' : (i, (⟨v, hv⟩ : F.Nonroot)) = (j, (⟨v, hv⟩ : F.Nonroot)) := by
    simpa [lift, hv] using h
  exact congrArg Prod.fst h'


noncomputable def powerNet (hR : F.Independent) (t : ℕ) : EdgeGraph (F.PowerVertex t) (Fin t × E) where
  src p := F.lift p.1 (F.net.src p.2)
  dst p := F.lift p.1 (F.net.dst p.2)
  ne p h := F.net.ne p.2 (F.lift_injective p.1 h)
  unique p q h := by
    have he : p.2 = q.2 := by
      apply F.net.unique
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        have h₁ := congrArg F.project h <;> have h₂ := congrArg F.project h' <;>
        simp only [project_lift] at h₁ h₂
      · exact Or.inl ⟨h₁, h₂⟩
      · exact Or.inr ⟨h₁, h₂⟩
    obtain ⟨i, e⟩ := p
    obtain ⟨j, f⟩ := q
    dsimp at he h
    subst f
    have hij : i = j := by
      rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · by_cases hr : F.root (F.net.src e)
        · exact F.lift_index (fun h => hR e ⟨hr, h⟩) hd
        · exact F.lift_index hr hs
      · have hne := congrArg F.project hs
        simp only [project_lift] at hne
        exact (F.net.ne e hne).elim
    exact Prod.ext hij rfl

noncomputable def power (hR : F.Independent) (t : ℕ) : Frame (F.PowerVertex t) (Fin t × E) where
  net := F.powerNet hR t
  root := Sum.elim (fun _ => True) (fun _ => False)
  color v := F.color (F.project v)
  src_color p := by simpa [powerNet] using F.src_color p.2
  dst_color p := by simpa [powerNet] using F.dst_color p.2

@[simp] theorem power_root_lift (hR : F.Independent) {t : ℕ} (i : Fin t) (v : V) :
    (F.power hR t).root (F.lift i v) ↔ F.root v := by
  classical
  simp only [lift]
  split_ifs <;> simp_all [power]

noncomputable def liftCopy (hR : F.Independent) {t : ℕ} (i : Fin t) :
    SimpleGraph.Copy F.graph (F.power hR t).graph where
  toHom := {
    toFun := F.lift i
    map_rel' := by
      rintro x y ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (F.powerNet hR t).edge_adj (i, e)
      · exact ((F.powerNet hR t).edge_adj (i, e)).symm
  }
  injective' := F.lift_injective i

theorem power_independent (hR : F.Independent) (t : ℕ) : (F.power hR t).Independent := by
  rintro ⟨i, e⟩ h
  apply hR e
  exact ⟨(F.power_root_lift hR i _).mp h.1, (F.power_root_lift hR i _).mp h.2⟩

theorem power_connected (hR : F.Independent) (hC : F.graph.Connected)
    (hroot : Nonempty F.Root) {t : ℕ} (ht : 0 < t) : (F.power hR t).graph.Connected := by
  obtain ⟨r⟩ := hroot
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Sum.inl r, ?_⟩
  rintro (s | ⟨i, v⟩)
  · have h := (hC.preconnected r.val s.val).map (F.liftCopy hR ⟨0, ht⟩).toHom
    change (F.power hR t).graph.Reachable (F.lift ⟨0, ht⟩ r.val) (F.lift ⟨0, ht⟩ s.val) at h
    simpa only [lift_root] using h
  · have h := (hC.preconnected r.val v.val).map (F.liftCopy hR i).toHom
    change (F.power hR t).graph.Reachable (F.lift i r.val) (F.lift i v.val) at h
    simpa only [lift_root, lift_nonroot] using h

theorem power_valid (hF : F.Valid) {t : ℕ} (ht : 0 < t) :
    (F.power hF.independent t).Valid where
  independent := F.power_independent hF.independent t
  root_nonempty := by
    obtain ⟨r⟩ := hF.root_nonempty
    exact ⟨⟨Sum.inl r, trivial⟩⟩
  nonroot_nonempty := by
    obtain ⟨v⟩ := hF.nonroot_nonempty
    exact ⟨⟨Sum.inr (⟨0, ht⟩, v), not_false⟩⟩
  connected := F.power_connected hF.independent hF.connected hF.root_nonempty ht

noncomputable def powerNonrootEquiv (hR : F.Independent) (t : ℕ) :
    (F.power hR t).Nonroot ≃ Fin t × F.Nonroot where
  toFun v := match v with
    | ⟨.inl _, h⟩ => False.elim (h trivial)
    | ⟨.inr p, _⟩ => p
  invFun p := ⟨.inr p, not_false⟩
  left_inv := by rintro ⟨v | p, h⟩; exact (h trivial).elim; rfl
  right_inv _ := rfl

theorem power_a [Finite V] (hR : F.Independent) (t : ℕ) :
    (F.power hR t).a = t * F.a := by
  rw [a, Fintype.card_congr (F.powerNonrootEquiv hR t)]
  simp [a]

theorem power_b [Fintype E] (hR : F.Independent) (t : ℕ) :
    (F.power hR t).b = t * F.b := by simp [b]

end Frame
end RootedGraph
