import Submission.RootedPower

/-! # The rooted anchored subdivision

There is one new root for each *occupied nonroot color class*. Its only old
neighbors are nonroots. Replacement edges and anchor edges have disjoint index
types; simplicity is proved, not assumed. -/

namespace RootedGraph
namespace Frame
variable {V E : Type*} (F : Frame V E)

abbrev Anchor := {c : Fin 2 // ∃ v : F.Nonroot, F.color v.val = c}
noncomputable instance : Fintype F.Anchor := Fintype.ofFinite _
abbrev AVertex (k : ℕ) := V ⊕ ((E × Fin (k - 1)) ⊕ F.Anchor)
abbrev AEdge (k : ℕ) := (E × Fin k) ⊕ F.Nonroot

def old (k : ℕ) (v : V) : F.AVertex k := .inl v
def inside (k : ℕ) (e : E) (j : Fin (k - 1)) : F.AVertex k := .inr (.inl (e, j))
def anchor (k : ℕ) (c : F.Anchor) : F.AVertex k := .inr (.inr c)
def anchorOf (v : F.Nonroot) : F.Anchor := ⟨F.color v.val, v, rfl⟩

def path (k : ℕ) (e : E) (j : Fin (k + 1)) : F.AVertex k :=
  if h₀ : j.val = 0 then F.old k (F.net.src e)
  else if h₁ : j.val = k then F.old k (F.net.dst e)
  else F.inside k e ⟨j.val - 1, by have := j.isLt; omega⟩

@[simp] theorem path_zero (k : ℕ) (e : E) : F.path k e 0 = F.old k (F.net.src e) := by
  simp [path]
@[simp] theorem path_last {k : ℕ} (hk : 0 < k) (e : E) :
    F.path k e (Fin.last k) = F.old k (F.net.dst e) := by
  simp [path, Nat.ne_of_gt hk]
@[simp] theorem path_inside (k : ℕ) (e : E) (j : Fin (k - 1)) :
    F.path k e (AnchoredGraph.interiorIndex j) = F.inside k e j := by
  have h : j.val + 1 ≠ k := by have := j.isLt; omega
  simp [path, AnchoredGraph.interiorIndex, h]

def level (k : ℕ) : F.AVertex k → ℕ :=
  Sum.elim (fun v => if F.color v = 0 then 0 else k)
    (Sum.elim (fun p => p.2.val + 1) (fun _ => 0))

theorem level_path (k : ℕ) (e : E) (j : Fin (k + 1)) :
    F.level k (F.path k e j) = j.val := by
  unfold path
  split_ifs with h₀ h₁
  · simp [level, old, F.src_color, h₀]
  · simp [level, old, F.dst_color, h₁]
  · simp only [level, inside, Sum.elim_inr, Sum.elim_inl]
    omega

theorem path_injective (k : ℕ) (e : E) : Function.Injective (F.path k e) := by
  intro i j h
  apply Fin.ext
  simpa only [level_path] using congrArg (F.level k) h

theorem path_edge_unique {k : ℕ} {e f : E} {i j : Fin k}
    (h₀ : F.path k e i.castSucc = F.path k f j.castSucc)
    (h₁ : F.path k e i.succ = F.path k f j.succ) : e = f ∧ i = j := by
  have hij : i = j := by
    apply Fin.ext
    simpa only [level_path, Fin.val_castSucc] using congrArg (F.level k) h₀
  subst j
  refine ⟨?_, rfl⟩
  have hik : i.val ≠ k := Nat.ne_of_lt i.isLt
  by_cases hi : i.val = 0
  · by_cases hl : i.val + 1 = k
    · have hs : F.net.src e = F.net.src f := by simpa [path, hi, old] using h₀
      have hk : k ≠ 0 := by omega
      have hd : F.net.dst e = F.net.dst f := by simpa [path, hl, hk, old] using h₁
      exact F.net.unique e f (Or.inl ⟨hs, hd⟩)
    · have hp : (e, (⟨i.val, by omega⟩ : Fin (k - 1))) = (f, ⟨i.val, by omega⟩) := by
        simpa [path, hl, inside] using h₁
      exact congrArg Prod.fst hp
  · have hp : (e, (⟨i.val - 1, by omega⟩ : Fin (k - 1))) =
        (f, ⟨i.val - 1, by omega⟩) := by
      simpa [path, hi, hik, inside] using h₀
    exact congrArg Prod.fst hp

def rawSrc (k : ℕ) : F.AEdge k → F.AVertex k :=
  Sum.elim (fun p => F.path k p.1 p.2.castSucc) (fun v => F.anchor k (F.anchorOf v))
def rawDst (k : ℕ) : F.AEdge k → F.AVertex k :=
  Sum.elim (fun p => F.path k p.1 p.2.succ) (fun v => F.old k v.val)

theorem path_ne_anchor (k : ℕ) (e : E) (j : Fin (k + 1)) (c : F.Anchor) :
    F.path k e j ≠ F.anchor k c := by
  unfold path
  split_ifs <;> simp [old, inside, anchor]

def rawNet (k : ℕ) : EdgeGraph (F.AVertex k) (F.AEdge k) where
  src := F.rawSrc k
  dst := F.rawDst k
  ne p := by
    rcases p with ⟨e, i⟩ | v
    · intro h
      change F.path k e i.castSucc = F.path k e i.succ at h
      have := congrArg Fin.val (F.path_injective k e h)
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega
    · simp [rawSrc, rawDst, anchor, old]
  unique p q h := by
    rcases p with ⟨e, i⟩ | v <;> rcases q with ⟨f, j⟩ | w
    · rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · have hp := F.path_edge_unique hs hd
        exact congrArg Sum.inl (Prod.ext hp.1 hp.2)
      · have h₀ := congrArg (F.level k) hs
        have h₁ := congrArg (F.level k) hd
        simp only [rawSrc, rawDst, Sum.elim_inl, level_path,
          Fin.val_castSucc, Fin.val_succ] at h₀ h₁
        omega
    · rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact (F.path_ne_anchor k e i.castSucc _ hs).elim
      · exact (F.path_ne_anchor k e i.succ _ hd).elim
    · rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact (F.path_ne_anchor k f j.castSucc _ hs.symm).elim
      · exact (F.path_ne_anchor k f j.succ _ hs.symm).elim
    · rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · have hv : v.val = w.val := by simpa [rawDst, old] using hd
        exact congrArg Sum.inr (Subtype.ext hv)
      · simp [rawSrc, rawDst, anchor, old] at hs

def aRoot (k : ℕ) : F.AVertex k → Prop :=
  Sum.elim F.root (Sum.elim (fun _ => False) (fun _ => True))

/-- At even lengths all old vertices have color zero; at odd lengths their
original colors are retained. -/
def aColor (k : ℕ) : F.AVertex k → Fin 2 :=
  Sum.elim (fun v => ⟨(k * (F.color v).val) % 2, Nat.mod_lt _ (by decide)⟩)
    (Sum.elim (fun p => ⟨(p.2.val + 1) % 2, Nat.mod_lt _ (by decide)⟩)
      (fun c => ⟨(k * c.val.val + 1) % 2, Nat.mod_lt _ (by decide)⟩))

theorem aColor_path (k : ℕ) (e : E) (j : Fin (k + 1)) :
    (F.aColor k (F.path k e j)).val = j.val % 2 := by
  unfold path
  split_ifs with h₀ h₁
  · simp [aColor, old, F.src_color, h₀]
  · simp [aColor, old, F.dst_color, h₁]
  · have h : j.val - 1 + 1 = j.val := by omega
    simp [aColor, inside, h]

theorem aColor_proper (k : ℕ) (p : F.AEdge k) :
    F.aColor k ((F.rawNet k).src p) ≠ F.aColor k ((F.rawNet k).dst p) := by
  intro h
  have h := congrArg Fin.val h
  rcases p with ⟨e, i⟩ | v
  · simp only [rawNet, rawSrc, rawDst, Sum.elim_inl, aColor_path,
      Fin.val_castSucc, Fin.val_succ] at h
    omega
  · simp only [rawNet, rawSrc, rawDst, Sum.elim_inr, aColor, anchor,
      old, anchorOf, Sum.elim_inl] at h
    omega

/-- The actual rooted operation, with empty anchor classes omitted. -/
def Ak (k : ℕ) : Frame (F.AVertex k) (F.AEdge k) :=
  ofColor (F.rawNet k) (F.aRoot k) (F.aColor k) (F.aColor_proper k)

@[simp] theorem Ak_graph (k : ℕ) : (F.Ak k).graph = (F.rawNet k).graph :=
  (F.rawNet k).orient_graph _
@[simp] theorem Ak_incident [Fintype E] [Finite V] (k : ℕ) (S : Finset (F.AVertex k)) :
    (F.Ak k).net.incident S = (F.rawNet k).incident S :=
  (F.rawNet k).orient_incident _ _

noncomputable def aNonrootEquiv (k : ℕ) :
    (F.Ak k).Nonroot ≃ F.Nonroot ⊕ (E × Fin (k - 1)) where
  toFun v := match v with
    | ⟨.inl v, h⟩ => .inl ⟨v, h⟩
    | ⟨.inr (.inl p), _⟩ => .inr p
    | ⟨.inr (.inr _), h⟩ => False.elim (h trivial)
  invFun v := match v with
    | .inl v => ⟨F.old k v.val, v.property⟩
    | .inr (e, i) => ⟨F.inside k e i, not_false⟩
  left_inv := by
    rintro ⟨v | (⟨e, i⟩ | c), h⟩
    · rfl
    · rfl
    · exact (h trivial).elim
  right_inv := by rintro (v | p) <;> rfl

theorem Ak_a [Finite V] [Fintype E] (k : ℕ) :
    (F.Ak k).a = F.a + (k - 1) * F.b := by
  rw [a, Fintype.card_congr (F.aNonrootEquiv k)]
  simp [a, b, Nat.mul_comm]

theorem Ak_b [Finite V] [Fintype E] (k : ℕ) :
    (F.Ak k).b = F.a + k * F.b := by simp [b, a, AEdge, Nat.mul_comm, Nat.add_comm]

end Frame
end RootedGraph
