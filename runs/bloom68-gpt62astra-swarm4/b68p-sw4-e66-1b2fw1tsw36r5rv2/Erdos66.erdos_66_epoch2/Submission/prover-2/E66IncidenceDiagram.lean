import Submission.E66IncidenceComponents

/-! A partition of the **actual old word** into doubly ended paths and alternating
cycles. Paths are named by promoted y in physical order; the cut is the central old
unit. The incidence coordinates, including all internal y's, are bijective. -/
noncomputable section
namespace E66Incidence.Overlay
open E66Layout
open scoped Classical
variable {L M : Layout} {w : ℕ} (D : Overlay L M w)
abbrev cut (i : D.Hole) := D.armLen (D.left i)
abbrev pathLen (i : D.Hole) := D.cut i+1+D.armLen (D.right i)

/-- Trace one arm backwards, cross the single promoted old unit, trace the other out. -/
def onPath (i : D.Hole) (k : Fin (D.pathLen i+1)) : Σ t : D.routes.Sink, Fin (D.armLen t+1) :=
  if h : k.val ≤ D.cut i then ⟨D.left i,⟨D.cut i-k.val,by change _ < D.cut i+1; omega⟩⟩ else
    ⟨D.right i,⟨k.val-(D.cut i+1), by have := k.isLt; dsimp only [pathLen] at *; omega⟩⟩

def path (i : D.Hole) (k : Fin (D.pathLen i+1)) := D.arm (D.onPath i k).1 (D.onPath i k).2

theorem path_left (i : D.Hole) (k : Fin (D.pathLen i+1)) (u : Fin (D.cut i+1)) (h : k.val+u.val=D.cut i) :
    D.path i k = D.arm (D.left i) u := by
  unfold path onPath; rw [dif_pos (show k.val ≤ D.cut i by omega)]; congr 1; apply Fin.ext; dsimp only; omega

theorem path_right (i : D.Hole) (k : Fin (D.pathLen i+1)) (u : Fin (D.armLen (D.right i)+1))
    (h : k.val=D.cut i+1+u.val) : D.path i k = D.arm (D.right i) u := by
  unfold path onPath; rw [dif_neg (show ¬k.val ≤ D.cut i by omega)]; congr 1; apply Fin.ext; dsimp only; omega

theorem join_bij : Function.Bijective (fun z : Σ i : D.Hole, Fin (D.pathLen i+1) => D.onPath z.1 z.2) := by
  have l (i j : D.Hole) (h : D.left i = D.left j) : i=j := congrArg Prod.fst (D.ports.injective (a₁ := (i,false)) (a₂ := (j,false)) h)
  have r (i j : D.Hole) (h : D.right i = D.right j) : i=j := congrArg Prod.fst (D.ports.injective (a₁ := (i,true)) (a₂ := (j,true)) h)
  have ne (i j : D.Hole) (h : D.left i = D.right j) : False := Bool.noConfusion (congrArg Prod.snd (D.ports.injective (a₁ := (i,false)) (a₂ := (j,true)) h))
  constructor
  · rintro ⟨i,p⟩ ⟨j,q⟩ eq
    change D.onPath i p = D.onPath j q at eq
    unfold onPath at eq; split at eq <;> split at eq
    · obtain rfl := l i j (congrArg Sigma.fst eq); have e := congrArg (fun z : Σ t, Fin (D.armLen t+1) => z.2.val) eq
      change D.cut i-p.val=D.cut i-q.val at e; congr 1; apply Fin.ext; omega
    · exact (ne i j (congrArg Sigma.fst eq)).elim
    · exact (ne j i (congrArg Sigma.fst eq.symm)).elim
    · obtain rfl := r i j (congrArg Sigma.fst eq); have e := congrArg (fun z : Σ t, Fin (D.armLen t+1) => z.2.val) eq
      change p.val-(D.cut i+1)=q.val-(D.cut i+1) at e; congr 1; apply Fin.ext; omega
  · rintro ⟨t,u⟩; obtain ⟨⟨i,b⟩,rfl⟩ := D.ports.surjective t
    cases b with
    | false =>
      change Fin (D.cut i+1) at u
      let k : Fin (D.pathLen i+1) := ⟨D.cut i-u.val,by dsimp [pathLen]; omega⟩
      refine ⟨⟨i,k⟩,?_⟩; change D.onPath i k = ⟨D.left i,u⟩
      simp only [onPath,dif_pos (show k.val ≤ D.cut i from Nat.sub_le ..)]; congr 1; apply Fin.ext; dsimp only [k]; have hu : u.val ≤ D.cut i := Nat.lt_succ_iff.mp u.isLt; omega
    | true =>
      change Fin (D.armLen (D.right i)+1) at u
      let k : Fin (D.pathLen i+1) := ⟨D.cut i+1+u.val,by dsimp [pathLen]; omega⟩
      refine ⟨⟨i,k⟩,?_⟩; change D.onPath i k = ⟨D.right i,u⟩
      simp only [onPath,dif_neg (show ¬k.val ≤ D.cut i by dsimp [k]; omega)]; congr 1; apply Fin.ext; dsimp [k]; omega

theorem central (i : D.Hole) :
    D.path i ⟨D.cut i,by dsimp [pathLen]; omega⟩ = D.low (D.holeX i) ∧
    D.path i ⟨D.cut i+1,by dsimp [pathLen]; omega⟩ = D.low (D.holeY i) := by
  rw [D.path_left _ _ 0 (by simp),D.path_right _ _ 0 (by simp),D.arm_even _ _ 0 (by simp),D.arm_even _ _ 0 (by simp),
    D.routes.at_zero,D.routes.at_zero]; exact ⟨rfl,rfl⟩

abbrev Part := D.Hole ⊕ D.routes.Orbit
def Pos : D.Part → Type
  | .inl i => Fin (D.pathLen i+1)
  | .inr o => o.Item ⊕ o.Item
instance (p : D.Part) : Fintype (D.Pos p) := by cases p <;> unfold Pos <;> infer_instance

def loc : (p : D.Part) → D.Pos p → D.V
  | .inl i, k => D.path i k
  | .inr _, .inl x => D.low x.val
  | .inr o, .inr x => D.mid x.val (o.live x.property)

private theorem owner_arm (t : D.routes.Sink) (i : Fin (D.armLen t+1)) : D.routes.OnArm (D.owner (D.arm t i)) := by
  unfold arm; split
  · rw [D.owner_low]; exact D.routes.at_iff.mpr ⟨t,_,rfl⟩
  · dsimp only; rw [D.owner_mid _ (D.routes.at_succ t _).1]; exact D.routes.at_iff.mpr ⟨t,_,rfl⟩

theorem owner_path (i : D.Hole) (k : Fin (D.pathLen i+1)) : D.routes.OnArm (D.owner (D.path i k)) := D.owner_arm ..

theorem owner_orbit (o : D.routes.Orbit) (p : D.Pos (.inr o)) : D.owner (D.loc (.inr o) p) ∈ o.val := by
  cases p with
  | inl x => exact D.owner_low x.val ▸ x.property
  | inr x => exact D.owner_mid x.val (o.live x.2) ▸ x.property

private theorem orbit_inj (o : D.routes.Orbit) : Function.Injective (D.loc (.inr o)) := by
  rintro (x|x) (y|y) eq
  · have h := congrArg (fun t : D.V => t.val) eq; exact congrArg Sum.inl (Subtype.ext (Fin.ext h))
  · change D.low x.val = D.mid y.val (o.live y.2) at eq; exact ((D.low_lt x.val).not_ge (eq.symm ▸ D.mid_ge y.val (o.live y.2))).elim
  · change D.mid x.val (o.live x.2) = D.low y.val at eq; exact ((D.low_lt y.val).not_ge (eq ▸ D.mid_ge x.val (o.live x.2))).elim
  · exact congrArg Sum.inr (Subtype.ext (Fin.ext (D.p.injY (o.live x.2).1 (o.live y.2).1 (congrArg Fin.val eq))))

theorem disjoint : Function.Injective (fun z : Σ p, D.Pos p => D.loc z.1 z.2) := by
  have ne (i : D.Hole) (k : Fin (D.pathLen i+1)) (o : D.routes.Orbit) (p : D.Pos (.inr o)) :
      D.path i k ≠ D.loc (.inr o) p := fun h => o.core (D.owner_orbit o p) (h ▸ D.owner_path i k)
  rintro ⟨i,k⟩ ⟨j,u⟩ eq; cases i with
  | inl i => cases j with
    | inl j =>
      have e : D.onPath i k = D.onPath j u := D.arm_inj eq
      have h : (⟨i,k⟩ : Σ t, Fin (D.pathLen t+1)) = ⟨j,u⟩ := D.join_bij.1 e
      cases h; rfl
    | inr o => exact (ne i k o u eq).elim
  | inr o => cases j with
    | inl i => exact (ne i u o k eq.symm).elim
    | inr s =>
      change D.loc (.inr o) k = D.loc (.inr s) u at eq
      obtain rfl := o.eq_of_mem (D.owner_orbit o k) (eq.symm ▸ D.owner_orbit s u)
      obtain rfl := D.orbit_inj o eq; rfl

theorem covers (v : D.V) : ∃ p k, D.loc p k = v := by
  let x := D.owner v
  by_cases arm : D.routes.OnArm x
  · obtain ⟨t,k,hk⟩ := D.routes.at_iff.mp arm
    have emit (u : Fin (D.armLen t+1)) (h : D.arm t u = v) : ∃ p k, D.loc p k=v := by
      obtain ⟨⟨i,j⟩,ej⟩ := D.join_bij.2 ⟨t,u⟩; refine ⟨.inl i,j,?_⟩
      exact (congrArg (fun z : Σ t, Fin (D.armLen t+1) => D.arm z.1 z.2) ej).trans h
    rcases D.low_or_mid v with lo | ⟨hx,hi⟩
    · let j : Fin (D.armLen t+1) := ⟨2*k.val,by have := k.isLt; dsimp [armLen]; omega⟩
      exact emit j ((D.arm_even _ _ k rfl).trans ((congrArg D.low hk).trans lo))
    · have kn : k.val ≠ 0 := by
        intro e; have eq : k=0 := Fin.ext e; rw [eq,D.routes.at_zero] at hk
        exact t.property (hk ▸ hx)
      let m : Fin (D.routes.len t) := ⟨k.val-1,by have := k.isLt; omega⟩
      have em : m.succ=k := Fin.ext (by change k.val-1+1=k.val; omega)
      let j : Fin (D.armLen t+1) := ⟨2*m.val+1,by have := m.isLt; dsimp [armLen]; omega⟩
      apply emit j; rw [D.arm_odd _ _ m rfl]; apply Fin.ext
      change D.p.y (D.routes.atArm t m.succ).val=v.val
      rw [em,hk]; exact congrArg Fin.val hi
  · let o := D.routes.orbitOf arm
    let y : o.Item := ⟨x,D.routes.mem_orbitOf arm⟩
    rcases D.low_or_mid v with lo | ⟨_,hi⟩
    · exact ⟨.inr o,.inl y,lo⟩
    · exact ⟨.inr o,.inr y,hi⟩

theorem size : (∑ p, Fintype.card (D.Pos p)) = 2*D.a := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr
    (Equiv.ofBijective (fun z : Σ p, D.Pos p => D.loc z.1 z.2) ⟨D.disjoint,fun v =>
      (D.covers v).elim (fun i hi => hi.elim (fun k hk => ⟨⟨i,k⟩,hk⟩))⟩)
end E66Incidence.Overlay
