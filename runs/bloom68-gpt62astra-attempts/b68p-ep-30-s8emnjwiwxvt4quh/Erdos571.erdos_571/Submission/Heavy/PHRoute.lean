import Submission.Heavy.PHTerms

namespace PP.PH
noncomputable section
open Classical

/-- A symbolic link walk. Positions in `(0,n)` are never common leaves. -/
structure Way (lo : ℕ) (p : Node) (a : ℕ → Pos) (n : ℕ) (q : Node) where
  path : ℕ → Node
  first : path 0 = p
  last : path n = q
  edge : ∀ i < n, Edge (path i) (path (i+1))
  named : ∀ i, 0 < i → i ≤ n → name lo (path i) = a i
  inner : ∀ i, 0 < i → i < n → (path i).2 ≠ .leaf

def Way.nil {lo p a} : Way lo p a 0 p := ⟨fun _ => p,rfl,rfl,by omega,by omega,by omega⟩

def Way.pre {lo p a n q} {v : Node} (w : Way lo v (fun i => a (i+1)) n q)
    (he : Edge p v) (hv : name lo v = a 1) (hn : 0 < n → v.2 ≠ .leaf) : Way lo p a (n+1) q where
  path := fun i => Nat.casesOn i p w.path
  first := rfl
  last := w.last
  edge := by
    rintro (_|i) hi
    · change Edge p (w.path 0); rwa [w.first]
    · exact w.edge i (by omega)
  named := by
    rintro (_|(_|i)) h hi
    · omega
    · change name lo (w.path 0) = _; rwa [w.first]
    · exact w.named _ (by omega) (by omega)
  inner := by
    rintro (_|(_|i)) h hi
    · omega
    · change (w.path 0).2 ≠ .leaf; rw [w.first]; exact hn (by omega)
    · exact w.inner _ (by omega) (by omega)

def Way.one {lo p a v} (he : Edge p v) (hv : name lo v = a 1) : Way lo p a 1 v :=
  Way.pre Way.nil he hv (by omega)

private theorem star₁ {p : Job} (h : p.Valid ∧ p.B) (m b r) : Edge p.M (Job.star p m b r).I :=
  ⟨p.star m b r,h,by simp [arcs]⟩
private theorem star₂ {p : Job} (h : p.Valid ∧ p.B) (m b r) : Edge (Job.star p m b r).I (Job.star p m b r).M :=
  ⟨p.star m b r,h,by simp [arcs]⟩
private theorem star₃ {p : Job} (h : p.Valid ∧ p.B) (m b r) : Edge (Job.star p m b r).M (Job.star p m b r).R :=
  ⟨p.star m b r,h,by simp [arcs]⟩
private theorem fork₁ {p : Job} (h : p.Valid ∧ p.B) (a b) : Edge p.M (Job.fork p a b).M :=
  ⟨p.fork a b,h,by simp [arcs]⟩
private theorem fork₂ {p : Job} (h : p.Valid ∧ p.B) (a b) : Edge (Job.fork p a b).M (Job.fork p a b).R :=
  ⟨p.fork a b,h,by simp [arcs]⟩

def Ends (lo n : ℕ) : Option Pos → Node → Prop
  | none,q => q.2 = .leaf
  | some r,q => q.2 = .main ∧ name lo q.1.R = r ∧ Edge q q.1.R ∧ (n = 2 → q.1.B)

private lemma Ends.weaken {lo n n' r q} (h : Ends lo n r q) (hn : n' ≠ 2) : Ends lo n' r q := by
  cases r with
  | none => exact h
  | some r => exact ⟨h.1,h.2.1,h.2.2.1,fun e => (hn e).elim⟩

private theorem routeB (lo : ℕ) (p : Job) (hp : p.Valid ∧ p.B) (a : ℕ → Pos) (n : ℕ)
    (hn : 2 ≤ n) (r : Option Pos) : ∃ q, Nonempty (Way lo p.M a n q) ∧ Ends lo n r q := by
  match n, r with
  | 0,_ | 1,_ => omega
  | 2,none =>
    let j := p.fork (a 1) (a 2)
    refine ⟨j.R,⟨Way.pre (v := j.M) (Way.one (fork₂ hp ..) rfl) (fork₁ hp ..) rfl (by simp)⟩,rfl⟩
  | 2,some r =>
    let j := p.star (a 1) (a 2) r
    refine ⟨j.M,⟨Way.pre (v := j.I) (Way.one (star₂ hp ..) rfl) (star₁ hp ..) rfl (by simp)⟩,
      rfl,rfl,star₃ hp ..,by simp [j]⟩
  | 3,none =>
    let j := p.star (a 1) (a 2) (a 3)
    refine ⟨j.R,⟨Way.pre (v := j.I) (Way.pre (v := j.M) (Way.one (star₃ hp ..) rfl)
      (star₂ hp ..) rfl (by simp)) (star₁ hp ..) rfl (by simp)⟩,rfl⟩
  | 3,some r =>
    let j := p.star (a 1) (a 2) (a 0)
    let k := j.fork (a 3) r
    have hj : j.Valid ∧ j.B := ⟨hp,trivial⟩
    refine ⟨k.M,⟨Way.pre (v := j.I) (Way.pre (v := j.M) (Way.one (fork₁ hj ..) rfl)
      (star₂ hp ..) rfl (by simp)) (star₁ hp ..) rfl (by simp)⟩,rfl,rfl,fork₂ hj ..,by simp⟩
  | n+4,r =>
    let j := p.star (a 1) (a 2) (a 0)
    obtain ⟨q,⟨w⟩,hq⟩ := routeB lo j ⟨hp,trivial⟩ (fun i => a (i+2)) (n+2) (by omega) r
    refine ⟨q,⟨Way.pre (v := j.I) (Way.pre w (star₂ hp ..) rfl (by simp [j])) (star₁ hp ..) rfl (by simp [j])⟩,
      hq.weaken (by omega)⟩
termination_by n

theorem route (lo : ℕ) (p : Job) (hp : p.Valid) (a : ℕ → Pos) (n : ℕ) (hn : 2 ≤ n)
    (hr : p.B ∨ 3 ≤ n) (r : Option Pos) : ∃ q, Nonempty (Way lo p.M a n q) ∧ Ends lo n r q := by
  by_cases hb : p.B
  · exact routeB lo p ⟨hp,hb⟩ a n hn r
  have h3 := hr.resolve_left hb
  obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
  let j := p.bud (a 1)
  have hj : j.Valid := ⟨hp,hb⟩
  obtain ⟨q,⟨w⟩,hq⟩ := routeB lo j ⟨hj,trivial⟩ (fun i => a (i+1)) n (by omega) r
  exact ⟨q,⟨Way.pre w ⟨j,hj,by simp [arcs,j]⟩ rfl (by simp [j])⟩,hq.weaken (by omega)⟩

lemma Edge.valid {x y : Node} (he : Edge x y) : x.1.Valid ∧ y.1.Valid := by
  obtain ⟨j,hj,hm⟩ := he
  cases j <;> simp only [arcs,List.mem_cons,Prod.mk.injEq] at hm <;>
    rcases hm with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> subst_vars <;> simp_all

end
end PP.PH
