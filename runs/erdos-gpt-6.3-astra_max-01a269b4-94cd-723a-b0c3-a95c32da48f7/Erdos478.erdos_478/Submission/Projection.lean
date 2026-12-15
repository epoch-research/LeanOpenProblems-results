import Submission.Elimination

/-!
# Projection estimate for short repeated pairs

An admissible point consists of two extension lengths and a solution of a ratio equation.
A collision of projected points with *related* extension lengths gives only `h³` choices
for the second point. For *unrelated* lengths we count all collisions, using the elimination
bound on the number of possible base points and then the degrees in the remaining variables.
-/

namespace Erdos478
noncomputable section
open Finset

structure Point (K : Type*) where
  a : ℕ × ℕ
  x : K
  y : K

namespace Point
variable {K : Type*} [Field K] {d h N p : ℕ} {ζ : K}

def valid (d h N : ℕ) (u : Point K) : Prop :=
  parameter h N u.a ∧ curve d h u.a.1 u.x u.y

def proj (u : Point K) : K × K := (u.x, ratio u.a u.x u.y)

omit [Field K] in
lemma ext' {u v : Point K} (ha : u.a = v.a) (hx : u.x = v.x) (hy : u.y = v.y) : u = v := by
  cases u; cases v; congr

lemma proj_x {u v : Point K} (e : proj u = proj v) : u.x = v.x := congrArg Prod.fst e

lemma proj_y {u v : Point K} (e : proj u = proj v) :
    ratio u.a u.x u.y = ratio v.a v.x v.y := congrArg Prod.snd e

lemma cap_partner [CharP K p] (hz : IsPrimitiveRoot ζ h) (hh : 0 < h) (hd : h ≤ d)
    (hp : d < p) (hNp : N*N ≤ p) (u : Point K) :
    Cap (fun v => valid d h N v ∧ proj u = proj v ∧ related ζ d h u.a v.a) (h^3) := by
  rw [show h^3 = h*h*h by ring]
  refine Cap.split Point.a (cap_related hz hh hd hp hNp u.a) (fun v h => ⟨h.1.1,h.2.2⟩) ?_
  intro b _
  refine Cap.inj Point.y (cap_curve hh d b.1 u.x) ?_ ?_
  · rintro v ⟨⟨hv,he,_⟩,rfl⟩
    rw [proj_x he]
    exact hv.2
  · rintro v w ⟨⟨_,he,_⟩,ha⟩ ⟨⟨_,he',_⟩,ha'⟩ hy
    exact ext' (ha.trans ha'.symm) ((proj_x he).symm.trans (proj_x he')) hy

def separated (ζ : K) (d h N : ℕ) (q : Point K × Point K) : Prop :=
  valid d h N q.1 ∧ valid d h N q.2 ∧ proj q.1 = proj q.2 ∧ ¬related ζ d h q.1.a q.2.a

lemma cap_separated [IsAlgClosed K] (hz : IsPrimitiveRoot ζ h) (hh : 0 < h) (hd : h ≤ d)
    (hN : d ≤ N) : Cap (separated ζ d h N) (6 * N^5 * d^7) := by
  let Q := fun q : (ℕ × ℕ) × (ℕ × ℕ) => (parameter h N q.1 ∧ parameter h N q.2) ∧
    ¬related ζ d h q.1 q.2
  have hQ : Cap Q (N*N*(N*N)) := ((cap_parameter h N).prod (cap_parameter h N)).of_imp
    (fun _ hx => hx.1)
  have hsize : N*N*(N*N) * (6*N*d^5 * (h*h)) ≤ 6*N^5*d^7 := by
    calc
      _ ≤ N*N*(N*N) * (6*N*d^5 * (d*d)) := by gcongr
      _ = _ := by ring
  apply Cap.mono _ hsize
  refine Cap.split (fun q => (q.1.a,q.2.a)) hQ
    (fun q h => ⟨⟨h.1.1,h.2.1.1⟩,h.2.2.2⟩) ?_
  rintro ⟨a,b⟩ ⟨⟨ha,hb⟩,hn⟩
  refine Cap.split (fun q => q.1.x) (cap_touches hz hh hd hN ha hb hn) ?_ ?_
  · rintro ⟨u,v⟩ ⟨⟨hu,hv,he,_⟩,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    refine ⟨u.y,v.y,hu.2,?_,?_⟩
    · rw [proj_x he]
      exact hv.2
    · exact (proj_y he).trans (by rw [proj_x he])
  intro x _
  refine Cap.inj (fun q => (q.1.y,q.2.y))
    ((cap_curve hh d a.1 x).prod (cap_curve hh d b.1 x)) ?_ ?_
  · rintro ⟨u,v⟩ ⟨⟨⟨hu,hv,he,_⟩,e⟩,rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨hu.2, by rw [proj_x he]; exact hv.2⟩
  · rintro ⟨u,v⟩ ⟨r,s⟩ ⟨⟨⟨_,_,he,_⟩,e⟩,hx⟩ ⟨⟨⟨_,_,he',_⟩,e'⟩,hx'⟩ hy
    have hxx : u.x = r.x := hx.trans hx'.symm
    obtain ⟨ha,hb⟩ := Prod.mk.inj (e.trans e'.symm)
    obtain ⟨hy,hy'⟩ := Prod.mk.inj hy
    exact Prod.ext (ext' ha hxx hy) (ext' hb ((proj_x he).symm.trans (hxx.trans (proj_x he'))) hy')

theorem collision_bound [IsAlgClosed K] [CharP K p] [DecidableEq K]
    (hh : 0 < h) (hd : h ≤ d) (hN : d ≤ N) (hp : d < p) (hNp : N*N ≤ p)
    (T : Finset (Point K)) (hT : ∀ u ∈ T, valid d h N u) :
    #(coll T proj) ≤ #T * h^3 + 6 * N^5 * d^7 := by
  have : NeZero (h:K) := ⟨char_small hh (hd.trans_lt hp)⟩
  obtain ⟨ζ,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K h
  let P := fun q : Point K × Point K => q.1 ∈ T ∧ valid d h N q.2 ∧
    proj q.1 = proj q.2 ∧ related ζ d h q.1.a q.2.a
  have hc : Cap P (#T * h^3) := by
    refine Cap.split Prod.fst (Cap.mem T) (fun p h => h.1) ?_
    intro u _
    refine Cap.inj Prod.snd (cap_partner hz hh hd hp hNp u) ?_
      (fun _ _ h h' e => Prod.ext (h.2.trans h'.2.symm) e)
    rintro q ⟨hq,rfl⟩
    exact hq.2
  apply hc.disj (cap_separated hz hh hd hN)
  intro q hq
  obtain ⟨hu,hv,he⟩ := mem_coll.mp hq
  by_cases hr : related ζ d h q.1.a q.2.a
  · exact Or.inl ⟨hu,hT _ hv,he,hr⟩
  · exact Or.inr ⟨hT _ hu,hT _ hv,he,hr⟩

/-- A bound on the size of a family satisfying the repeated-pair equations when the
projected outputs lie in a small set. -/
theorem projection [IsAlgClosed K] [CharP K p]
    (hh : 0 < h) (hd : h ≤ d) (hN : d ≤ N) (hp : d < p) (hNp : N*N ≤ p)
    (T : Finset (Point K)) (hT : ∀ u ∈ T, valid d h N u) {Q : K × K → Prop} {B : ℕ}
    (hQ : Cap Q B) (hq : ∀ u ∈ T, Q (proj u)) :
    (#T)^2 ≤ B * (#T * h^3 + 6 * N^5 * d^7) := by
  classical
  have hI : #(T.image proj) ≤ B := by
    apply hQ
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact hq u hu
  exact (collision_sq T proj).trans (Nat.mul_le_mul hI (collision_bound hh hd hN hp hNp T hT))

end Point
end
end Erdos478
