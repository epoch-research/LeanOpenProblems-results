import Submission.ChainTile

/-! # Two-ended path tests on the actual supported graph

`PathIn S k m` is an ordered simple path of length `m`, not just a pair of
roles with specified colours. Restriction, reversal and adding one fresh
adjacent label produce path tests with the original vertex names.
-/
namespace E571.Chain
open Finset SimpleGraph Piece

abbrev Next (S : Piece) (k : ℕ) (x y : Role) := Step S k x y ∨ Step S k y x

structure PathIn (S : Piece) (k m : ℕ) where
  atPos : ℕ → Role
  present : ∀ d ≤ m, atPos d ∈ S.verts k
  simple : Set.InjOn atPos (Set.Iic m)
  next : ∀ d < m, Next S k (atPos d) (atPos (d+1))

namespace PathIn
variable {S T : Piece} {k m : ℕ}

/-- A copy of the standard `pathGraph`, including its endpoints. -/
def copy (p : PathIn S k m) : (pathGraph (m+1)).Copy (S.graph k) where
  toHom := ⟨fun d => ⟨p.atPos d,p.present _ (by omega)⟩,by
    intro u v hv
    rw [pathGraph_adj] at hv
    change Next S k (p.atPos u.val) (p.atPos v.val)
    rcases hv with h|h
    · simpa only [← h] using p.next u.val (by omega)
    · simpa only [← h] using (p.next v.val (by omega)).symm⟩
  injective' := fun u v he => Fin.ext (p.simple (by exact Nat.le_of_lt_succ u.isLt)
    (by exact Nat.le_of_lt_succ v.isLt) (congrArg (fun x : S.Vertex k => x.val) he))

def restrict (p : PathIn S k m) (a j : ℕ) (hj : a+j ≤ m) : PathIn S k j where
  atPos d := p.atPos (a+d)
  present d h := p.present _ (by omega)
  simple := by intro x hx y hy he; exact Nat.add_left_cancel (p.simple (show a+x ≤ m by change x ≤ j at hx; omega)
    (show a+y ≤ m by change y ≤ j at hy; omega) he)
  next d h := by simpa only [Nat.add_assoc] using p.next (a+d) (by omega)

def reverse (p : PathIn S k m) : PathIn S k m where
  atPos d := p.atPos (m-d)
  present _ _ := p.present _ (Nat.sub_le ..)
  simple := by
    intro x hx y hy he
    have h := p.simple (show m-x ≤ m from Nat.sub_le ..) (show m-y ≤ m from Nat.sub_le ..) he
    change x ≤ m at hx; change y ≤ m at hy; omega
  next d hd := by
    have h := (p.next (m-(d+1)) (by omega)).symm
    simpa only [show m-(d+1)+1 = m-d by omega] using h

def mono (p : PathIn S k m) (ht : S ⊆ T) : PathIn T k m where
  atPos := p.atPos
  present d h := verts_mono ht k (p.present d h)
  simple := p.simple
  next d h := (p.next d h).imp (·.mono ht) (·.mono ht)

def cons (p : PathIn S k m) (x : Role) (hx : x ∈ S.verts k) (ha : Next S k x (p.atPos 0))
    (fresh : ∀ d ≤ m, x ≠ p.atPos d) : PathIn S k (m+1) where
  atPos := fun | 0 => x | d+1 => p.atPos d
  present := by rintro (_|d) hd; exacts [hx,p.present d (by omega)]
  simple := by
    rintro (_|d) hd (_|e) he h
    · rfl
    · exact (fresh e (Nat.le_of_succ_le_succ he) h).elim
    · exact (fresh d (Nat.le_of_succ_le_succ hd) h.symm).elim
    · exact congrArg Nat.succ (p.simple (Nat.le_of_succ_le_succ hd) (Nat.le_of_succ_le_succ he) h)
  next := by rintro (_|d) hd; exacts [ha,p.next d (by omega)]

def strand (s : Strand) (hs : s ∈ S) : PathIn S k (s.len k) where
  atPos := s.point k
  present _ hd := point_mem hs hd
  simple := point_injOn _
  next d hd := Or.inl ⟨s,hs,d,hd,rfl,rfl⟩

/-- All short path tests, including guard-to-subdivision paths. -/
def IsTest (_p : PathIn S k m) := 2 ≤ m ∧ m ≤ k
end PathIn

namespace Word
variable (W : Word) {l h : ℕ}

/-- Exactly one strand meets an active core, and the core is its end on
that side. -/
theorem point_eq_port {s : Strand} {d : ℕ} (ok : W.Valid l h) (e : End) (ex : W.Exits l h e)
    (hs : s ∈ W.tile l h) (hd : d ≤ s.len W.k) (hp : s.point W.k d = .core (port l h e)) :
    match e with
    | .left => s = .link (l-1) ∧ d = 0
    | .right => s = .link (h-1) ∧ d = W.k := by
  have hh := ok.2.1; have hk := W.hk
  cases e <;> cases s <;> by_cases hz : d = 0 <;> by_cases he : d = W.k <;>
    simp only [Exits] at ex <;> simp [Strand.point,hz,he,port,show W.k ≠ 0 by omega] at hp ⊢ <;>
    simp only [tile,mem_panel_guard,mem_panel_link,mem_panel_arm,left,right] at hs <;>
    (try split_ifs at hs) <;> omega

theorem port_only_neighbor (ok : W.Valid l h) (e : End) (ex : W.Exits l h e) {x : Role}
    (hn : Next (W.tile l h) W.k (.core (port l h e)) x) : x = W.penult l h e := by
  have hk := W.hk
  rcases hn with ⟨s,hs,d,hd,hp,hx⟩|⟨s,hs,d,hd,hx,hp⟩
  · have hm := W.point_eq_port ok e ex hs hd.le hp
    cases e <;> rcases hm with ⟨rfl,rfl⟩
    · simpa [Strand.point,penult,show 1 ≠ W.k by omega] using hx.symm
    · simp at hd
  · have hm := W.point_eq_port ok e ex hs hd hp
    cases e <;> dsimp only at hm
    · omega
    · obtain ⟨rfl,he⟩ := hm
      have he' : d = W.k-1 := by omega
      simpa [he',penult,Strand.point,show W.k-1 ≠ 0 by omega,show W.k-1 ≠ W.k by omega] using hx.symm

theorem penult_not_testRoot (e : End) : ¬ W.TestRoot l h (W.penult l h e) := by
  intro hh; rcases hh with perm|act
  · exact W.penult_private e perm
  · rcases W.mem_active.mp act with ⟨_,hh⟩|⟨_,hh⟩ <;> cases e <;> contradiction

theorem tile_independent (ok : W.Valid l h) : (W.testGraph l h).IsIndepSet (W.testRoots l h) := by
  intro x hx y hy _ ha
  have hx' := mem_roots.mp hx; have hy' := mem_roots.mp hy
  suffices one : ∀ {x y : (W.tile l h).Vertex W.k}, x.val ∈ W.active l h → W.TestRoot l h y.val →
      Next (W.tile l h) W.k x.val y.val → False by
    rcases hx' with px|ax
    · rcases hy' with py|ay
      · exact (Piece.independent (W.tile l h) W.k) (mem_roots.mpr px) (mem_roots.mpr py) ha.ne ha
      · exact one ay (Or.inl px) ha.symm
    · exact one ax hy' ha
  intro x y ax hy hxy
  obtain ⟨e,he,hx⟩ := W.active_iff_port.mp ax
  rw [hx] at hxy
  exact W.penult_not_testRoot e ((W.port_only_neighbor ok e he hxy) ▸ hy)

end Word
end E571.Chain
