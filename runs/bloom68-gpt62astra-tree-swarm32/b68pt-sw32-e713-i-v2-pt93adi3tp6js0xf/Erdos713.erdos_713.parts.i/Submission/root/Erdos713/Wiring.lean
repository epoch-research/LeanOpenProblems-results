import Submission.Erdos713.HubTemplate
import Submission.Erdos713.Reserve

/-! # Assigning disjoint equality turns, their centers, and controller mates -/
namespace Erdos713.BoolNet
open E713 Pattern Finset SimpleGraph
open scoped Classical

namespace WireIdx

def pre {k : ℕ} (j : Fin k) : Fin (2*k+2) := ⟨2*j.val,by omega⟩
def wing {k : ℕ} (j : Fin k) : Fin (2*k+2) := ⟨2*j.val+1,by omega⟩
def val {k : ℕ} (j : Fin k) : Fin (2*k+2) := ⟨2*j.val+2,by omega⟩
def int (k : ℕ) : Fin (2*k) ↪ Fin (2*k+2) where
  toFun i := ⟨i.val+1,by omega⟩
  inj' := by intro i j h; apply Fin.ext; simpa using congrArg (Fin.val ·) h

def wi {k : ℕ} (j : Fin k) : Fin (2*k) := ⟨2*j.val,by omega⟩
def vi {k : ℕ} (j : Fin k) : Fin (2*k) := ⟨2*j.val+1,by omega⟩

end WireIdx

/-- Path in the ambient graph with good marked turns, avoiding an arbitrary
small set at all its interior vertices. The endpoint `x` is the right role. -/
def wireSafeWith {V : Type*} (G : SimpleGraph V) (turn : V → V → V → Prop)
    (k T : ℕ) (x y : V) :=
  ∀ S : Finset V, S.card ≤ T → ∃ p : Fin (2*k+2) ↪ V,
    p 0 = x ∧ p (Fin.last (2*k+1)) = y ∧
    (∀ i : Fin (2*k+1), G.Adj (p i.castSucc) (p i.succ)) ∧
    (∀ j : Fin k, turn (p (WireIdx.pre j)) (p (WireIdx.wing j)) (p (WireIdx.val j))) ∧
    (∀ i : Fin (2*k), p (WireIdx.int k i) ∉ S)

private abbrev St₁ (F : Pattern) (k : ℕ) := F.Role ⊕ F.IEdge × Fin (2*k)
private abbrev St₂ (F : Pattern) (k : ℕ) := St₁ F k ⊕ (F.IEdge × Fin k) × Bool
private abbrev St₃ (F : Pattern) (k : ℕ) := St₂ F k ⊕ F.Role × Unit

private def cellKey {F : Pattern} {k : ℕ} (e : F.IEdge) (j : Fin k) : Cell → St₃ F k
  | .value => .inl (.inl (.inr (e, WireIdx.vi j)))
  | .wing false => .inl (.inl (.inr (e, WireIdx.wi j)))
  | .wing true => .inl (.inr ((e,j), false))
  | .center => .inl (.inr ((e,j), true))

private def coreKey {F : Pattern} {k : ℕ} : Core F k → St₃ F k
  | .role r => .inl (.inl (.inl r))
  | .mate r => .inr (r,())
  | .atCell e j c => cellKey e j c

private theorem key_inj {F : Pattern} {k : ℕ} : Function.Injective (@coreKey F k) := by
  rintro (r|r|⟨e,j,(t|t|t)⟩) (s|s|⟨f,i,(u|u|u)⟩) h <;>
    (try cases t) <;> (try cases u) <;>
    simp_all [coreKey,cellKey,WireIdx.vi,WireIdx.wi,Fin.ext_iff] <;> omega

private def bEmb {V : Type*} (a b : V) (h : a ≠ b) : Bool ↪ V where
  toFun x := if x then b else a
  inj' := by rintro (u|u) (u|u) <;> simp [Ne.symm h,h]

/-- Deterministic assignment of all core vertices from a role embedding and
robust marked paths. `hturn` describes realizability of a marked turn outside
an arbitrary set strictly smaller than `T`. -/
theorem wire_core_arcs {V : Type*} [Fintype V] (G : SimpleGraph V) (F : Pattern)
    (k T : ℕ) (turn : V → V → V → Prop) (r : F.Role ↪ V)
    (hT : 2 * Fintype.card F.Role + 4*(k*F.edgeCount) + 2 ≤ T)
    (hdeg : ∀ x, T ≤ G.degree x)
    (hturn : ∀ {a u b}, turn a u b → ∀ S : Finset V, S.card < T →
      ∃ v ∉ S, ∃ x ∉ S, G.Adj a v ∧ G.Adj b v ∧ G.Adj u x ∧ G.Adj v x)
    (paths : ∀ e, wireSafeWith G turn k T (r (.inr (F.right e))) (r (.inl (F.left e)))) :
    ∃ q : Core F k ↪ V,
      (∀ i, q (.role i) = r i) ∧
      (∀ b : Book F k, G.Adj (q b.left) (q b.right)) ∧
      (∀ e j s, G.Adj (q (.prev e j)) (q (.atCell e j (.wing s)))) ∧
      (∀ e j s, G.Adj (q (.atCell e j .value)) (q (.atCell e j (.wing s)))) ∧
      ∀ e, G.Adj (q (.last k e)) (q (.role (.inl (F.left e)))) := by
  classical
  let act (e : F.IEdge) (p : Fin (2*k+2) ↪ V) :=
    p 0 = r (.inr (F.right e)) ∧ p (Fin.last (2*k+1)) = r (.inl (F.left e)) ∧
    (∀ i : Fin (2*k+1), G.Adj (p i.castSucc) (p i.succ)) ∧
    ∀ j : Fin k, turn (p (WireIdx.pre j)) (p (WireIdx.wing j)) (p (WireIdx.val j))
  obtain ⟨p,f₁,g₁,f₁l,f₁r⟩ := graft_footprints (A := F.Role) (I := F.IEdge)
    (B := Fin (2*k)) r (fun _ (w : Fin (2*k+2) ↪ V) => (WireIdx.int k).trans w) act
    (by
      intro e S hS
      have hc : Fintype.card F.Role + Fintype.card F.IEdge * Fintype.card (Fin (2*k)) ≤ T := by
        simpa [IEdge, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
          (show Fintype.card F.Role + F.edgeCount*(2*k) ≤ T by nlinarith)
      obtain ⟨w,h0,hL,hs,ht,hw⟩ := paths e S (hS.trans hc)
      exact ⟨w, ⟨h0,hL,hs,ht⟩, hw⟩)
  let test (i : F.IEdge × Fin k) (w : Bool ↪ V) :=
    G.Adj (p i.1 (WireIdx.pre i.2)) (w false) ∧
    G.Adj (p i.1 (WireIdx.val i.2)) (w false) ∧
    G.Adj (p i.1 (WireIdx.wing i.2)) (w true) ∧ G.Adj (w false) (w true)
  obtain ⟨z,f₂,g₂,f₂l,f₂r⟩ := graft_footprints (A := St₁ F k) (I := F.IEdge × Fin k)
    (B := Bool) f₁ (fun _ (w : Bool ↪ V) => w) test (by
      intro i S hS
      have hc : S.card < T := by
        simp [St₁, IEdge, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at hS
        simp [Role] at hT
        nlinarith
      obtain ⟨v,hv,x,hx,hav,hbv,hux,hvx⟩ := hturn ((g₁ i.1).2.2.2 i.2) S hc
      exact ⟨bEmb v x hvx.ne, ⟨hav,hbv,hux,hvx⟩, by rintro (t|t) <;> assumption⟩)
  obtain ⟨w,f₃,g₃,f₃l,f₃r⟩ := graft_footprints (A := St₂ F k) (I := F.Role)
    (B := Unit) f₂ (fun _ (w : Unit ↪ V) => w) (fun i w => G.Adj (r i) (w ())) (by
      intro i S hS
      have hc : S.card < T := by
        simp [St₂, St₁, IEdge, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at hS
        simp [Role] at hT
        nlinarith
      obtain ⟨v,hv,hm⟩ := wiring_choose_not_mem (G.neighborFinset (r i)) S (hc.trans_le (hdeg _))
      exact ⟨⟨fun _ => v, Function.injective_of_subsingleton _⟩, (G.mem_neighborFinset ..).mp hv,
        fun _ => hm⟩)
  let q : Core F k ↪ V := (⟨coreKey, key_inj⟩ : Core F k ↪ St₃ F k).trans f₃
  have hr (i) : q (.role i) = r i := by simp [q,coreKey,f₃l,f₂l,f₁l]
  have hm (i) : q (.mate i) = w i () := by simp [q,coreKey,f₃r]
  have hval (e j) : q (.atCell e j .value) = p e (WireIdx.val j) := by
    simp [q,coreKey,cellKey,f₃l,f₂l,f₁r]
    rfl
  have hwi (e j) : q (.atCell e j (.wing false)) = p e (WireIdx.wing j) := by
    simp [q,coreKey,cellKey,f₃l,f₂l,f₁r]
    rfl
  have hwo (e j) : q (.atCell e j (.wing true)) = z (e,j) false := by simp [q,coreKey,cellKey,f₃l,f₂r]
  have hce (e j) : q (.atCell e j .center) = z (e,j) true := by simp [q,coreKey,cellKey,f₃l,f₂r]
  have hpre (e j) : q (.prev e j) = p e (WireIdx.pre j) := by
    unfold Core.prev
    split
    · rename_i h; rw [hr, ←(g₁ e).1]; congr 1; apply Fin.ext; simp [WireIdx.pre,h]
    · rename_i h; rw [hval]; congr 1; apply Fin.ext; simp [WireIdx.pre,WireIdx.val]; omega
  have hlast (e) : q (.last k e) = p e ⟨2*k,by omega⟩ := by
    unfold Core.last
    split
    · rename_i h; rw [hr, ←(g₁ e).1]; congr 1; apply Fin.ext; simp [h]
    · rename_i h; rw [hval]; congr 1; apply Fin.ext; simp [WireIdx.val]; omega
  refine ⟨q,hr,?_,?_,?_,?_⟩
  · rintro (i | ⟨e,j,s⟩)
    · simpa [Book.left,Book.right,hr,hm] using g₃ i
    · cases s
      · simpa [Book.left,Book.right,hwi,hce] using (g₂ (e,j)).2.2.1.symm
      · simpa [Book.left,Book.right,hwo,hce] using (g₂ (e,j)).2.2.2.symm
  · rintro e j (s|s)
    · simpa [hpre,hwi,WireIdx.pre,WireIdx.wing] using (g₁ e).2.2.1 ⟨2*j.val,by omega⟩
    · simpa [hpre,hwo] using (g₂ (e,j)).1
  · rintro e j (s|s)
    · simpa [hval,hwi,WireIdx.val,WireIdx.wing,Nat.add_assoc] using ((g₁ e).2.2.1 ⟨2*j.val+1,by omega⟩).symm
    · simpa [hval,hwo] using (g₂ (e,j)).2.1
  · intro e
    simpa [hlast,hr,← (g₁ e).2.1, Fin.last] using (g₁ e).2.2.1 (Fin.last (2*k))

end Erdos713.BoolNet
