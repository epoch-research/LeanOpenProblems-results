import Submission.Route713.FiniteFamilyLower
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Tactic

/-! An explicit physical matching-split tester. Kernel-check of the lower/projection
step of the paper reduction, not the unrestricted trough. -/
namespace HeavyTag713
open SimpleGraph Route713 NonFano
open scoped Classical

abbrev Flag := {t : Point × Line // Inc t.1 t.2}
inductive Port where
  | pt (f : Flag) | ln (f : Flag)
  deriving DecidableEq, Fintype

def Port.role : Port → NonFano.Vertex
  | .pt f => .inl f.val.1
  | .ln f => .inr f.val.2

inductive Mark where
  | center (a : NonFano.Vertex)
  | witness (p : Port) (b : Bool)
  deriving DecidableEq, Fintype
inductive Phase (k : ℕ) where
  | root | helper | u (i : Fin k) | v (i : Fin k)
  deriving DecidableEq, Fintype
inductive Lab (k : ℕ) where
  | tag (m : Mark) (z : Phase k)
  | port (p : Port)
  deriving DecidableEq, Fintype

inductive Forward (k : ℕ) : Lab k → Lab k → Prop
  | flag (f : Flag) : Forward k (.port (.pt f)) (.port (.ln f))
  | tc (p : Port) (b : Bool) : Forward k (.tag (.center p.role) .root) (.tag (.witness p b) .root)
  | tp (p : Port) (b : Bool) : Forward k (.port p) (.tag (.witness p b) .root)
  | spine (m : Mark) : Forward k (.tag m .root) (.tag m .helper)
  | xu (m : Mark) (i : Fin k) : Forward k (.tag m .root) (.tag m (.u i))
  | uv (m : Mark) (i : Fin k) : Forward k (.tag m (.u i)) (.tag m (.v i))
  | vy (m : Mark) (i : Fin k) : Forward k (.tag m (.v i)) (.tag m .helper)

def roleSide : NonFano.Vertex → Bool := Sum.elim (fun _ => false) (fun _ => true)
def markSide : Mark → Bool
  | .center a => roleSide a
  | .witness p _ => !(roleSide p.role)
def side {k : ℕ} : Lab k → Bool
  | .port p => roleSide p.role
  | .tag m .root | .tag m (.v _) => markSide m
  | .tag m .helper | .tag m (.u _) => !(markSide m)

theorem forward_ne {k : ℕ} {a b : Lab k} (h : Forward k a b) : side a ≠ side b := by
  cases h <;> simp [side,markSide,Port.role,roleSide]

def graph (k : ℕ) : SimpleGraph (Lab k) where
  Adj a b := Forward k a b ∨ Forward k b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => forward_ne e rfl) (fun e => forward_ne e rfl)⟩

theorem bipartite (k : ℕ) : (graph k).IsBipartite := by
  refine ⟨Coloring.mk (fun a => if side a then (1 : Fin 2) else 0) ?_⟩
  intro a b h
  have hn := h.elim forward_ne (fun e => (forward_ne e).symm)
  cases h1 : side a <;> cases h2 : side b <;> simp_all

theorem two_le_edges (k : ℕ) : 2 ≤ (graph k).edgeFinset.card := by
  classical
  let p : Port := .pt ⟨(.p1,.l12), by decide⟩
  let r : Lab k := .port p
  let u : Lab k := .tag (.witness p false) .root
  let v : Lab k := .tag (.witness p true) .root
  have hu : (graph k).Adj r u := Or.inl (.tp p false)
  have hv : (graph k).Adj r v := Or.inl (.tp p true)
  have hsub : ({u,v} : Finset (Lab k)) ⊆ (graph k).neighborFinset r := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    simpa [mem_neighborFinset] using hw.elim (fun h => h ▸ hu) (fun h => h ▸ hv)
  calc 2 = ({u,v} : Finset (Lab k)).card := (Finset.card_pair (by simp [u,v])).symm
       _ ≤ ((graph k).neighborFinset r).card := Finset.card_le_card hsub
       _ = (graph k).degree r := card_neighborFinset_eq_degree ..
       _ ≤ _ := degree_le_card_edgeFinset ..

abbrev Pages (s : ℕ) := 3*s/2-1
abbrev H (s : ℕ) := graph (Pages s)
abbrev Blow {W : Type*} (G : SimpleGraph W) (s : ℕ) : SimpleGraph (W × Fin s) := G.comap Prod.fst

def Linear {W : Type*} (G : SimpleGraph W) : Prop :=
  ∀ {a b u v}, a ≠ b → G.Adj a u → G.Adj b u → G.Adj a v → G.Adj b v → u = v

section Pullback
variable {W : Type*} {G : SimpleGraph W} {s k : ℕ} (f : Copy (graph k) (Blow G s))

def proj (a : Lab k) := (f a).1
theorem flagAdj {a b : Lab k} (h : Forward k a b) : G.Adj (proj f a) (proj f b) :=
  f.toHom.map_rel' (Or.inl h : (graph k).Adj a b)

theorem bypass_or (hl : Linear G) (m : Mark) (i : Fin k) :
    proj f (.tag m (.v i)) = proj f (.tag m .root) ∨
    proj f (.tag m (.u i)) = proj f (.tag m .helper) := by
  apply or_iff_not_imp_left.mpr
  intro h
  exact hl h (flagAdj f (.uv m i)).symm (flagAdj f (.xu m i))
    (flagAdj f (.vy m i)) (flagAdj f (.spine m))

open Finset in
theorem fibre_bound (t : Finset (Lab k)) (w : W) (ht : ∀ a ∈ t, proj f a = w) : t.card ≤ s := by
  classical
  have hi : Set.InjOn (fun a : Lab k => (f a).2) ↑t := by
    intro a ha b hb he
    exact f.injective (Prod.ext ((ht a ha).trans (ht b hb).symm) he)
  calc t.card = (t.image (fun a => (f a).2)).card := (card_image_of_injOn hi).symm
       _ ≤ s := by simpa using card_le_univ (t.image (fun a => (f a).2))

noncomputable def sideSet (m : Mark) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => proj f (.tag m (.v i)) = proj f (.tag m .root)
noncomputable def rootSet (m : Mark) : Finset (Lab k) :=
  insert (.tag m .root) ((sideSet f m).image fun i => .tag m (.v i))

theorem rootSet_mem {m : Mark} {z : Lab k} (hz : z ∈ rootSet f m) :
    proj f z = proj f (.tag m .root) ∧ ∃ j, z = .tag m j := by
  classical
  simp only [rootSet,Finset.mem_insert,Finset.mem_image] at hz
  rcases hz with rfl | ⟨i,hi,rfl⟩
  · exact ⟨rfl,_,rfl⟩
  · exact ⟨(Finset.mem_filter.mp hi).2, _,rfl⟩

theorem capacity (hl : Linear G) (m : Mark) : k + 2 ≤ (rootSet f m).card + s := by
  classical
  let I := sideSet f m
  let U : Fin k → Lab k := fun i => .tag m (.u i)
  let V : Fin k → Lab k := fun i => .tag m (.v i)
  have hu : Function.Injective U := by intro a b eq; simpa [U] using eq
  have hv : Function.Injective V := by intro a b eq; simpa [V] using eq
  let T := insert (.tag m .helper) (Iᶜ.image U)
  have cap := fibre_bound f T (proj f (.tag m .helper)) (by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rfl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    apply (bypass_or f hl m i).resolve_left
    simpa [I,sideSet] using hi)
  have hc : T.card = Iᶜ.card+1 := by
    dsimp only [T]; rw [Finset.card_insert_of_notMem,Finset.card_image_of_injective _ hu]
    simp [U]
  have hr : (rootSet f m).card = I.card+1 := by
    change (insert (.tag m .root) (I.image V)).card = I.card+1
    rw [Finset.card_insert_of_notMem,Finset.card_image_of_injective _ hv]; simp [V]
  have hs : Iᶜ.card + I.card = k := by simp
  omega

theorem marked_injective (hl : Linear G) (hk : 3*s < 2*(k+2)) :
    Function.Injective (fun m : Mark => proj f (.tag m .root)) := by
  classical
  intro a b eq
  by_contra ne
  have hd : Disjoint (rootSet f a) (rootSet f b) := by
    apply Finset.disjoint_left.mpr
    intro v ha hb
    obtain ⟨z,rfl⟩ := (rootSet_mem f ha).2
    obtain ⟨w,he⟩ := (rootSet_mem f hb).2
    exact ne (Lab.tag.inj he).1
  have cap := fibre_bound f (rootSet f a ∪ rootSet f b) (proj f (.tag b .root)) (by
    intro z hz
    rcases Finset.mem_union.mp hz with ha|hb
    · exact (rootSet_mem f ha).1.trans eq
    · exact (rootSet_mem f hb).1)
  rw [Finset.card_union_of_disjoint hd] at cap
  have h1 := capacity f hl a
  have h2 := capacity f hl b
  omega

theorem port_eq (hl : Linear G) (hk : 3*s < 2*(k+2)) (p : Port) :
    proj f (.port p) = proj f (.tag (.center p.role) .root) := by
  apply hl (a := proj f (.tag (.witness p false) .root))
    (b := proj f (.tag (.witness p true) .root))
  · exact (marked_injective f hl hk).ne (by simp)
  · exact (flagAdj f (.tp p false)).symm
  · exact (flagAdj f (.tp p true)).symm
  · exact (flagAdj f (.tc p false)).symm
  · exact (flagAdj f (.tc p true)).symm

include f in
theorem base_copy (hl : Linear G) (hk : 3*s < 2*(k+2)) : NonFano.B ⊑ G := by
  let c := fun a : NonFano.Vertex => proj f (.tag (.center a) .root)
  have hi : Function.Injective c := by
    intro a b he; exact Mark.center.inj (marked_injective f hl hk he)
  apply NonFano.isContained_iff.mpr
  refine ⟨fun p => c (.inl p),fun l => c (.inr l),hi.comp Sum.inl_injective,
    hi.comp Sum.inr_injective, fun p l => hi.ne (by simp),?_⟩
  intro p l hp
  let t : Flag := ⟨(p,l),hp⟩
  have e := flagAdj f (.flag t)
  rw [port_eq f hl hk (.pt t), port_eq f hl hk (.ln t)] at e
  exact e
end Pullback

theorem free_blow {W : Type*} {G : SimpleGraph W} (s : ℕ)
    (hl : Linear G) (hb : NonFano.B.Free G) : (H s).Free (Blow G s) := by
  rintro ⟨f⟩
  apply hb (base_copy f hl ?_)
  dsimp [Pages]
  omega

theorem free_binary (F : Type*) [Field F] [CharP F 2] (s : ℕ) :
    (H s).Free (Blow (Route713.Affine.graph F) s) :=
  free_blow s (fun h => Route713.Affine.common_neighbor_unique h) (Route713.Affine.nonFano_free F)

def dartEquiv {W : Type*} (G : SimpleGraph W) (s : ℕ) :
    (Blow G s).Dart ≃ G.Dart × Fin s × Fin s where
  toFun d := (⟨(d.fst.1,d.snd.1),d.adj⟩,d.fst.2,d.snd.2)
  invFun z := ⟨((z.1.fst,z.2.1),(z.1.snd,z.2.2)),z.1.adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem blow_edges {W : Type*} [Fintype W] (G : SimpleGraph W) (s : ℕ) :
    (Blow G s).edgeFinset.card = s^2 * G.edgeFinset.card := by
  classical
  have he := Fintype.card_congr (dartEquiv G s)
  rw [dart_card_eq_twice_card_edges,Fintype.card_prod,dart_card_eq_twice_card_edges] at he
  simp only [Fintype.card_prod,Fintype.card_fin] at he
  rw [show 2 * G.edgeFinset.card * (s * s) = 2 * (s^2 * G.edgeFinset.card) by ring] at he
  omega

theorem exact_lower (s r : ℕ) (hr : 0 < r) :
    s^2 * (((2^r)^3 - 2^r)/2) ≤ extremalNumber (s*(2^r)^2) (H s) := by
  classical
  let F := GaloisField 2 r
  let : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = 2^r := Nat.card_eq_fintype_card.symm.trans
    (GaloisField.card 2 r hr.ne')
  have h := card_edgeFinset_le_extremalNumber (free_binary F s)
  have hb := blow_edges (Route713.Affine.graph F) s
  have hA := Route713.Affine.card_edges F
  simp only [Fintype.card_prod,Fintype.card_fin,hq] at h
  simp only [hq] at hA
  simp only [edgeFinset_card,← Nat.card_eq_fintype_card] at h hb hA
  rw [hb,hA] at h
  simpa only [mul_comm (_^2) s,← sq] using h

end HeavyTag713
