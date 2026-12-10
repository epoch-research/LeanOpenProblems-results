import Submission.Backup.Params

/-! Staged private markers and coherence. -/
namespace Erdos595.Backup

open Staged

universe u

abbrev M (A I K : Type u) := A → (I ↪ K)
abbrev Ix (A I K : Type u) [LT I] := A × Tag I × M A I K
abbrev PoolIndex (A I K : Type u) [LT I] := Unit ⊕ (Tag I × M A I K)
abbrev Carrier (A I K U : Type u) [LinearOrder A] [LT I] := V A (Ix A I K) (K × U)

structure Snap (A I K U : Type u) [LinearOrder A] [LinearOrder I] where
  choice : I ↪ K
  mark : Tag I → M A I K → Carrier A I K U
  ref : K → Carrier A I K U
  row : M A I K → Tag I → A → ℕ

variable {A I K U : Type u} [LinearOrder A] [LinearOrder I]

abbrev Before (a : A) := {b : A // b < a}
abbrev Past (a : A) (I K U : Type u) [LinearOrder I] := Before a → Snap A I K U

namespace Past

def Active {a : A} (p : Past a I K U) (m : M A I K) := ∀ b : Before a, m b = (p b).choice

def cut {a : A} (p : Past a I K U) (b : Before a) : Past b.1 I K U :=
  fun z => p ⟨z.1, z.2.trans b.2⟩

theorem active_cut {a : A} {p : Past a I K U} {m : M A I K}
    (hm : p.Active m) (b : Before a) : (p.cut b).Active m :=
  fun z => hm ⟨z.1, z.2.trans b.2⟩

end Past

abbrev Label (A I K U : Type u) [LinearOrder A] [LinearOrder I] :=
  Carrier A I K U → Carrier A I K U → ℕ

structure Good (c : Label A I K U) (a : A) (p : Past a I K U) (s : Snap A I K U) : Prop where
  markedLevel : ∀ t m, level (s.mark t m) = a
  markedInj : ∀ t m l n, s.mark t m = s.mark l n → t = l ∧ m = n
  projected : ∀ (b : Before a) t l m n, p.Active m → p.Active n → m a = s.choice →
    n a = s.choice → (graph.Adj (s.mark t m) ((p b).mark l n) ↔ t.dst = l.src)
  colored : ∀ (b : Before a) t l m n, p.Active m → p.Active n → m a = s.choice →
    n a = s.choice → t.dst = l.src → c (s.mark t m) ((p b).mark l n) = s.row n l b
  refSpec : ∀ (b : Before a) l m, p.Active m →
    graph.Adj (s.ref (m a l.src)) ((p b).mark l m) ∧
      c (s.ref (m a l.src)) ((p b).mark l m) = s.row m l b
  align : ∀ m, p.Active m → m a = s.choice → ∀ i j,
    ∃ n, p.Active n ∧ n a i = m a j ∧ s.row n = s.row m ∧ ∀ b : Before a, (p b).row n = (p b).row m

section Step

variable (c : Label A I K U) (a : A) (p : Past a I K U)
variable (hp : ∀ b : Before a, Good c b.1 (p.cut b) (p b))

private def Old := Before a × Tag I × {m : M A I K // p.Active m}

private def oldVal (x : Old a p) := (p x.1).mark x.2.1 x.2.2.1

include hp in
private theorem oldVal_inj : Function.Injective (oldVal a p) := by
  rintro ⟨b,t,m,hm⟩ ⟨b',t',m',hn⟩ h
  have h' := congrArg level h
  dsimp [oldVal] at h h'
  rw [(hp b).markedLevel, (hp b').markedLevel] at h'
  obtain rfl : b = b' := Subtype.ext h'
  obtain ⟨rfl, rfl⟩ := (hp b).markedInj t m t' m' h
  rfl

include hp in
private theorem oldVal_linked (x y : Old a p) (adj : graph.Adj (oldVal a p x) (oldVal a p y)) :
    x.2.1.Linked y.2.1 := by
  rcases x with ⟨b,t,m,hm⟩; rcases y with ⟨b',t',n,hn⟩
  change graph.Adj ((p b).mark t m) ((p b').mark t' n) at adj
  rcases lt_trichotomy b.1 b'.1 with h|h|h
  · exact Or.inr (((hp b').projected ⟨b.1,h⟩ t' t n m (Past.active_cut hn _) (Past.active_cut hm _)
      (hn b') (hm b')).mp adj.symm)
  · exact False.elim (not_adj_of_level_eq (((hp b).markedLevel _ _).trans
      (h.trans ((hp b').markedLevel _ _).symm)) adj)
  · exact Or.inl (((hp b).projected ⟨b'.1,h⟩ t t' m n (Past.active_cut hm _) (Past.active_cut hn _)
      (hm b) (hn b)).mp adj)

private def block (k : K) : Set (Ix A I K) := {x | ∃ _hb : x.1 < a, p.Active x.2.2 ∧ x.2.2 a x.2.1.src = k}
private def bidx (k : K) (x : block a p k) : Old a p :=
  ⟨⟨x.1.1, x.2.choose⟩, x.1.2.1, ⟨x.1.2.2, x.2.choose_spec.1⟩⟩

include hp in
private def cone (k : K) (u : U) : Carrier A I K U :=
  add a (k,u) (block a p k) (fun x => oldVal a p (bidx a p k x)) (by
    intro x y z hxy hxz hyz
    exact Tag.no_triangle _ _ _ (oldVal_linked c a p hp _ _ hxy)
      (oldVal_linked c a p hp _ _ hxz) (oldVal_linked c a p hp _ _ hyz))

private theorem cone_adj (k : K) (u : U) (b : Before a) (l : Tag I) (n : M A I K) (hn : p.Active n) :
    graph.Adj (cone c a p hp k u) ((p b).mark l n) ↔ n a l.src = k := by
  rw [cone, add_adj_iff (by rw [(hp b).markedLevel]; exact b.2)]
  constructor
  · rintro ⟨v,hv⟩
    have hv' : (⟨b,l,⟨n,hn⟩⟩ : Old a p) = bidx a p k v := oldVal_inj c a p hp hv
    have et := congrArg Prod.snd (congrArg Prod.snd hv')
    have el := congrArg Prod.fst (congrArg Prod.snd hv')
    change (⟨n,hn⟩ : {m // p.Active m}) = _ at et
    have en := congrArg Subtype.val et
    change n = v.1.2.2 at en
    change l = v.1.2.1 at el
    rw [en,el]; exact v.2.choose_spec.2
  · intro hk
    exact ⟨⟨(b.1,l,n),b.2,hn,hk⟩,rfl⟩

abbrev Trace (A I : Type u) [LinearOrder I] :=
  (Tag I → A → ℕ) × (A → Tag I → A → ℕ)

abbrev CanAlign (I : Type u) [LinearOrder I] (A K : Type u) :=
  ∀ (N : Type u) (q : N → (I ↪ K)) (S : Set N) (profile : N → Trace A I),
    ∃ f : I ↪ K, ∀ m ∈ S, q m = f → ∀ i j : I,
      ∃ n ∈ S, profile n = profile m ∧ q n i = q m j

abbrev CanTwin (I : Type u) [LinearOrder I] (A K U : Type u) :=
  ∀ f : U → (Ix A I K → ℕ), ∃ e : PoolIndex A I K ↪ U, ∀ i j, f (e i) = f (e j)

variable (hK : CanAlign I A K) (hU : CanTwin I A K U)

include hp hK hU in
theorem next_exists : ∃ sn : Snap A I K U, Good c a p sn := by
  classical
  let W := cone c a p hp
  let sig (k : K) (u : U) (z : Ix A I K) : ℕ := if hz : z.1 < a then
    c (W k u) ((p ⟨z.1,hz⟩).mark z.2.1 z.2.2) else 0
  choose e he using (fun k => hU (sig k))
  let vv (t : Tag I) (m : M A I K) := W (m a t.dst) (e (m a t.dst) (.inr (t,m)))
  let rr (k : K) := W k (e k (.inl ()))
  let row (m : M A I K) (l : Tag I) (i : A) := if hb : i < a then
    c (rr (m a l.src)) ((p ⟨i,hb⟩).mark l m) else 0
  let prof (m : M A I K) : Trace A I := ⟨row m, fun i =>
      if hw : i < a then (p ⟨i,hw⟩).row m else fun _ _ => 0⟩
  obtain ⟨inj,hi⟩ := hK (M A I K) (fun m => m a) {m | p.Active m} prof
  let s : Snap A I K U := ⟨inj,vv,rr,row⟩
  refine ⟨s, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t m; rfl
  · intro t m l n hv
    have hkey := congrArg key hv
    change (m a t.dst, e (m a t.dst) (.inr (t,m))) =
      (n a l.dst, e (n a l.dst) (.inr (l,n))) at hkey
    have hk := congrArg Prod.fst hkey
    have hu := congrArg Prod.snd hkey
    dsimp at hk hu
    rw [hk] at hu
    exact Prod.mk.inj (Sum.inr.inj <| (e _).injective hu)
  · intro b t l m n _hm hn hm' hn'
    change graph.Adj (vv t m) _ ↔ _
    rw [show vv t m = cone c a p hp (m a t.dst) (e _ (.inr (t,m))) from rfl,
      cone_adj c a p hp _ _ _ _ _ hn,hm',hn']
    exact s.choice.injective.eq_iff.trans eq_comm
  · intro b t l m n _hm hn hm' hn' htag
    have hk : m a t.dst = n a l.src := by rw [hm',hn',htag]
    have htwin := congrFun (he (n a l.src) (.inr (t,m)) (.inl ())) (b,l,n)
    change c (vv t m) _ = row n l b
    simp only [vv,hk,row,dif_pos b.2]
    simpa only [sig,dif_pos b.2] using htwin
  · intro b l m hm
    exact ⟨(cone_adj c a p hp _ _ b l m hm).mpr rfl, (by simp [s, row, b.2])⟩
  · intro m hm hmi i j
    obtain ⟨n,hn,hp',hnk⟩ := hi m hm hmi i j
    refine ⟨n,hn,hnk,congrArg Prod.fst hp',fun b => ?_⟩
    have hb := congrFun (congrArg Prod.snd hp') b.1
    simpa only [prof,dif_pos b.2] using hb

end Step

end Erdos595.Backup
