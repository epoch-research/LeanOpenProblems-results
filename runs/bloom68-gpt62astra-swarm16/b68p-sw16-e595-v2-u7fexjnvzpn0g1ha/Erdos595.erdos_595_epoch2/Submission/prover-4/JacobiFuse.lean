import Submission.JacobiHost

/-! Row-amalgamation eliminating countably many triangle-free colors. -/
namespace Erdos595.Jacobi

open Set SimpleGraph
noncomputable section
universe u

variable {J I K V : Type u}
private abbrev Mask (I K : Type u) := I → K
private abbrev Key (J K : Type u) := J → K
private abbrev Slot (I J K : Type u) := I × I × Key J K
private abbrev Prev (J : Type u) [LT J] (z : J) := {x : J // x < z}

private structure Frame (J I K V : Type u) where
  main : Mask I K
  spare : I → Mask I K
  pool : (Mask I K × Slot I J K) ↪ V

private def rep [Inhabited I] [Inhabited K] (F : Frame J I K V) (u : Mask I K) : V :=
  F.pool (u,default)
private def copy (F : Frame J I K V) (i j : I) (k : Key J K) : V := F.pool (F.spare i, i,j,k)

variable [LinearOrder J] [LinearOrder I] [Inhabited I] [Inhabited K]
private abbrev Hist (J I K V : Type u) [LinearOrder J] (z : J) := Prev J z → Frame J I K V
private def AliveAt {z : J} (A : Hist J I K V z) (x : Prev J z) (j : I) (k : Key J K) : Prop :=
  ∀ y : Prev J z, x.val < y.val → k y = (A y).main j
private def tgt {z : J} (A : Hist J I K V z) (u : Mask I K) : Set V :=
  {a | ∃ (x : Prev J z) (i j : I) (k : Key J K), i < j ∧ AliveAt A x j k ∧ k z = u j ∧
         a = copy (A x) i j k}
private def tri (G : SimpleGraph V) (S : Set V) :=
  ∀ a b c, a ∈ S → b ∈ S → c ∈ S → G.Adj a b → G.Adj a c → G.Adj b c → False
private def cache {z : J} (A : Hist J I K V z) (pool : (Mask I K × Slot I J K) ↪ V)
    (d : V → V → ℕ) (j : I) (u : Mask I K) : I → J → J → ℕ → ℕ → Prop :=
  fun i x y m n => ∃ (hx : x < z) (hy : y < z) (k : Key J K),
    AliveAt A ⟨x,hx⟩ j k ∧ k z = u j ∧
    d (copy (A ⟨x,hx⟩) i j k) (rep (A ⟨y,hy⟩) ((A ⟨y,hy⟩).spare j)) = m ∧
    d (copy (A ⟨x,hx⟩) i j k) (pool (u,default)) = n

private structure Good (G : SimpleGraph V) (lv : V → J) (d : V → V → ℕ)
    {z : J} (A : Hist J I K V z) (F : Frame J I K V) : Prop where
  lvl : ∀ q, lv (F.pool q) = z
  adj : ∀ u b v, lv v < z → (G.Adj v (F.pool (u,b)) ↔ v ∈ tgt A u ∧ tri G (tgt A u))
  twin : ∀ u b b' v, lv v < z → d v (F.pool (u,b)) = d v (F.pool (u,b'))
  eqkey : ∀ i j, F.spare i j = F.main j ↔ j = i
  eqcache : ∀ i, cache A F.pool d i (F.spare i) = cache A F.pool d i F.main

private abbrev Match (I K P : Type u) :=
  ∀ f : I → (I → K) → P, ∃ v : I → K, ∀ i, ∃ w, (∀ j, w j=v j ↔ j=i) ∧ f i w=f i v

private theorem step (H : Host J (Mask I K) (Slot I J K)) (d : H.V → H.V → ℕ)
    (M : Match I K (I → J → J → ℕ → ℕ → Prop)) (z : J) (A : Hist J I K H.V z) :
    ∃ F, Good H.G H.level d A F := by
  classical
  let S (u : Mask I K) : Set H.V := {a | a ∈ tgt A u ∧ H.level a < z ∧ tri H.G (tgt A u)}
  obtain ⟨pool,hl,ha,ht⟩ := H.cones d z S (fun _ _ h => h.2.1)
    (fun _ a b c ha hb hc => ha.2.2 a b c ha.1 hb.1 hc.1)
  obtain ⟨v,hs⟩ := M (cache A pool d)
  choose w hw hk using hs
  exact ⟨⟨v,w,pool⟩,hl, fun u b a lh => (ha u b a lh).trans (by simp [S,lh]), ht,hw,hk⟩

/-- The restricted row construction on a host, given a mask replacement theorem. -/
theorem extract [WellFoundedLT J] (H : Host J (I → K) (I × I × (J → K)))
    (M : ∀ f : I → (I → K) → (I → J → J → ℕ → ℕ → Prop), ∃ v : I → K, ∀ i, ∃ w,
      (∀ j, w j = v j ↔ j = i) ∧ f i w = f i v)
    (d : H.V → H.V → ℕ)
    (avoid : ∀ a b c, H.G.Adj a b → H.G.Adj a c → H.G.Adj b c →
      d a b = d a c → d a c = d b c → False) :
    ∃ arr : I → I → J → J → ℕ, ∀ {i j k : I}, i < j → j < k → ∀ {x y z : J}, x < y → y < z →
      arr i j x y = arr i j x z → arr i j x z = arr j k y z → False := by
  classical
  let build (z : J) (prev : (x : J) → x < z → Frame J I K H.V) : Frame J I K H.V :=
    (step H d M z (fun x => prev x.1 x.2)).choose
  let F : J → Frame J I K H.V := wellFounded_lt.fix build
  let A (z : J) : Hist J I K H.V z := fun x => F x.val
  have ok (z : J) : Good H.G H.level d (A z) (F z) := by
    change Good H.G H.level d (A z) (wellFounded_lt.fix build z)
    rw [WellFounded.fix_eq]
    exact (step H d M z (A z)).choose_spec
  let C (x : J) (i j : I) (k : Key J K) := copy (F x) i j k
  let Z (z : J) := rep (F z) (F z).main
  let row (x : J) (i j : I) (k : Key J K) (y : J) := d (C x i j k) (rep (F y) ((F y).spare j))
  have lC (x : J) (i j : I) (k : Key J K) : H.level (C x i j k) = x := (ok x).lvl _
  have ident {x y : J} {i j i' j' : I} {k k' : Key J K} (e : C x i j k = C y i' j' k') :
      x = y ∧ i = i' ∧ j = j' ∧ k = k' := by
    obtain rfl : x = y := (lC x i j k).symm.trans ((congrArg H.level e).trans (lC y i' j' k'))
    have he := (F x).pool.injective e
    simp only [Prod.mk.injEq] at he
    exact ⟨rfl,he.2⟩
  have act {z : J} {u : I → K} {a : H.V} (h : a ∈ tgt (A z) u) :
      ∃ (x : J) (hx:x<z) (i j : I) (k : Key J K), i < j ∧ AliveAt (A z) ⟨x,hx⟩ j k ∧
        k z = u j ∧ a = C x i j k := by
    rcases h with ⟨⟨x,hx⟩,i,j,k,hij,ha,he,hh⟩
    exact ⟨x,hx,i,j,k,hij,ha,he,hh⟩
  have direction {x y : J} {i j p q : I} {k k' : Key J K} (hxy : x<y)
      (hkey : k y=(F y).main j) (ha : H.G.Adj (C x i j k) (C y p q k')) : j = p := by
    have Hm := ((ok y).adj ((F y).spare p) (p,q,k') (C x i j k) ((lC ..).trans_lt hxy)).mp ha
    obtain ⟨x',_,i',j',k'',_,_,eq,hh⟩ := act Hm.1
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ident hh
    exact ((ok y).eqkey p j).mp (eq.symm.trans hkey)
  have legal (z : J) (u : Mask I K) : tri H.G (tgt (A z) u) := by
    intro a b c ha hb hc hab hac hbc
    obtain ⟨x,hx,i,j,k,hij,aa,_,rfl⟩ := act ha
    obtain ⟨y,hy,m,n,l,hmn,ab,_,rfl⟩ := act hb
    obtain ⟨w,hw,p,q,t,hpq,ac,_,rfl⟩ := act hc
    have rel {r s : J} {α β γ δ : I} {u v : Key J K} (hr : r < z) (hs : s < z)
        (h₁ : AliveAt (A z) ⟨r,hr⟩ β u) (h₂ : AliveAt (A z) ⟨s,hs⟩ δ v)
        (a : H.G.Adj (C r α β u) (C s γ δ v)) : β=γ ∨ δ=α := by
      rcases lt_trichotomy r s with h|h|h
      · exact Or.inl (direction h (h₁ ⟨s,hs⟩ h) a)
      · exact False.elim (H.noSame _ _ ((lC ..).trans (h.trans (lC ..).symm)) a)
      · exact Or.inr (direction h (h₂ ⟨r,hr⟩ h) a.symm)
    rcases rel hx hy aa ab hab with e|e <;> rcases rel hx hw aa ac hac with e'|e' <;>
      rcases rel hy hw ab ac hbc with e''|e'' <;> grind
  let key (j : I) (z : J) := (F z).main j
  let D (i j : I) (x y : J) := row x i j (key j) y
  refine ⟨D,?_⟩
  intro i j m hij hjm x y z hxy hyz e₁ e₂
  have tx (v : J) (hv : v<z) (i j : I) (y : J) (hy : y<z) :
      ∃ k : Key J K, AliveAt (A z) ⟨v,hv⟩ j k ∧ k z=(F z).main j ∧
        row v i j k y = D i j v y ∧ d (C v i j k) (Z z) = D i j v z := by
    have h : cache (A z) (F z).pool d j ((F z).spare j) i v y (D i j v y) (D i j v z) := by
      exact ⟨hv,hy,key j,fun s _ => rfl, (((ok z).eqkey j j).mpr rfl).symm,rfl,rfl⟩
    rw [(ok z).eqcache j] at h
    obtain ⟨_,_,k,h₁,h₂,h₃,h₄⟩ := h
    exact ⟨k,h₁,h₂,h₃,h₄⟩
  obtain ⟨kx,hAx,hKx,hexy,hexz⟩ := tx x (hxy.trans hyz) i j y hyz
  obtain ⟨ky,hAy,hKy,_,heyz⟩ := tx y hyz j m y hyz
  have hmX : C x i j kx ∈ tgt (A z) (F z).main := ⟨⟨x,hxy.trans hyz⟩,i,j,kx,hij,hAx,hKx,rfl⟩
  have hmY : C y j m ky ∈ tgt (A z) (F z).main := ⟨⟨y,hyz⟩,j,m,ky,hjm,hAy,hKy,rfl⟩
  have adjX : H.G.Adj (C x i j kx) (Z z) := ((ok z).adj _ _ _ ((lC ..).trans_lt (hxy.trans hyz))).mpr ⟨hmX,legal _ _⟩
  have adjY : H.G.Adj (C y j m ky) (Z z) := ((ok z).adj _ _ _ ((lC ..).trans_lt hyz)).mpr ⟨hmY,legal _ _⟩
  have hmXY : C x i j kx ∈ tgt (A y) ((F y).spare j) :=
    ⟨⟨x,hxy⟩,i,j,kx,hij, (fun q hq => hAx ⟨q.1,q.2.trans hyz⟩ hq),
      (hAx ⟨y,hyz⟩ hxy).trans (((ok y).eqkey j j).mpr rfl).symm,rfl⟩
  have adjXY : H.G.Adj (C x i j kx) (C y j m ky) :=
    ((ok y).adj _ _ _ ((lC ..).trans_lt hxy)).mpr ⟨hmXY,legal _ _⟩
  have twin : d (C x i j kx) (C y j m ky) = row x i j kx y :=
    (ok y).twin _ _ _ _ ((lC ..).trans_lt hxy)
  exact avoid _ _ _ adjXY adjX adjY (twin.trans (hexy.trans (e₁.trans hexz.symm))) (hexz.trans (e₂.trans heyz.symm))

end
end Erdos595.Jacobi
