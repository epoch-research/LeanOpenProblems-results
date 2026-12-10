import FormalConjecturesUtil

/-! # Root powers and dense bipartite function graphs -/

open SimpleGraph Function
namespace Erdos571

section Powers
variable {R U I J : Type*}

abbrev PowV (R U I : Type*) := R ⊕ (I × U)

def forgetPetal : PowV R U I → R ⊕ U := Sum.map id Prod.snd

@[simps!]
def rootedPower (T : SimpleGraph (R ⊕ U)) (I : Type*) : SimpleGraph (PowV R U I) where
  Adj v w := T.Adj (forgetPetal v) (forgetPetal w) ∧ match v,w with
    | .inr (i,_), .inr (j,_) => i = j
    | _,_ => True
  symm.symm v w h := by
    refine ⟨h.1.symm, ?_⟩
    rcases v with _|⟨i,u⟩ <;> rcases w with _|⟨j,v⟩ <;> simp_all
  loopless.irrefl v h := T.loopless.irrefl _ h.1

def rootedPowerHom (T : SimpleGraph (R ⊕ U)) (I : Type*) : rootedPower T I →g T :=
  ⟨forgetPetal, fun h ↦ h.1⟩

theorem rootedPower_isBipartite {T : SimpleGraph (R ⊕ U)} (h : T.IsBipartite) :
    (rootedPower T I).IsBipartite :=
  ⟨h.some.comp (rootedPowerHom T I)⟩

def inPetal (i : I) : R ⊕ U ↪ PowV R U I :=
  ⟨Sum.map id fun u ↦ (i,u), by rintro (r|u) (s|v) <;> simp⟩

@[simp] theorem inPetal_inl (i : I) (r : R) : inPetal i (.inl r : R ⊕ U) = .inl r := rfl
@[simp] theorem inPetal_inr (i : I) (u : U) : inPetal i (.inr u : R ⊕ U) = .inr (i,u) := rfl

@[simp]
theorem forgetPetal_inPetal (i : I) (z : R ⊕ U) : forgetPetal (inPetal i z) = z := by
  cases z <;> rfl

def petalCopy (T : SimpleGraph (R ⊕ U)) (i : I) : Copy T (rootedPower T I) where
  toHom := ⟨inPetal i, fun {v w} h ↦ by
    refine ⟨by simpa only [forgetPetal_inPetal] using h, ?_⟩
    cases v <;> cases w <;> trivial⟩
  injective' := (inPetal i).injective

@[simp] theorem petalCopy_apply (T : SimpleGraph (R ⊕ U)) (i : I) (v : R ⊕ U) :
    petalCopy T i v = inPetal i v := rfl

def rootedPowerCopy (T : SimpleGraph (R ⊕ U)) (e : I ↪ J) : Copy (rootedPower T I) (rootedPower T J) where
  toHom := ⟨Sum.map id (Prod.map e id), by
    rintro (v|⟨i,u⟩) (w|⟨j,v⟩) h <;> simp_all [rootedPower, forgetPetal]⟩
  injective' := by rintro (r|⟨i,u⟩) (s|⟨j,v⟩) <;> simp [e.injective.eq_iff]

@[simp] theorem rootedPowerCopy_apply (T : SimpleGraph (R ⊕ U)) (e : I ↪ J) (v : PowV R U I) :
    rootedPowerCopy T e v = Sum.map id (Prod.map e id) v := rfl

def powerEdgeEmbedding (T : SimpleGraph (R ⊕ U)) (hr : ∀ a b : R, ¬ T.Adj (.inl a) (.inl b)) :
    I × T.edgeSet ↪ (rootedPower T I).edgeSet where
  toFun p := (petalCopy T p.1).mapEdgeSet p.2
  inj' := by
    rintro ⟨i,e⟩ ⟨j,f⟩ h
    have hm := congrArg Subtype.val h
    change Sym2.map (inPetal i) e.val = Sym2.map (inPetal j) f.val at hm
    have hback := congrArg (Sym2.map forgetPetal) hm
    simp only [Sym2.map_map] at hback
    simp only [show forgetPetal ∘ inPetal i = id from funext (forgetPetal_inPetal i),
      show forgetPetal ∘ inPetal j = id from funext (forgetPetal_inPetal j), Sym2.map_id] at hback
    have hef : e = f := by apply Subtype.ext; exact hback
    subst f
    suffices hij : i = j by simp [hij]
    rcases e with ⟨⟨v,w⟩, he⟩
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hm
    change T.Adj v w at he
    cases v with
    | inl r => cases w with
      | inl s => exact (hr r s he).elim
      | inr u => simpa using hm
    | inr u => cases w with
      | inl r => simpa using hm
      | inr v =>
        rcases hm with hh|hh
        · exact congrArg Prod.fst (Sum.inr.inj hh.1)
        · exact congrArg Prod.fst (Sum.inr.inj hh.1)

end Powers

section Host
variable {S A K V : Type*}

abbrev HostV (S A K : Type*) := ((S ⊕ A) → K) ⊕ ((S ⊕ A) → K)

abbrev VertexCoord (S A K : Type*) := (S ⊕ A) → K

abbrev PrefixCoord (S K : Type*) := S → K

abbrev EdgeFun (S A K : Type*) := VertexCoord S A K → PrefixCoord S K → A → K

def hostCoord : HostV S A K → VertexCoord S A K := Sum.elim id id

def hostSide : HostV S A K → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

theorem hostCoord_side_injective : Injective (fun x : HostV S A K ↦ (hostSide x,hostCoord x)) := by
  rintro (x|x) (y|y) <;> simp [hostSide,hostCoord]

def tailBlock (y : VertexCoord S A K) : PrefixCoord S K := y ∘ Sum.inl

def finish (f : EdgeFun S A K) (x : VertexCoord S A K) (z : PrefixCoord S K) : VertexCoord S A K :=
  Sum.elim z (f x z)

@[simp] theorem tailBlock_finish (f : EdgeFun S A K) (x z) : tailBlock (finish f x z) = z := rfl

@[simps!]
def funcHost (f : EdgeFun S A K) : SimpleGraph (HostV S A K) where
  Adj
    | .inl x, .inr y | .inr y, .inl x => finish f x (tailBlock y) = y
    | _,_ => False
  symm.symm v w := by cases v <;> cases w <;> exact id
  loopless.irrefl v := by cases v <;> exact id

def hostEdge (f : EdgeFun S A K) (p : VertexCoord S A K × PrefixCoord S K) :
    (funcHost f).edgeSet := ⟨s(.inl p.1, .inr (finish f p.1 p.2)), by
  change finish f _ (tailBlock (finish f _ _)) = _
  rw [tailBlock_finish]⟩

theorem hostEdge_bijective (f : EdgeFun S A K) : Bijective (hostEdge f) := by
  constructor
  · rintro ⟨x,z⟩ ⟨y,w⟩ h
    have hh := congrArg Subtype.val h
    change s(Sum.inl x, Sum.inr (finish f x z)) = s(Sum.inl y, Sum.inr (finish f y w)) at hh
    rw [Sym2.eq_iff] at hh
    simp only [Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, false_and, or_false] at hh
    ext1
    · exact hh.1
    · exact congrArg tailBlock hh.2
  · rintro ⟨⟨v,w⟩,hw⟩
    change (funcHost f).Adj v w at hw
    cases v with
    | inl x => cases w with
      | inl _ => contradiction
      | inr y => exact ⟨(x,tailBlock y), Subtype.ext (by simp [hostEdge,show finish f x _ = y from hw])⟩
    | inr y => cases w with
      | inr _ => contradiction
      | inl x => exact ⟨(x,tailBlock y), Subtype.ext (by simp [hostEdge,show finish f x _ = y from hw, Sym2.eq_swap])⟩

noncomputable def hostEdgeEquiv (f : EdgeFun S A K) :
    VertexCoord S A K × PrefixCoord S K ≃ (funcHost f).edgeSet :=
  Equiv.ofBijective (hostEdge f) (hostEdge_bijective f)

open scoped Classical in
theorem card_funcHost [Fintype S] [Fintype A] [Fintype K] (f : EdgeFun S A K) :
    (funcHost f).edgeFinset.card = Fintype.card K ^ (Fintype.card S + Fintype.card A + Fintype.card S) := by
  rw [←SimpleGraph.card_edgeSet, ←Fintype.card_congr (hostEdgeEquiv f)]
  simp [VertexCoord, PrefixCoord, pow_add]

open scoped Classical in
theorem card_hostV [Fintype S] [Fintype A] [Fintype K] :
    Fintype.card (HostV S A K) = 2 * Fintype.card K ^ (Fintype.card S + Fintype.card A) := by
  simp [HostV, two_mul]

theorem copy_extract {H : SimpleGraph V} {f : EdgeFun S A K} (c : Copy H (funcHost f)) :
    let g := hostCoord ∘ c
    ∃ src dst : H.edgeSet → V,
      Injective (fun e ↦ (g (src e), tailBlock (g (dst e)))) ∧
      ∀ e a, f (g (src e)) (tailBlock (g (dst e))) a = g (dst e) (.inr a) := by
  classical
  let g := hostCoord ∘ c
  change ∃ src dst : H.edgeSet → V, Injective _ ∧ ∀ e a, f (g (src e)) (tailBlock (g (dst e))) a = g (dst e) (.inr a)
  let h := c.mapEdgeSet.trans (hostEdgeEquiv f).symm.toEmbedding
  have oriented (e : H.edgeSet) : ∃ x y : V,
      g x = (h e).1 ∧ g y = finish f (h e).1 (h e).2 := by
    obtain ⟨⟨v,w⟩,hp⟩ := e
    have he := (hostEdgeEquiv f).apply_symm_apply (c.mapEdgeSet ⟨s(v,w),hp⟩)
    replace he := congrArg Subtype.val he
    change s(Sum.inl (h ⟨s(v,w),hp⟩).1, Sum.inr (finish f (h ⟨s(v,w),hp⟩).1 (h ⟨s(v,w),hp⟩).2)) = s(c v,c w) at he
    rcases Sym2.eq_iff.mp he with he|he
    · exact ⟨v,w,congrArg hostCoord he.1.symm,congrArg hostCoord he.2.symm⟩
    · exact ⟨w,v,congrArg hostCoord he.1.symm,congrArg hostCoord he.2.symm⟩
  choose src dst hsrc hdst using oriented
  refine ⟨src,dst,?_,?_⟩
  · intro e e' hab
    change (g (src e),tailBlock (g (dst e))) = (g (src e'),tailBlock (g (dst e'))) at hab
    apply h.injective
    simpa only [hsrc,hdst,tailBlock_finish,Prod.mk.eta] using hab
  · intro e a
    rw [hsrc,hdst,tailBlock_finish]
    rfl

theorem petal_constraints {R U I : Type*} (T : SimpleGraph (R ⊕ U))
    (hr : ∀ a b : R, ¬ T.Adj (.inl a) (.inl b)) {f : EdgeFun S A K}
    (c : Copy (rootedPower T I) (funcHost f)) :
    let g := hostCoord ∘ c
    ∃ src dst : I × T.edgeSet → PowV R U I,
      Injective (fun e ↦ (g (src e), tailBlock (g (dst e)))) ∧
      ∀ e a, f (g (src e)) (tailBlock (g (dst e))) a = g (dst e) (.inr a) := by
  obtain ⟨src,dst,hinj,heq⟩ := copy_extract c
  let ι := powerEdgeEmbedding (I := I) T hr
  exact ⟨src ∘ ι, dst ∘ ι, hinj.comp ι.injective, fun e ↦ heq (ι e)⟩

open scoped Classical in
theorem exists_large_coords {I B K : Type*} [Fintype I] [Fintype B]
    {g : I → B → K} {tag : I → Bool} (h : Injective fun i ↦ (tag i, g i)) (M : ℕ)
    (hM : 2*M^Fintype.card B < Fintype.card I) :
    ∃ j : B, M < (Finset.univ.image fun i ↦ g i j).card := by
  classical
  by_contra! hc
  let S j := Finset.univ.image fun i ↦ g i j
  let v (i : I) (j : B) : S j := ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let w i := (tag i, v i)
  have hw : Injective w := by
    intro a b hab
    apply h
    apply Prod.ext
    · exact congrArg (fun t : Bool × ((j : B) → S j) ↦ t.1) hab
    exact funext fun j ↦ congrArg Subtype.val (congrFun (congrArg Prod.snd hab) j)
  have hs := Fintype.card_le_of_injective w hw
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_pi,Fintype.card_coe] at hs
  have hprod : (∏ j, (S j).card) ≤ M^Fintype.card B := by
    simpa using Finset.prod_le_prod' (s := Finset.univ) (fun j _ ↦ hc j)
  omega

end Host
end Erdos571
