import Submission.E571.GrowthExtension

/-! # Counting environments on the extended tree

An environment consists of a homomorphism on the old frame **minus its
boundary center**, and an unrestricted tuple of the other side-root values.
In particular the first side root (the predecessor) is already paid for.
The pointwise estimate counts all good homomorphisms, with no assumptions
of injectivity, independence, or uniformity of either restriction.
-/
noncomputable section
open SimpleGraph Function Finset Filter
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper

/-- At equality in the cut inequality it is the diverging degree ratio,
not a strict exponent inequality, that makes the normalized count vanish. -/
theorem HostSeq.tendsto_pow_div_degree_pow {β : ℝ} (H : HostSeq β) {r e : ℕ}
    (hcut : (r : ℝ) ≤ β * e) (he : 0 < e) :
    Tendsto (fun i => (H.n i : ℝ)^r / (H.d i : ℝ)^e) atTop (𝓝 0) := by
  have hz : Tendsto (fun i => ((H.n i : ℝ)^β / (H.d i : ℝ))^e) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, inv_div, zero_pow he.ne'] using (tendsto_inv_atTop_zero.comp H.ratio).pow e
  apply squeeze_zero (fun i => by positivity) _ hz
  intro i; rw [div_pow]; apply div_le_div_of_nonneg_right _ (by positivity)
  have hn : (1 : ℝ) ≤ H.n i := by exact_mod_cast H.npos i
  simpa only [Real.rpow_natCast, Real.rpow_mul_natCast (Nat.cast_nonneg _)] using
    Real.rpow_le_rpow_of_exponent_le hn hcut

namespace Kernel
variable (K : Kernel)

/-- Side-root positions *as read in the extension*. -/
def extSideRoot (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (S : Finset K.A) (v u : K.A) (x : ↥S) :
    ↥(K.extended k I σ S v u) := ⟨_, Or.inr ⟨_,(K.sideRoot k S x).prop,rfl⟩⟩

@[simp] theorem extSideRoot_val (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (S : Finset K.A) (v u : K.A) (x : ↥S) :
    (K.extSideRoot k I σ S v u x).val = K.sideMap k v u (K.anchor k x) := rfl

/-- Positions whose freely specified colors contribute the factor `n^(|S|-1)`. -/
def otherSideRoot (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (S : Finset K.A) (v u : K.A) (x : ↥(S.erase v)) :
    ↥(K.extended k I σ S v u) := K.extSideRoot k I σ S v u ⟨x.val, mem_of_mem_erase x.prop⟩

@[simp] theorem otherSideRoot_val (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (S : Finset K.A) (v u : K.A) (x : ↥(S.erase v)) :
    (K.otherSideRoot k I σ S v u x).val = K.anchor k x := K.sideMap_other_anchor k u (ne_of_mem_erase x.prop)

/-- Restrict the hom, and read exactly the remaining ordinary side roots. -/
def envKey (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (S : Finset K.A) (v u : K.A)
    {V : Type*} {G : SimpleGraph V} (f : K.GraphOn k (K.extended k I σ S v u) →g G) :
    (K.GraphOn k (K.frameRemainder k I σ v) →g G) × (↥(S.erase v) → V) :=
  (f.comp (K.remainderCopy k I σ S v u).toHom, f ∘ K.otherSideRoot k I σ S v u)

/-- A fiber of good homomorphisms, with both parts of the environment specified. -/
abbrev EnvFiber (k : ℕ) (I : Finset K.A) (σ : K.A → K.A) (S : Finset K.A) (v u : K.A)
    {V : Type*} {G : SimpleGraph V} (Good : (↥(K.extended k I σ S v u) → V) → Prop)
    (p : K.GraphOn k (K.frameRemainder k I σ v) →g G) (r : ↥(S.erase v) → V) :=
  {f : K.GraphOn k (K.extended k I σ S v u) →g G // Good f ∧ K.envKey k I σ S v u f = (p,r)}

namespace Growth
variable {K} {k : ℕ} {I S : Finset K.A} {v u : K.A} {σ : K.A → K.A} (g : K.Growth I S v u)
variable {V : Type*} {G : SimpleGraph V}
local notation "E" => K.GraphOn k (K.extended k I σ S v u)
local notation "R" => K.GraphOn k (K.frameRemainder k I σ v)
local notation "T" => K.GraphOn k (K.side k S)

@[simp] theorem sideCopy_sideRoot (hk : 2 ≤ k) (σ : K.A → K.A) (x : ↥S) :
    g.sideCopy hk σ (K.sideRoot k S x) = K.extSideRoot k I σ S v u x := rfl

theorem envKey_eq_iff (f : E →g G) (p : R →g G) (r : ↥(S.erase v) → V) :
    K.envKey k I σ S v u f = (p,r) ↔
      (∀ a, f (K.remainderCopy k I σ S v u a) = p a) ∧ (∀ x, f (K.otherSideRoot k I σ S v u x) = r x) := by
  constructor
  · intro he; exact ⟨DFunLike.congr_fun (congrArg Prod.fst he), congrFun (congrArg Prod.snd he)⟩
  · rintro ⟨hp,hr⟩; exact Prod.ext (RelHom.ext hp) (funext hr)

/-- Two assignments with the same restrictions to the remainder and ordinary
side are identical. This works before any assumption of injectivity. -/
theorem extMap_ext (hk : 2 ≤ k) {f h : ↥(K.extended k I σ S v u) → V}
    (old : ∀ a, f (K.remainderCopy k I σ S v u a) = h (K.remainderCopy k I σ S v u a))
    (side : ∀ b, f (g.sideCopy hk σ b) = h (g.sideCopy hk σ b)) : f = h := by
  funext ⟨a,ha⟩; have hm := ha; rw [g.extended_eq_remainder_union k σ] at hm
  rcases hm with hr | ⟨b,hb,he⟩
  · exact old ⟨a,hr⟩
  · exact (show g.sideCopy hk σ ⟨b,hb⟩ = ⟨a,ha⟩ from Subtype.ext he) ▸ side ⟨b,hb⟩

/-- Once the environment is frozen there is no multiplicity in passing to
ordinary-side maps. -/
theorem envFiber_side_injective (Good : (↥(K.extended k I σ S v u) → V) → Prop) (p : R →g G) (r : ↥(S.erase v) → V)
    (hk : 2 ≤ k) : Injective (fun f : K.EnvFiber k I σ S v u Good p r =>
    f.val.comp (g.sideCopy hk σ).toHom) := by
  intro f h he
  apply Subtype.ext; apply DFunLike.coe_injective
  apply g.extMap_ext hk
  · intro a; exact (((envKey_eq_iff ..).mp f.prop.2).1 a).trans (((envKey_eq_iff ..).mp h.prop.2).1 a).symm
  · exact DFunLike.congr_fun he

/-- All ordinary leaf values determined by the environment. The apparent
missing one is exactly the frozen value at `predecessor`. -/
def envRoots (hk : 2 ≤ k) (p : R →g G) (r : ↥(S.erase v) → V) (x : ↥S) : V :=
  if hx : x.val = v then p ⟨_,g.predecessor_mem_remainder hk σ⟩ else r ⟨x.val,mem_erase.mpr ⟨hx,x.prop⟩⟩

theorem envFiber_roots (Good : (↥(K.extended k I σ S v u) → V) → Prop) (p : R →g G) (r : ↥(S.erase v) → V)
    (hk : 2 ≤ k) (f : K.EnvFiber k I σ S v u Good p r) (x : ↥S) :
    f.val (g.sideCopy hk σ (K.sideRoot k S x)) = g.envRoots hk p r x := by
  obtain ⟨ho,hr⟩ := (envKey_eq_iff ..).mp f.prop.2
  by_cases hx : x.val = v
  · rw [envRoots,dif_pos hx]
    exact (congrArg f.val (show g.sideCopy hk σ (K.sideRoot k S x) = K.remainderCopy k I σ S v u ⟨_,g.predecessor_mem_remainder hk σ⟩ from
      Subtype.ext (by simp [hx]))).trans (ho _)
  · rw [envRoots,dif_neg hx]; exact hr ⟨x.val,mem_erase.mpr ⟨hx,x.prop⟩⟩

/-- At a specified value of the **first center**, the colored environment
fiber injects into the ordinary-side bucket with all roots and that center
specified. An independent bound on these buckets can therefore be used
without making any claim about conditional sampling laws. -/
theorem envFiber_color_card_le [Finite V] (Good : (↥(K.extended k I σ S v u) → V) → Prop) (p : R →g G) (r : ↥(S.erase v) → V)
    (hk : 2 ≤ k) (P : (↥(K.side k S) → V) → Prop)
    (test : ∀ f : K.EnvFiber k I σ S v u Good p r, P (f.val ∘ g.sideCopy hk σ)) (w : V) :
    Nat.card {f : K.EnvFiber k I σ S v u Good p r // f.val (g.sideCopy hk σ ⟨K.center k v,g.boundary.inside⟩) = w} ≤
      Nat.card {q : T →g G // P q ∧ (∀ x, q (K.sideRoot k S x) = g.envRoots hk p r x) ∧
        q ⟨K.center k v,g.boundary.inside⟩ = w} := by
  apply Nat.card_le_card_of_injective (fun f => ⟨f.val.val.comp (g.sideCopy hk σ).toHom,
    test f.val, g.envFiber_roots Good p r hk f.val, f.prop⟩)
  exact fun _ _ he => Subtype.ext (g.envFiber_side_injective Good p r hk (congrArg Subtype.val he))

section Counting
include g
variable {β : ℝ} (H : HostSeq β) (Good : ∀ i, (↥(K.extended k I σ S v u) → H.V i) → Prop)

/-- Raw hom count. The first factor counts actual tree homs, not arbitrary
vertex functions on the old frame. The two factors need not be independent. -/
theorem env_hom_card (hk : 2 ≤ k) (hI : K.Region I) (i D : ℕ)
    (fibers : ∀ p r, Nat.card (K.EnvFiber k I σ S v u (G := H.G i) (Good i) p r) ≤ D) :
    Nat.card {f : E →g H.G i // Good i f} ≤
      H.n i * (H.K * H.d i)^(Nat.card ↥(K.frameRemainder k I σ v) - 1) * (H.n i)^(S.card - 1) * D := by
  let key (f : {f : E →g H.G i // Good i f}) := K.envKey k I σ S v u f.val
  have hkey : ∀ y, Nat.card {f // key f = y} ≤ D := by
    rintro ⟨p,r⟩
    exact (Nat.card_le_card_of_injective (fun f : {f // key f = (p,r)} =>
      (⟨f.val.val,f.val.prop,f.prop⟩ : K.EnvFiber k I σ S v u (Good i) p r))
      (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun t : K.EnvFiber k I σ S v u (Good i) p r => t.val) he)))).trans (fibers p r)
  have h := PathTools.card_le_fibers key hkey
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ↥(S.erase v)),
    Fintype.card_coe, card_erase_of_mem g.boundary.inside] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (H.card_hom_bounds (g.remainder_isTree hk hI σ) i).2))

/-- Pointwise normalized-count environment bound. Its constant multiplier is
`D * H.K^(|frame minus v|-1)`, independent of the host index. -/
theorem env_card (hk : 2 ≤ k) (hI : K.Region I) (i D : ℕ)
    (fibers : ∀ p r, Nat.card (K.EnvFiber k I σ S v u (G := H.G i) (Good i) p r) ≤ D) :
    H.mass E Good i ≤ (D : ℝ) * (H.K : ℝ)^(Nat.card ↥(K.frameRemainder k I σ v) - 1) *
      (H.n i : ℝ)^(S.card - 1) / (H.d i : ℝ)^(K.sideEdges k S) := by
  let m := Nat.card ↥(K.frameRemainder k I σ v) - 1
  have h : (Nat.card {f : E →g H.G i // Good i f} : ℝ) ≤
      H.n i * ((H.K : ℝ) * H.d i)^m * (H.n i : ℝ)^(S.card-1) * D := by
    exact_mod_cast g.env_hom_card H Good hk hI i D fibers
  unfold HostSeq.mass
  apply (div_le_div_of_nonneg_right h (H.scale_pos _ _).le).trans_eq
  rw [g.scale_extended H hk σ i, HostSeq.scale, mul_pow]
  have hn : (0 : ℝ) < H.n i := by exact_mod_cast H.npos i
  have hd : (0 : ℝ) < H.d i := by exact_mod_cast H.dpos i
  dsimp only [m]; field_simp

/-- The cut inequality can be non-strict. Positivity of the side exponent
follows from the first cell's spoke. -/
theorem env_rare (hk : 2 ≤ k) (hI : K.Region I) (D : ℕ)
    (hcut : ((S.card-1 : ℕ) : ℝ) ≤ β * K.sideEdges k S)
    (fibers : ∀ i p r, Nat.card (K.EnvFiber k I σ S v u (G := H.G i) (Good i) p r) ≤ D) : H.Rare E Good := by
  apply squeeze_zero (H.mass_nonneg E Good) (fun i => g.env_card H Good hk hI i D (fibers i))
  simpa only [mul_zero, mul_div_assoc] using
    (H.tendsto_pow_div_degree_pow hcut (g.sideEdges_pos K k)).const_mul
      ((D : ℝ) * (H.K : ℝ)^(Nat.card ↥(K.frameRemainder k I σ v) - 1))

end Counting
end Growth
end Kernel
end Erdos571.Upper
