import Submission.Upper.IntervalGrow

/-! # Exact exposure fee for an interval batch

`binReads` and `extReads` are built scripts, not premises. The first reads a
forest rooted at the independently chosen names; the second reads at most
one light path and charges a degree for each remaining discarded-arm role.
`bounds` gives the two estimates used by `Batch.Paid`. `fee` bounds the
product of the **actual** key count and the maximum full-original
multiplicity at one (key, typed batch support). Neither estimate needs a
positive minimum degree, a nonempty host, nor a nonempty row family. -/

namespace Erdos571.Hub.Interval
open Finset SimpleGraph Batch Forest
variable {h k : ℕ} (B : Interval h) {a : Hubs h → ℕ} (hk : 2 ≤ k)

/-- Edge budget of the original template, including its `h+1` shorts. -/
def b (a : Hubs h → ℕ) (k : ℕ) := k * Fintype.card (Link a) + (h+1)

include hk in
theorem full_card : Fintype.card (Role a k) = b a k + 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  simp only [Role,Root,Inner,Link,Hubs,b,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.succ_eq_add_one,Nat.add_one_sub_one]
  ring

/-- The cap-forest edge charge and discarded-arm edge charge. -/
def capEdges (a : Hubs h → ℕ) := (B.frozen (a:=a) hk).card - (B.seeds (a:=a) hk).card
def discEdges (a : Hubs h → ℕ) := Fintype.card (Role a k) - (B.learned (a:=a) hk).card

theorem edge_account : B.capEdges hk a + B.discEdges hk a + (k * B.Y a + B.u) = b a k := by
  have hs := card_le_card (B.seeds_subset_frozen (a:=a) hk)
  have hl := card_le_univ (B.learned (a:=a) hk)
  have he := B.card_learned (a:=a) hk
  rw [B.card_roots hk,B.card_roles hk] at he
  rw [B.card_seeds hk,Y] at hs
  have hmul : k*B.U₀ a = (k-1)*B.U₀ a + B.U₀ a := by
    rw [← Nat.succ_mul]; congr 1; omega
  simp only [capEdges,discEdges,B.card_seeds,Y,Nat.mul_add,hmul]
  rw [full_card hk] at hl ⊢
  omega

theorem remaining_edges : B.capEdges hk a + B.discEdges hk a = b a k - (k*B.Y a+B.u) := by
  have := B.edge_account (a:=a) hk; omega

noncomputable def binReads : Script (template a k) k ∅ (B.frozen (a:=a) hk) (1+B.Y a) (B.capEdges hk a) 0 := by
  let s := Forest.starts (F:=template a k) (k:=k) (B.seeds hk)
  let e := Forest.edges (k:=k) (B.seeds (a:=a) hk) (B.frozen hk) (B.seeds_subset_frozen hk) (B.grows_frozen hk)
  simpa only [Nat.add_zero,Nat.zero_add,B.card_seeds,capEdges] using s.seq e

private noncomputable def missingRead : Script (template a k) k (B.initial (a:=a) hk) (B.learned (a:=a) hk) 0 0 (B.U₀ a) := by
  by_cases hm : B.miss a
  · rw [U₀,if_pos hm]
    let l : Link a := .inl (B.rightEdge hm.1.2.1)
    let p := arm (k:=k) l (by omega)
    apply Script.light p
    · have hr : hub (a:=a) (k:=k) B.r ∈ B.roles hk := B.hubs_subset_roles hk (B.hub_mem_hubs.mpr (B.mem_inside.mpr ⟨B.le,le_rfl⟩))
      change p.get 0 ∈ B.initial hk
      rw [show p.get 0 = hub B.r by simp [p,l,src]]; exact mem_union_right _ hr
    · have hr : hub (a:=a) (k:=k) (B.rightEdge hm.1.2.1).succ ∈ B.frozen hk :=
        (B.mem_frozen hk).mpr (Or.inr (Or.inr (B.rightEdge_lt _)))
      change p.get k ∈ B.initial hk
      rw [show p.get k = hub (B.rightEdge hm.1.2.1).succ by simp [p,l,atPos_end _ (by omega : 0 < k),dst]]
      exact mem_union_left _ hr
    · intro x hx; rcases mem_union.mp hx with hi|he; exact Or.inl hi
      rw [extra,dif_pos hm] at he; obtain ⟨j,-,rfl⟩ := mem_image.mp he
      right; refine ⟨⟨j.val+1,by omega⟩,?_⟩
      have hj : j.val+1 ≤ k := by omega
      have eq : p.get (j.val+1) = mid l j := by simp [p,hj]
      simpa only [Segment.get,min_eq_left hj] using eq
  · rw [U₀,if_neg hm]; exact Script.nil (by simp [learned,extra,hm])

noncomputable def extReads : Script (template a k) k (B.initial (a:=a) hk) Set.univ 0 (B.discEdges hk a) (B.U₀ a) := by
  let e := Forest.edges (k:=k) (B.learned (a:=a) hk) univ (subset_univ _) (B.grows_all hk)
  simpa only [coe_univ,card_univ,Nat.add_zero,Nat.zero_add,discEdges] using (B.missingRead hk).seq e

/-- Uniform host-independent cost for at most one light trace. -/
def feeConst (k s : ℕ) := max 1 (flowerCost (max 2 s) (k+1))

def extensionFee (a : Hubs h → ℕ) (D s : ℕ) := D^(B.discEdges hk a) * flowerCost (max 2 s) (k+1)^(B.U₀ a)

theorem script_product (n D s : ℕ) : ((B.binReads (a:=a) hk).ops.map (Read.cost n D s)).prod *
    ((B.extReads (a:=a) hk).ops.map (Read.cost n D s)).prod ≤
    feeConst k s * n^(1+B.Y a) * D^(b a k - (k*B.Y a+B.u)) := by
  rw [(B.binReads hk).price,(B.extReads hk).price,← B.remaining_edges hk,pow_add D]
  simp only [pow_zero,mul_one,one_mul]
  have hlight : flowerCost (max 2 s) (k+1)^(B.U₀ a) ≤ feeConst k s := by
    unfold U₀ feeConst; split <;> simp
  calc _ = (flowerCost (max 2 s) (k+1)^(B.U₀ a)) * (n^(1+B.Y a) * D^(B.capEdges hk a) * D^(B.discEdges hk a)) := by ac_rfl
       _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_right (n^(1+B.Y a) * D^(B.capEdges hk a) * D^(B.discEdges hk a)) hlight

section Host
variable {V : Type*} {G : SimpleGraph V}
abbrev Row (a : Hubs h → ℕ) (k : ℕ) (G : SimpleGraph V) := Copy (template a k) G

def rowKey (f : Row a k G) : ↥(B.frozen (a:=a) hk) → V := B.key hk f
noncomputable def batchSupport (f : Row a k G) := support (B.roles hk) (fun g : Row a k G ↦ ⇑g) f

open Classical in
noncomputable def fibre (O : Finset (Row a k G)) (b : ↥(B.frozen (a:=a) hk) → V) (t : Finset V) :=
  (binAt O (B.rowKey hk) b).filter fun f ↦ B.batchSupport hk f = t

@[simp] theorem mem_fibre {O : Finset (Row a k G)} {b : ↥(B.frozen (a:=a) hk) → V} {t : Finset V} {f : Row a k G} :
    f ∈ B.fibre hk O b t ↔ f ∈ O ∧ B.rowKey hk f = b ∧ B.batchSupport hk f = t := by
  classical simp only [fibre,binAt,mem_filter,and_assoc]

noncomputable def mult (O : Finset (Row a k G)) (b : ↥(B.frozen (a:=a) hk) → V) (t : Finset V) :=
  (B.fibre hk O b t).card

/-- Maximum over all used (key, support) pairs, zero for the empty family. -/
noncomputable def maxMult (O : Finset (Row a k G)) := O.sup fun f ↦ B.mult hk O (B.rowKey hk f) (B.batchSupport hk f)

open Classical in
theorem mult_le_max (O : Finset (Row a k G)) (b : ↥(B.frozen (a:=a) hk) → V) (t : Finset V) :
    B.mult hk O b t ≤ B.maxMult hk O := by
  classical
  by_cases hp : 0 < B.mult hk O b t
  · obtain ⟨f,hf⟩ := card_pos.mp hp
    obtain ⟨hi,hb,ht⟩ := (B.mem_fibre hk).mp hf
    exact hb ▸ ht ▸ (le_sup (f:=fun f ↦ B.mult hk O (B.rowKey hk f) (B.batchSupport hk f)) hi)
  · omega

open Classical in
theorem bounds [Fintype V] [DecidableRel G.Adj] (O : Finset (Row a k G)) (D s : ℕ)
    (deg : ∀ v, G.degree v ≤ D) (typed : TypedOn O (fun f ↦ ⇑f))
    (light : ∀ f ∈ O, Light (template a k) G k s f) :
    (O.image (B.rowKey hk)).card ≤ (Fintype.card V)^(1+B.Y a) * D^(B.capEdges hk a) ∧
    ∀ b t, B.mult hk O b t ≤ B.extensionFee hk a D s := by
  classical
  let val (f : Row a k G) := ⇑f
  have draw (f : Row a k G) : ∀ ⦃x y⦄, (template a k).Adj x y → G.Adj (val f x) (val f y) := fun {_ _} e ↦ f.toHom.map_adj e
  constructor
  · let p := B.binReads (a:=a) hk
    have cnt := p.count O (B.rowKey hk) val D s deg typed light (fun f _ ↦ draw f) (by simp)
      (fun _ _ _ _ he ↦ (B.key_eq_iff hk).mpr he)
    simpa only [pow_zero,mul_one] using cnt
  · intro b t
    let Z := B.fibre hk O b t
    have hO : Z ⊆ O := fun _ hi ↦ ((B.mem_fibre hk).mp hi).1
    have fixed : ∀ x ∈ B.initial hk, Pinned Z val x := by
      intro x hx i hi j hj
      rcases mem_union.mp hx with hf|hr
      · exact (B.key_eq_iff hk).mp (((B.mem_fibre hk).mp hi).2.1.trans ((B.mem_fibre hk).mp hj).2.1.symm) x hf
      · exact eq_on_of_support_eq typed (hO hi) (hO hj) (((B.mem_fibre hk).mp hi).2.2.trans ((B.mem_fibre hk).mp hj).2.2.symm) hr
    let q := B.extReads (a:=a) hk
    have cnt := q.count Z id val D s deg (fun _ hi _ hj _ _ he ↦ typed (hO hi) (hO hj) he)
      (fun i hi ↦ light i (hO hi)) (fun f _ ↦ draw f) fixed
      (fun i _ j _ he ↦ Copy.ext fun x ↦ he x (Set.mem_univ _))
    simpa only [image_id,pow_zero,one_mul,extensionFee,mult,Z] using cnt

open Classical in
/-- The paid version: usable as the `ext` and `charged` estimates without
taking an actual maximum in the application. -/
theorem charged [Fintype V] [DecidableRel G.Adj] (O : Finset (Row a k G)) (D s : ℕ)
    (deg : ∀ v, G.degree v ≤ D) (typed : TypedOn O (fun f ↦ ⇑f))
    (light : ∀ f ∈ O, Light (template a k) G k s f) :
    (O.image (B.rowKey hk)).card * B.extensionFee hk a D s ≤
    feeConst k s * (Fintype.card V)^(1+B.Y a) * D^(b a k - (k*B.Y a+B.u)) := by
  have h := B.script_product (a:=a) hk (Fintype.card V) D s
  rw [(B.binReads hk).price,(B.extReads hk).price] at h
  simp only [pow_zero,mul_one,one_mul] at h
  exact (Nat.mul_le_mul_right _ (B.bounds hk O D s deg typed light).1).trans h

open Classical in
theorem fee [Fintype V] [DecidableRel G.Adj] (O : Finset (Row a k G)) (D s : ℕ)
    (deg : ∀ v, G.degree v ≤ D) (typed : TypedOn O (fun f ↦ ⇑f))
    (light : ∀ f ∈ O, Light (template a k) G k s f) :
    (O.image (B.rowKey hk)).card * B.maxMult hk O ≤
    feeConst k s * (Fintype.card V)^(1+B.Y a) * D^(b a k - (k*B.Y a+B.u)) := by
  apply le_trans _ (B.charged hk O D s deg typed light)
  apply Nat.mul_le_mul_left; apply Finset.sup_le
  exact fun _ _ ↦ (B.bounds hk O D s deg typed light).2 _ _

end Host
end Erdos571.Hub.Interval
