import Submission.Proof.MesoVar18
import Submission.Proof.Deep18

/-! Counting *all* deletable prime incidences on the original natural rough arms. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option exponentiation.threshold 500
namespace Brun18.DelMeso
open Finset MesoVar
noncomputable section

/-- General natural interval rough population and its low-tag part. -/
def survivors (a H : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Ico a (a+H)).filter fun d ↦ ∀p∈S, ¬ p ∣ d

def sparse (a H : ℕ) (S A : Finset ℕ) : Finset ℕ :=
  (survivors a H S).filter fun d ↦ (((A.filter fun p ↦ p∣d).card:ℝ)) ≤ mass A/2

lemma mem_survivors {a H d : ℕ} {S : Finset ℕ} : d∈survivors a H S ↔
    a≤d ∧ d<a+H ∧ ∀p∈S,¬p∣d := by simp [survivors,and_assoc]

lemma ofNat_interval {x : ℤ} {a H : ℕ} (h : x∈Ico (a:ℤ) (a+H)) :
    (x.toNat:ℤ)=x ∧ x.toNat∈Ico a (a+H) := by
  have := mem_Ico.mp h; refine ⟨by omega,mem_Ico.mpr ?_⟩; constructor <;> omega

lemma card_survivors (a H : ℕ) (S : Finset ℕ) :
    (survivors a H S).card=(rough a H S).card := by
  apply card_bij' (fun (d:ℕ) _ ↦ (d:ℤ)) (fun (x:ℤ) _ ↦ x.toNat) _ _ _ _
  · intro d hd; obtain ⟨hl,hu,hp⟩ := mem_survivors.mp hd
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),by simpa using hp⟩
  · intro x hx; obtain ⟨hi,hx⟩ := mem_filter.mp hx
    obtain ⟨hr,ht⟩ := ofNat_interval hi
    have hh : x.natAbs=x.toNat := by simpa only [Int.natAbs_natCast] using congrArg Int.natAbs hr.symm
    exact mem_filter.mpr ⟨ht,by simpa [hh] using hx⟩
  · simp
  · intro x hx; exact (ofNat_interval (mem_filter.mp hx).1).1

lemma card_sparse (a H : ℕ) (S A : Finset ℕ) : (sparse a H S A).card=(low a H S A).card := by
  apply card_bij' (fun (d:ℕ) _ ↦ (d:ℤ)) (fun (x:ℤ) _ ↦ x.toNat) _ _ _ _
  · intro d hd; obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    obtain ⟨hl,hu,hp⟩ := mem_survivors.mp hd
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),by simpa [load] using And.intro hp hd'⟩
  · intro x hx; obtain ⟨hi,hp,h'⟩ := mem_filter.mp hx
    obtain ⟨hx,ht⟩ := ofNat_interval hi
    have hh : x.natAbs=x.toNat := by simpa only [Int.natAbs_natCast] using congrArg Int.natAbs hx.symm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,by simpa [hh] using hp⟩,by simpa [load,hh] using h'⟩
  · simp
  · intro x hx; exact (ofNat_interval (mem_filter.mp hx).1).1

private lemma avoid_zero_eq (a H : ℕ) (S : Finset ℕ) :
    Deep.avoid a H S (fun _ ↦ 0) = rough a H S := by
  ext x; simp only [Deep.avoid,rough,mem_filter,←Int.natCast_dvd,Int.modEq_zero_iff_dvd]

lemma deep_survivors (a H b : ℕ) (S : Finset ℕ) (hb : 2≤b)
    (hS : ∀p∈S, p.Prime ∧ p≤b) (hH : b^384≤H) :
    (H:ℝ)*vol S recp/2≤(survivors a H S).card ∧
    ((survivors a H S).card:ℝ)≤3*((H:ℝ)*vol S recp)/2 := by
  have h := Deep.exponential a H b 1 S (fun _ ↦ 0) hb hS hH
  rw [avoid_zero_eq,←card_survivors] at h
  rw [pow_one, abs_le] at h; constructor <;> linarith

/-- Superset of all parents `d/q` of the arm `[A,2A)` for q ≥ z. -/
def parents (A z : ℕ) (S : Finset ℕ) := survivors 0 (2*A/z+1) S

lemma parent_mem {A z d q : ℕ} {S : Finset ℕ} (hz : 0<z) (hzq : z≤q)
    (hd : d∈survivors A A S) (hq : q∣d) : d/q∈parents A z S := by
  obtain ⟨hl,hu,hd⟩ := mem_survivors.mp hd
  apply mem_survivors.mpr
  refine ⟨Nat.zero_le _,?_,fun p hp hp' ↦ hd p hp (dvd_trans hp' (Nat.div_dvd_of_dvd hq))⟩
  have hle : d/q≤(2*A)/z := by
    apply (Nat.le_div_iff_mul_le hz).mpr
    calc d/q*z ≤ d/q*q := Nat.mul_le_mul_left _ hzq
         _ ≤ d := Nat.div_mul_le_self ..
         _ ≤ _ := by omega
  omega

/-- Uniform comparison of a deleted-arm universe to the *actual* root rough population;
no logarithm is lost when summing over many bands. -/
theorem parent_price (A z b : ℕ) (S : Finset ℕ) (hb : 2≤b) (hz : 0<z)
    (hS : ∀p∈S, p.Prime ∧ p≤b) (hA : b^384*z≤A) :
    ((parents A z S).card:ℝ)*z ≤ 9*(survivors A A S).card := by
  have hpow : 1≤b^384 := Nat.one_le_pow _ _ (by omega)
  have hza : z≤A := (by simpa using Nat.mul_le_mul_right z hpow : z≤b^384*z).trans hA
  have hpA : b^384≤A := (by simpa using Nat.mul_le_mul_left (b^384) hz : b^384≤b^384*z).trans hA
  have hpz : b^384≤2*A/z+1 := by
    have := (Nat.le_div_iff_mul_le hz).mpr (show b^384*z≤2*A by omega)
    omega
  have hi := (deep_survivors 0 _ b S hb hS hpz).2
  have lo := (deep_survivors A A b S hb hS hpA).1
  change ((parents A z S).card:ℝ)≤3*((((2*A/z+1:ℕ):ℝ))*vol S recp)/2 at hi
  have hn : (2*A/z+1)*z≤3*A := by
    rw [Nat.add_mul,Nat.one_mul]; have := Nat.div_mul_le_self (2*A) z; omega
  have hnr : (((2*A/z+1:ℕ):ℝ))*(z:ℝ)≤3*A := by exact_mod_cast hn
  have hv : 0≤vol S recp := vol_nonneg fun p hp ↦ by linarith [(recp_small (hS p hp).1).2]
  linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) z),lo,mul_le_mul_of_nonneg_right hnr hv]

variable {β ι κ : Type*} [DecidableEq β] [DecidableEq ι] [DecidableEq κ]

/-- Tags available on an actual arm value, and q-children drawn from a specific set
of original pairs. -/
def tags (T : Finset ℕ) (d : ℕ) := T.filter fun q ↦ q∣d

def children (Q : Finset ℕ) (U : Finset (ℕ × β)) (y : ℕ × β) :=
  Q.filter fun q ↦ (y.1*q,y.2)∈U

omit [DecidableEq β] in
lemma lower_deletions (A : ℕ) (S T : Finset ℕ) (E : Finset β) (U : Finset (ℕ × β))
    (hU : U ⊆ survivors A A S ×ˢ E) :
    mass T / 2 * ((U.card:ℝ) - (sparse A A S T).card * E.card) ≤
    ∑ x∈U, ((tags T x.1).card:ℝ) := by
  let U0 := U.filter fun x ↦ x.1∈sparse A A S T
  let U1 := U.filter fun x ↦ x.1∉sparse A A S T
  have hU0 : U0 ⊆ sparse A A S T ×ˢ E := by
    intro x hx; have h := mem_filter.mp hx
    exact mem_product.mpr ⟨h.2,(mem_product.mp (hU h.1)).2⟩
  have h0 : (U0.card:ℝ) ≤ (sparse A A S T).card * E.card := by
    exact_mod_cast (card_le_card hU0).trans_eq (card_product _ _)
  have hs : U0.card+U1.card=U.card := card_filter_add_card_filter_not ..
  have hs' : (U0.card:ℝ)+U1.card=U.card := by exact_mod_cast hs
  have hm0 : 0 ≤ mass T /2 := by unfold mass recp; positivity
  calc _ ≤ (U1.card:ℝ)*(mass T/2) := by
         rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hm0
       _ = ∑_x∈U1,mass T/2 := by simp
       _ ≤ ∑x∈U1,((tags T x.1).card:ℝ) := by
         apply sum_le_sum; intro x hx; obtain ⟨hu,hx⟩ := mem_filter.mp hx
         have hu' := (mem_product.mp (hU hu)).1
         exact le_of_lt (lt_of_not_ge fun h ↦ hx (mem_filter.mpr ⟨hu',h⟩))
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ Nat.cast_nonneg _)

private lemma card_transpose {α : Type*} (P : Finset α) (Q : Finset ℕ)
    (r : α → ℕ → Prop) [∀x y, Decidable (r x y)] :
    ∑ x∈P,(Q.filter (r x)).card = ∑q∈Q,(P.filter (r · q)).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

/-- Counting in a shell is exact even after restriction to arbitrary original pairs:
`(d,e,q)` with `q|d` is in bijection with `(d/q,e,q)`. -/
theorem shell_count (A z : ℕ) (S Q : Finset ℕ) (E : Finset β) (U : Finset (ℕ × β))
    (hU : U ⊆ survivors A A S ×ˢ E) (hz : 0<z) (hq : ∀q∈Q,z≤q) :
    ∑x∈U,(tags Q x.1).card = ∑y∈parents A z S ×ˢ E,(children Q U y).card := by
  unfold tags children
  rw [card_transpose U Q (fun x q ↦ q∣x.1), card_transpose (parents A z S ×ˢ E) Q (fun (y:ℕ×β) q ↦ (y.1*q,y.2)∈U)]
  apply sum_congr rfl; intro q hqQ
  apply card_bij' (fun (x:ℕ×β) _ ↦ (x.1/q,x.2)) (fun (y:ℕ×β) _ ↦ (y.1*q,y.2)) _ _ _ _
  · intro x hx; obtain ⟨hx,hd⟩ := mem_filter.mp hx
    have h := mem_product.mp (hU hx)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨parent_mem hz (hq q hqQ) h.1 hd,h.2⟩,
      by simpa [Nat.div_mul_cancel hd] using hx⟩
  · intro y hy; obtain ⟨_,h⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h,dvd_mul_left ..⟩
  · intro x hx; simp [Nat.div_mul_cancel (mem_filter.mp hx).2]
  · intro y _; simp [Nat.mul_div_cancel _ (hz.trans_le (hq q hqQ))]

/-- A shell's q-prices aggregated at their own reciprocals. -/
lemma reciprocal_price (z W : ℕ) (Q : Finset ℕ) (hq : ∀q∈Q,0<q ∧ q≤W*z) :
    (Q.card:ℝ) ≤ (W:ℝ)*z*mass Q := by
  unfold mass; rw [mul_sum]
  calc _ = ∑_q∈Q, (1:ℝ) := by simp
       _ ≤ _ := by
         apply sum_le_sum; intro q hh; unfold recp
         have h : (q:ℝ)≤(W:ℝ)*z := by exact_mod_cast (hq q hh).2
         rw [←div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast (hq q hh).1 : 0<(q:ℝ)),one_mul]
         exact h

omit [DecidableEq κ] in
/-- Price of all unhosted (actual) q-children in a shell, using a list of possible
diagnostic tests. Heavy parents outside their exception sets must certify their q's.
A child only needs one detector, and the detector can differ with q. -/
theorem list_price (Q : Finset ℕ) (P B H : Finset (ℕ × β)) (J : Finset κ) (θ : ℝ)
    (W : κ → ℕ × β → Finset ℕ) (X : κ → Finset (ℕ × β)) (hθ : 0≤θ)
    (hcatch : ∀y∈P, ∀q∈children Q B y, ∃k∈J, q∈W k y)
    (hrich : ∀k∈J, ∀y∈P, y∉X k → θ*Q.card < (W k y).card →
      ∀q∈W k y, q∈children Q B y → (y.1*q,y.2)∈H) :
    ∑y∈P,((children Q (B\H) y).card:ℝ) ≤
    P.card*(J.card*θ*Q.card) + ∑k∈J, (X k).card*(Q.card:ℝ) := by
  classical
  let V k y := (children Q (B\H) y).filter (·∈W k y)
  have hsub y (hy:y∈P) : children Q (B\H) y ⊆ J.biUnion fun k ↦ V k y := by
    intro q hq; have h := mem_filter.mp hq
    obtain ⟨k,hk,hw⟩ := hcatch y hy q (mem_filter.mpr ⟨h.1,(mem_sdiff.mp h.2).1⟩)
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hq,hw⟩⟩
  have hcap k (hk:k∈J) y (hy:y∈P) : ((V k y).card:ℝ) ≤
      θ*Q.card + (if y∈X k then (Q.card:ℝ) else 0) := by
    by_cases hx : y∈X k
    · rw [if_pos hx]
      have hv : V k y ⊆ Q := fun _ hh ↦ (mem_filter.mp (mem_filter.mp hh).1).1
      exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast card_le_card hv)
    · rw [if_neg hx,add_zero]
      by_cases h : θ*Q.card < (W k y).card
      · have hV : V k y = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr; intro q hh
          obtain ⟨ha,hw⟩ := mem_filter.mp hh; have ha' := mem_filter.mp ha
          have hu := mem_sdiff.mp ha'.2
          exact hu.2 (hrich k hk y hy hx h q hw (mem_filter.mpr ⟨ha'.1,hu.1⟩))
        rw [hV]; simp; positivity
      · apply le_trans _ (le_of_not_gt h); exact_mod_cast card_le_card <|
          show V k y ⊆ W k y from fun _ h ↦ (mem_filter.mp h).2
  calc _ ≤ ∑y∈P,∑k∈J, ((V k y).card:ℝ) := by
         apply sum_le_sum; intro y hy
         exact_mod_cast (card_le_card (hsub y hy)).trans card_biUnion_le
       _ ≤ ∑y∈P,∑k∈J, (θ*Q.card + (if y∈X k then (Q.card:ℝ) else 0)) := by
         apply sum_le_sum; intro y hy; apply sum_le_sum; intro k hk; exact hcap k hk y hy
       _ = P.card*(J.card*θ*Q.card) + ∑k∈J, #(P.filter (·∈X k))*(Q.card:ℝ) := by
         simp only [sum_add_distrib,sum_const,nsmul_eq_mul]; rw [sum_comm (s:=P) (t:=J)]
         congr 1
         · ring
         · apply sum_congr rfl; intro k _; rw [← sum_filter, sum_const,nsmul_eq_mul]
       _ ≤ _ := by
         apply add_le_add le_rfl; apply sum_le_sum; intro k _; gcongr
         exact fun _ h ↦ (mem_filter.mp h).2


/-- A sampled shell catalogue: q-ranges, detection templates, and exceptional
*parent pairs* lost by cloud geometry in each template. -/
structure Book (ι κ β : Type*) where
  bands : Finset ι
  level : ι → ℕ
  probes : ι → Finset ℕ
  tests : Finset κ
  found : ι → κ → ℕ × β → Finset ℕ
  exc : ι → κ → Finset (ℕ × β)

namespace Book
variable (a : Book ι κ β)

def pool := a.bands.biUnion a.probes

def cloudCost : ℝ := ∑s∈a.bands,∑k∈a.tests,(a.exc s k).card*((a.probes s).card:ℝ)

def Ranges (A b width : ℕ) : Prop :=
  (a.bands:Set ι).PairwiseDisjoint a.probes ∧ ∀s∈a.bands, 0<a.level s ∧ b^384*a.level s≤A ∧
    ∀q∈a.probes s,a.level s≤q ∧ q≤width*a.level s

/-- Detection is required on the original pair for *each* permissible prime deletion,
not just a specially selected deletion per pair. -/
def Detects (B : Finset (ℕ × β)) : Prop := ∀x∈B, ∀s∈a.bands, ∀q∈a.probes s,
  q∣x.1 → ∃k∈a.tests,q∈a.found s k (x.1/q,x.2)

/-- Any genuinely caught child of a sufficiently rich parent outside the cloud
exceptions has already been covered on the original pair set `H`. -/
def Certifies (A : ℕ) (S : Finset ℕ) (E : Finset β) (B H : Finset (ℕ × β)) (θ : ℝ) : Prop :=
  ∀s∈a.bands, ∀k∈a.tests, ∀y∈parents A (a.level s) S ×ˢ E, y∉a.exc s k →
    θ*(a.probes s).card < (a.found s k y).card → ∀q∈a.found s k y,
      q∈children (a.probes s) B y → (y.1*q,y.2)∈H

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq β] in
lemma total_mass (hd : (a.bands:Set ι).PairwiseDisjoint a.probes) :
    mass a.pool = ∑s∈a.bands, mass (a.probes s) := sum_biUnion hd

omit [DecidableEq ι] [DecidableEq κ] in
/-- The logarithm-free global bound after *all* prime deletions are combined. Tests
and parent signatures may differ by shell; no individual shell is assumed to cover
a positive fraction of original pairs. -/
theorem residual (A b width : ℕ) (S : Finset ℕ) (E : Finset β) (B H : Finset (ℕ×β))
    (θ : ℝ) (hθ : 0≤θ) (hb : 2≤b) (hS : ∀p∈S,p.Prime ∧ p≤b) (hr : a.Ranges A b width)
    (hB : B⊆survivors A A S ×ˢ E) (hD : a.Detects B) (hH : a.Certifies A S E B H θ) :
    mass a.pool/2 * (((B\H).card:ℝ) - (sparse A A S a.pool).card*E.card) ≤
      9*width*a.tests.card*θ*(survivors A A S).card*E.card*mass a.pool + a.cloudCost := by
  classical
  let U := B\H
  have hU : U⊆survivors A A S ×ˢ E := sdiff_subset.trans hB
  have hmass (Q : Finset ℕ) : 0 ≤ mass Q := by unfold mass recp; positivity
  have hpoint (x : ℕ×β) : ((tags a.pool x.1).card:ℝ) ≤ ∑s∈a.bands, ((tags (a.probes s) x.1).card:ℝ) := by
    unfold tags pool; rw [filter_biUnion]; exact_mod_cast card_biUnion_le
  let V : ℝ := 9*width*a.tests.card*θ*(survivors A A S).card*E.card
  have hband s (hs:s∈a.bands) : ∑x∈U, ((tags (a.probes s) x.1).card:ℝ) ≤
      V*mass (a.probes s)+∑k∈a.tests,(a.exc s k).card*((a.probes s).card:ℝ) := by
    obtain ⟨hz,hA,hq⟩ := hr.2 s hs
    let Q := a.probes s
    let z := a.level s
    let P := parents A z S ×ˢ E
    have hcatch y (_:y∈P) q (hh:q∈children Q B y) : ∃k∈a.tests,q∈a.found s k y := by
      obtain ⟨hqQ,hB'⟩ := mem_filter.mp hh
      have hkp := hD (y.1*q,y.2) hB' s hs q hqQ (dvd_mul_left ..)
      simpa only [Nat.mul_div_cancel _ (hz.trans_le (hq q hqQ).1),Prod.mk.eta] using hkp
    have hlist := list_price Q P B H a.tests θ (a.found s) (a.exc s) hθ hcatch (hH s hs)
    have hcnt : ∑x∈U, ((tags Q x.1).card:ℝ) = ∑y∈P, ((children Q U y).card:ℝ) := by
      exact_mod_cast shell_count A z S Q E U hU hz (fun q h ↦ (hq q h).1)
    have hp := parent_price A z b S hb hz hS hA
    have hm := reciprocal_price z width Q (fun q h ↦ ⟨hz.trans_le (hq q h).1,(hq q h).2⟩)
    have hmain : (P.card:ℝ)*(a.tests.card*θ*Q.card)≤V*mass Q := by
      dsimp only [P]; rw [card_product,Nat.cast_mul]
      calc _ = (((parents A z S).card:ℝ)*E.card*(a.tests.card*θ))*Q.card := by ring
           _ ≤ (((parents A z S).card:ℝ)*E.card*(a.tests.card*θ))*((width:ℝ)*z*mass Q) := by gcongr
           _ = (((parents A z S).card:ℝ)*z)*(E.card*(a.tests.card*θ)*width*mass Q) := by ring
           _ ≤ (9*((survivors A A S).card:ℝ))*(E.card*(a.tests.card*θ)*width*mass Q) := by
                apply mul_le_mul_of_nonneg_right hp; positivity [hmass Q]
           _ = _ := by dsimp [V]; ring
    exact hcnt.le.trans (hlist.trans (add_le_add_left hmain _))
  calc _ ≤ ∑x∈U,((tags a.pool x.1).card:ℝ) := lower_deletions A S a.pool E U hU
       _ ≤ ∑x∈U,∑s∈a.bands, ((tags (a.probes s) x.1).card:ℝ) := sum_le_sum fun x _ ↦ hpoint x
       _ = ∑s∈a.bands,∑x∈U, ((tags (a.probes s) x.1).card:ℝ) := sum_comm
       _ ≤ ∑s∈a.bands, (V*mass (a.probes s)+∑k∈a.tests,(a.exc s k).card*((a.probes s).card:ℝ)) :=
         sum_le_sum hband
       _ = _ := by rw [sum_add_distrib,←mul_sum,←total_mass a hr.1]; rfl


omit [DecidableEq ι] [DecidableEq κ] in
/-- Quantitative normalized transfer. Finite exponent `s` is chosen solely from the
density floor α. Geometric exceptions, light-test density and the known underlying
natural sieve each consume a separately specified constant fraction of the budget. -/
theorem abundant (α : ℝ) (hα : 0<α) (hα1 : α≤1) : ∃s : ℕ,
    ∀(A b width : ℕ) (S : Finset ℕ) (E : Finset β) (B H : Finset (ℕ×β)) (θ : ℝ),
    0≤θ → 2≤b → (∀p∈S,p.Prime ∧ p≤b) → (∀q∈a.pool,q.Prime) → Disjoint S a.pool →
    256≤α*mass a.pool → 1600*cost b s*((a.pool.card:ℝ)+1)^2 ≤ α*((A:ℝ)*vol S recp) →
    a.Ranges A b width → B⊆survivors A A S ×ˢ E → a.Detects B → a.Certifies A S E B H θ →
    9*width*a.tests.card*θ ≤ α/16 →
    a.cloudCost ≤ (α/16)*(survivors A A S).card*E.card*mass a.pool →
    α*(survivors A A S).card*E.card ≤ B.card →
    (α/2)*(survivors A A S).card*E.card ≤ (B∩H).card := by
  obtain ⟨s,hs⟩ := relative (α/8) (by positivity) (by linarith)
  refine ⟨s,?_⟩
  intro A b width S E B H θ hθ hb hS hQ hSQ hμ hc hr hB hD hH hlight hcloud hpop
  let D := survivors A A S
  let μ := mass a.pool
  have hμ' : 0<μ := by
    by_contra! hh; linarith only [hμ,mul_nonpos_of_nonneg_of_nonpos hα.le hh]
  have hlow := hs A A b S a.pool (by omega) hS hQ hSQ (by linarith) (by linarith)
  rw [←card_sparse,←card_survivors] at hlow
  have h := a.residual A b width S E B H θ hθ hb hS hr hB hD hH
  have hcs : ((B\H).card:ℝ)+(B∩H).card=B.card := by exact_mod_cast card_sdiff_add_card_inter B H
  let M := (D.card:ℝ)*E.card
  have hV : 9*(width:ℝ)*a.tests.card*θ*D.card*E.card*μ ≤ (α/16)*M*μ := calc
    _ = (9*(width:ℝ)*a.tests.card*θ)*(M*μ) := by dsimp only [M]; ring
    _ ≤ (α/16)*(M*μ) := by apply mul_le_mul_of_nonneg_right hlight; dsimp only [M]; positivity
    _ = _ := by ring
  have hU : ((B\H).card:ℝ)≤α/2*M := by
    apply le_of_mul_le_mul_right _ hμ'
    change μ/2*(_-_)≤_+_ at h
    change ((sparse A A S a.pool).card:ℝ)≤α/8*D.card at hlow
    change a.cloudCost≤α/16*D.card*E.card*μ at hcloud
    dsimp only [M] at hV ⊢
    change (α/2*((D.card:ℝ)*E.card))*μ ≥ _
    have hm : 0≤α*D.card*E.card*μ := by positivity
    linarith only [h,hcloud,hV, mul_le_mul_of_nonneg_right hlow (mul_nonneg (Nat.cast_nonneg (α:=ℝ) E.card) hμ'.le), hm]
  change α*D.card*E.card ≤ B.card at hpop
  change α/2*D.card*E.card ≤ (B∩H).card
  dsimp only [M] at hU; linarith only [hU,hpop,hcs]

end Book

/-- Compatibility of the actual CRT row representatives under divisor projection. -/
def Compatible (C : ℕ → ℤ) := ∀d m : ℕ,d∣m → (d:ℤ)∣C m-C d

abbrev Form := ℕ × ℤ

def ratio (f : Form) : ℚ := (f.2:ℚ)/(f.1:ℚ)

def AlignsAt (C : ℕ → ℤ) (f : Form) (d j : ℕ) := (j:ℤ)∣(f.1:ℤ)*C d-f.2

lemma line_matches (C : ℕ → ℤ) (hC : Compatible C) (f : Form) (m j d : ℕ) (t : ℤ)
    (h : (f.1:ℤ)*C m=f.2+t*m) (hjm:j∣m) (hjd:j∣d) : AlignsAt C f d j := by
  have h1 := hC j m hjm
  have h2 := hC j d hjd
  have hjm' : (j:ℤ)∣m := by exact_mod_cast hjm
  have h3 : (j:ℤ)∣C d-C m := by simpa only [sub_sub_sub_cancel_right] using dvd_sub h2 h1
  have h4 : (j:ℤ) ∣ (f.1:ℤ)*(C d-C m)+t*m := dvd_add (dvd_mul_of_dvd_right h3 _) (dvd_mul_of_dvd_right hjm' _)
  unfold AlignsAt; convert h4 using 1; linear_combination h

/-- One rational host's actual original edges. Both arms use the same unreduced
presentation; only a single pivot q in the first arm may have been deleted. -/
noncomputable def hosted (C : ℕ → ℤ) (L : Finset Form) (T : Finset ℕ)
    (B : Finset (ℕ×ℕ)) (h : ℚ) : Finset (ℕ×ℕ) := by
  classical exact B.filter fun x ↦ ∃f∈L,ratio f=h ∧ AlignsAt C f x.2 x.2 ∧
    ∃q∈T,q∣x.1 ∧ AlignsAt C f x.1 (x.1/q)

namespace Book
variable (a : Book ι κ ℕ)

/-- Projection of actual sufficiently rich cloud lines at stride `g*(d/q)*e`
back to the original pairs `(d,e)`, with a finite dictionary of intercepts. -/
def HasLines (A g : ℕ) (S E : Finset ℕ) (C : ℕ→ℤ) (L : Finset Form) (θ : ℝ) : Prop :=
  ∀s∈a.bands, ∀k∈a.tests, ∀y∈parents A (a.level s) S ×ˢ E, y∉a.exc s k →
    θ*(a.probes s).card < (a.found s k y).card →
      ∃f∈L, ∃t:ℤ, (f.1:ℤ)*C (g*y.1*y.2) = f.2 + t*((g*y.1*y.2:ℕ):ℤ)

omit [DecidableEq ι] [DecidableEq κ] in
theorem certifies_hosted (A b width g : ℕ) (S E : Finset ℕ) (C : ℕ→ℤ) (hC : Compatible C)
    (L : Finset Form) (θ : ℝ) (B : Finset (ℕ×ℕ)) (hr : a.Ranges A b width)
    (hL : a.HasLines A g S E C L θ) :
    a.Certifies A S E B ((L.image ratio).biUnion (hosted C L a.pool B)) θ := by
  classical
  intro s hs k hk y hy hex hrich q _ hq
  obtain ⟨f,hf,t,ht⟩ := hL s hs k hk y hy hex hrich
  obtain ⟨hqQ,hB⟩ := mem_filter.mp hq
  apply mem_biUnion.mpr; refine ⟨ratio f,mem_image_of_mem _ hf,mem_filter.mpr ⟨hB,f,hf,rfl,?_,q,?_,?_,?_⟩⟩
  · exact line_matches C hC f _ _ _ t ht (dvd_mul_left ..) dvd_rfl
  · exact mem_biUnion.mpr ⟨s,hs,hqQ⟩
  · exact dvd_mul_left ..
  · have hpos := (hr.2 s hs).1.trans_le ((hr.2 s hs).2.2 q hqQ).1
    rw [Nat.mul_div_cancel _ hpos]
    exact line_matches C hC f _ _ _ t ht (dvd_mul_of_dvd_left (dvd_mul_left ..) _) (dvd_mul_right ..)

end Book

/-- All macro vertices potentially shared by different rational intercepts: their
finite arithmetic cost is from divisors of a nonzero cross product times at most two
pivot primes. In the second arm we use the dummy pivot 1. -/
def obstruction (L : Finset Form) (T : Finset ℕ) : Finset ℕ :=
  (L×ˢL).biUnion fun u ↦ ((insert 1 T)×ˢ(insert 1 T)).biUnion fun v ↦
    (((u.1.1:ℤ)*u.2.2-(u.2.1:ℤ)*u.1.2)*(v.1:ℤ)*v.2).natAbs.divisors

private lemma cross_ne {f g : Form} (hf : 0<f.1) (hg : 0<g.1) (hh : ratio f≠ratio g) :
    (f.1:ℤ)*g.2-(g.1:ℤ)*f.2≠0 := by
  intro h; apply hh; unfold ratio
  rw [div_eq_div_iff (by exact_mod_cast hf.ne') (by exact_mod_cast hg.ne')]
  have h' := sub_eq_zero.mp h
  exact_mod_cast show f.2*(g.1:ℤ)=g.2*(f.1:ℤ) by linarith only [h']

lemma central_divisor (C : ℕ→ℤ) {L : Finset Form} {T : Finset ℕ} {d q r : ℕ} {f g : Form}
    (hf:f∈L) (hg:g∈L) (hu:0<f.1) (hv:0<g.1) (hne:ratio f≠ratio g)
    (hq:q∈insert 1 T) (hr:r∈insert 1 T) (hq0:0<q) (hr0:0<r)
    (hqd:q∣d) (hrd:r∣d) (ha:AlignsAt C f d (d/q)) (hb:AlignsAt C g d (d/r)) :
    d∈obstruction L T := by
  apply mem_biUnion.mpr; refine ⟨(f,g),mem_product.mpr ⟨hf,hg⟩,mem_biUnion.mpr ⟨(q,r),mem_product.mpr ⟨hq,hr⟩,?_⟩⟩
  apply Nat.mem_divisors.mpr; constructor
  · have first (q:ℕ) (hqd:q∣d) (f:Form) (h':AlignsAt C f d (d/q)) :
        (d:ℤ)∣(q:ℤ)*((f.1:ℤ)*C d-f.2) := by
      have h := mul_dvd_mul_left (q:ℤ) h'
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hqd] at h; exact h
    have h1 := dvd_mul_of_dvd_right (first q hqd f ha) ((g.1:ℤ)*r)
    have h2 := dvd_mul_of_dvd_right (first r hrd g hb) ((f.1:ℤ)*q)
    rw [←Int.natCast_dvd]; change (d:ℤ)∣((f.1:ℤ)*g.2-(g.1:ℤ)*f.2)*(q:ℤ)*r
    rw [show ((f.1:ℤ)*g.2-(g.1:ℤ)*f.2)*(q:ℤ)*r =
      ((g.1:ℤ)*r)*((q:ℤ)*((f.1:ℤ)*C d-f.2)) - ((f.1:ℤ)*q)*((r:ℤ)*((g.1:ℤ)*C d-g.2)) by ring]
    exact dvd_sub h1 h2
  · exact Int.natAbs_ne_zero.mpr <| mul_ne_zero (mul_ne_zero (cross_ne hu hv hne) (by exact_mod_cast hq0.ne'))
      (by exact_mod_cast hr0.ne')

private lemma clean_shadows (C : ℕ→ℤ) (L : Finset Form) (hL : ∀f∈L,0<f.1) (T : Finset ℕ)
    (hT : ∀q∈T,0<q) (B : Finset (ℕ×ℕ)) {h h' : ℚ} (hh:h≠h') {x y : ℕ×ℕ}
    (hx : x∈hosted C L T B h) (hy : y∈hosted C L T B h') :
    (x.1=y.1 → x.1∈obstruction L T) ∧ (x.2=y.2 → x.2∈obstruction L T) := by
  classical
  obtain ⟨_,f,hf,hfr,hfe,q,hq,hqd,ha⟩ := mem_filter.mp hx
  obtain ⟨_,g,hg,hgr,hge,r,hr,hrd,hb⟩ := mem_filter.mp hy
  have hn : ratio f ≠ ratio g := by rwa [hfr,hgr]
  constructor
  · intro he; rw [←he] at hrd hb
    exact central_divisor C hf hg (hL f hf) (hL g hg) hn (mem_insert_of_mem hq) (mem_insert_of_mem hr) (hT q hq) (hT r hr) hqd hrd ha hb
  · intro he; rw [←he] at hge
    exact central_divisor C hf hg (hL f hf) (hL g hg) hn (mem_insert_self ..) (mem_insert_self ..)
      zero_lt_one zero_lt_one (one_dvd _) (one_dvd _) (by simpa using hfe) (by simpa using hge)

/-- Both coordinate shadows are disjoint after removal of the obstruction vertices,
so one host carries many *actual original edges*, not just two large unrelated arms. -/
theorem dominant_host (C : ℕ→ℤ) (L : Finset Form) (hL : ∀f∈L,0<f.1) (T : Finset ℕ)
    (hT : ∀q∈T,0<q) (D E : Finset ℕ) (B : Finset (ℕ×ℕ)) (hB : B⊆D×ˢE)
    (δ : ℝ) (hδ : 0<δ) (hM : 0<D.card*E.card)
    (hpop : δ*D.card*E.card + (obstruction L T).card*((D.card:ℝ)+E.card) ≤
      ((L.image ratio).biUnion (hosted C L T B)).card) :
    ∃h∈L.image ratio, δ^2*D.card*E.card ≤ (hosted C L T B h).card := by
  classical
  let I := L.image ratio
  let N := obstruction L T
  let Y := hosted C L T B
  let Z h := (Y h).filter fun x ↦ x.1∉N ∧ x.2∉N
  let P := I.biUnion Y
  have hY h : Y h ⊆ B := filter_subset ..
  have hZ h : Z h ⊆ Y h := filter_subset ..
  have hs : P ⊆ I.biUnion Z ∪ (N×ˢE ∪ D×ˢN) := by
    intro x hx; obtain ⟨h,hh,hx⟩ := mem_biUnion.mp hx
    have hz := mem_product.mp (hB (hY h hx))
    by_cases hN:x.1∈N
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨hN,hz.2⟩))
    by_cases hN':x.2∈N
    · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨hz.1,hN'⟩))
    exact mem_union_left _ (mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨hx,hN,hN'⟩⟩)
  have hv : P.card ≤ (I.biUnion Z).card + (N.card*E.card+D.card*N.card) := calc
    _ ≤ _ := card_le_card hs
    _ ≤ _ := card_union_le ..
    _ ≤ _ := by rw [← card_product,← card_product]; exact Nat.add_le_add_left (card_union_le ..) _
  have hsum : δ*D.card*E.card ≤ ∑h∈I, ((Z h).card:ℝ) := by
    have hv' : (P.card:ℝ) ≤ (I.biUnion Z).card + (N.card*E.card+D.card*N.card:ℝ) := by exact_mod_cast hv
    have hlen : ((I.biUnion Z).card:ℝ)≤ ∑h∈I, ((Z h).card:ℝ) := by exact_mod_cast card_biUnion_le
    change δ*D.card*E.card + N.card*((D.card:ℝ)+E.card) ≤ P.card at hpop
    linarith only [hpop,hv',hlen]
  have hxpos : 0<(D.card:ℝ)*E.card := by exact_mod_cast hM
  have hne : I.Nonempty := by
    by_contra! h; rw [h,sum_empty] at hsum
    linarith only [hsum,mul_pos hδ hxpos]
  obtain ⟨t,ht,hmax⟩ := exists_max_image I (fun h ↦ (Z h).card) hne
  let U h := (Z h).image Prod.fst
  let V h := (Z h).image Prod.snd
  have hsubU : I.biUnion U ⊆ D := by
    intro d hd; obtain ⟨h,_,hv⟩ := mem_biUnion.mp hd; obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (mem_product.mp (hB (hY h (hZ h hx)))).1
  have hsubV : I.biUnion V ⊆ E := by
    intro e he; obtain ⟨h,_,hv⟩ := mem_biUnion.mp he; obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (mem_product.mp (hB (hY h (hZ h hx)))).2
  have hU : (I:Set ℚ).PairwiseDisjoint U := by
    intro h _ h' _ hh; apply disjoint_left.mpr; intro d h1 h2
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h1; obtain ⟨y,hy,he⟩ := mem_image.mp h2
    exact (mem_filter.mp hx).2.1 ((clean_shadows C L hL T hT B hh (hZ h hx) (hZ h' hy)).1 he.symm)
  have hV : (I:Set ℚ).PairwiseDisjoint V := by
    intro h _ h' _ hh; apply disjoint_left.mpr; intro e h1 h2
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h1; obtain ⟨y,hy,he⟩ := mem_image.mp h2
    exact (mem_filter.mp hx).2.2 ((clean_shadows C L hL T hT B hh (hZ h hx) (hZ h' hy)).2 he.symm)
  have hc (h) : (Z h).card ≤ (U h).card * (V h).card := (card_le_card (t:=U h ×ˢ V h) <|
    fun x hx ↦ mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩).trans_eq (card_product ..)
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul (R:=ℕ) I (f:=fun h ↦ (Z t).card*(U h).card) (g:=fun h ↦ (V h).card)
    (r:=fun h ↦ (Z h).card) (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ Nat.zero_le _)
    (fun h hh ↦ (by simpa [sq,mul_assoc] using Nat.mul_le_mul (hmax h hh) (hc h)))
  rw [←mul_sum,← card_biUnion hU,←card_biUnion hV] at hCS
  have hsq : (∑h∈I,((Z h).card:ℝ))^2 ≤ (Y t).card * ((D.card:ℝ)*E.card) := by
    exact_mod_cast hCS.trans ((Nat.mul_le_mul (Nat.mul_le_mul (card_le_card (hZ t)) (card_le_card hsubU)) (card_le_card hsubV)).trans_eq (Nat.mul_assoc ..))
  refine ⟨t,ht,le_of_mul_le_mul_right ?_ hxpos⟩
  linarith only [hsq,pow_le_pow_left₀ (show 0≤δ*D.card*E.card by positivity) hsum 2]


/-- Cardinal cost suitable for the divisor-function power bound on each individual
cross product. No root-size power cost from the number of integer intercepts. -/
lemma obstruction_bound (L : Finset Form) (T : Finset ℕ) (K : ℕ)
    (hK : ∀f∈L,∀g∈L,∀q∈insert 1 T,∀r∈insert 1 T,
      (((f.1:ℤ)*g.2-(g.1:ℤ)*f.2)*(q:ℤ)*r).natAbs.divisors.card ≤ K) :
    (obstruction L T).card ≤ L.card^2 * (T.card+1)^2 * K := by
  let U := insert 1 T
  have hU : U.card≤T.card+1 := card_insert_le ..
  have h : (obstruction L T).card ≤ ∑_x∈L×ˢL, ∑_y∈U×ˢU,K := by
    apply le_trans card_biUnion_le; apply sum_le_sum; intro x hx
    apply le_trans card_biUnion_le; apply sum_le_sum; intro y hy
    exact hK x.1 (mem_product.mp hx).1 x.2 (mem_product.mp hx).2 y.1 (mem_product.mp hy).1 y.2 (mem_product.mp hy).2
  calc _ ≤ _ := h
       _ = L.card^2 * U.card^2 * K := by simp [sq]; ring
       _ ≤ _ := by gcongr

namespace Book
variable (a : Book ι κ ℕ)

omit [DecidableEq ι] [DecidableEq κ] in
/-- End-to-end finite mesopivot density transfer. No specific template or q-shell is
assumed to have positive pair density. The conclusion counts *original anomalous
pairs* with a common rational host, not simply points in its two coordinate shadows. -/
theorem one_host (α : ℝ) (hα : 0<α) (hα1 : α≤1) : ∃s : ℕ,
    ∀(A b width g : ℕ) (S E : Finset ℕ) (C : ℕ→ℤ) (L : Finset Form) (B : Finset (ℕ×ℕ)) (θ : ℝ),
    0≤θ → 2≤b → (∀p∈S,p.Prime ∧ p≤b) → (∀q∈a.pool,q.Prime) → Disjoint S a.pool →
    256≤α*mass a.pool → 1600*cost b s*((a.pool.card:ℝ)+1)^2 ≤ α*((A:ℝ)*vol S recp) →
    a.Ranges A b width → B⊆survivors A A S ×ˢ E → a.Detects B → a.HasLines A g S E C L θ →
    Compatible C → (∀f∈L,0<f.1) →
    9*width*a.tests.card*θ ≤ α/16 →
    a.cloudCost ≤ (α/16)*(survivors A A S).card*E.card*mass a.pool →
    (obstruction L a.pool).card*(((survivors A A S).card:ℝ)+E.card) ≤ (α/4)*(survivors A A S).card*E.card →
    0<(survivors A A S).card*E.card → α*(survivors A A S).card*E.card ≤ B.card →
    ∃h∈L.image ratio, (α/4)^2*(survivors A A S).card*E.card ≤ (hosted C L a.pool B h).card := by
  obtain ⟨s,hs⟩ := a.abundant α hα hα1
  refine ⟨s,?_⟩
  intro A b width g S E C L B θ hθ hb hS hQ hSQ hm hc hr hB hD hLines hC hL hlight hCloud hObs hM hpop
  let Y := (L.image ratio).biUnion (hosted C L a.pool B)
  have h := hs A b width S E B Y θ hθ hb hS hQ hSQ hm hc hr hB hD
    (a.certifies_hosted A b width g S E C hC L θ B hr hLines) hlight hCloud hpop
  have hup : ((B∩Y).card:ℝ)≤Y.card := by exact_mod_cast card_le_card (inter_subset_right (s₁:=B) (s₂:=Y))
  apply dominant_host C L hL a.pool (fun q h ↦ (hQ q h).pos) (survivors A A S) E B hB (α/4) (by positivity) hM
  change _ ≤ (Y.card:ℝ)
  linarith only [h,hup,hObs]

end Book
end
end Brun18.DelMeso
#print axioms Brun18.DelMeso.Book.one_host
