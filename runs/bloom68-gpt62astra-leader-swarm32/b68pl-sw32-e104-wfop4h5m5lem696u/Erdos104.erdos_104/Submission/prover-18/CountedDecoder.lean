import Submission.GateCircle
import Submission.ThreePairDepth

/-! The proper counted gates and the specialization-safe polynomial decoder have
different data formats. This bridge applies the decoder to *all* counted gates,
without an extra nonantipodality loss. -/

namespace Erdos104.CountedDecoder
noncomputable section
open scoped ComplexConjugate
open ThreePairPoly Finset GateCircle

def pt (x : ℂ) : Pt ℂ := ⟨x,conj x⟩

def pair (x : Pt ℂ) := (x.z, x.w)

theorem hit_iff (x y : Pt ℂ) : hit x y ↔ Inc (pair x) (pair y) := by
  unfold hit Inc pair; dsimp; constructor <;> intro h <;> linear_combination h

theorem hit_real (x y : ℂ) : hit (pt x) (pt y) ↔ ‖y-x‖=1 := (hit_iff ..).trans (inc_real _ _)

structure Layout where
  p : ℂ
  left : Fin 3 → ℂ
  right : Fin 3 → ℂ
  q : Fin 3 → ℂ
  alt : Fin 3 → ℂ

namespace Layout
variable (L : Layout)

def peers (i : Fin 3) : Peers ℂ := ⟨pt (L.left i),pt (L.right i)⟩

def centers (i : Fin 3) := pt (L.q i)

def site (s : Slot) := if s.2 then L.right s.1 else L.left s.1

theorem point_child (s : Slot) : pt (L.site s) = child L.peers s := by rcases s with ⟨i,b⟩; cases b <;> rfl

structure Proper : Prop where
  peers_ne : ∀ i, L.left i ≠ L.right i
  left_ne : ∀ i, L.p ≠ L.left i
  right_ne : ∀ i, L.p ≠ L.right i
  nonDiam : ∀ i, L.q i ≠ L.alt i
  refl : ∀ i, L.alt i = L.left i + L.right i - L.q i
  left_hit : ∀ i, ‖L.left i-L.q i‖=1
  right_hit : ∀ i, ‖L.right i-L.q i‖=1
  owner_hit : ∀ i, ‖L.p-L.q i‖=1

def Counted := GateCount.Good (choices L.q L.alt) Rel (realPt L.p) 0 1 2

variable {L}

theorem Proper.incidences (h : L.Proper) : Incidences L.peers L.centers (pt L.p) :=
  ⟨fun i => (hit_real ..).mpr (h.left_hit i),fun i => (hit_real ..).mpr (h.right_hit i),
   fun i => (hit_real ..).mpr (h.owner_hit i)⟩

theorem Proper.reflect (h : L.Proper) (i) : (L.peers i).reflect (L.centers i) = pt (L.alt i) := by
  rw [h.refl]
  simp only [Peers.reflect,peers,centers,pt,map_add,map_sub,add_comm]

theorem Proper.miss (h : L.Proper) (i) : ¬ hit ((L.peers i).reflect (L.centers i)) (pt L.p) := by
  rw [h.reflect,hit_iff]
  let u := realPt (L.left i)
  let v := realPt (L.right i)
  let q := realPt (L.q i)
  have eqs : realPt (L.alt i) = u+v-q := by rw [h.refl]; exact Prod.ext rfl (by simp [realPt,u,v,q])
  have hqu : Inc q u := (inc_real ..).mpr (h.left_hit i)
  have hqv : Inc q v := (inc_real ..).mpr (h.right_hit i)
  have hqp : Inc q (realPt L.p) := (inc_real ..).mpr (h.owner_hit i)
  have hus : Inc u (u+v-q) := alt_inc (a:=u) (inc_symm hqv)
  have hneq : q ≠ u+v-q := eqs ▸ realPt_inj.not.mpr (h.nonDiam i)
  intro hsp
  change Inc (realPt (L.alt i)) (realPt L.p) at hsp
  rw [eqs] at hsp
  rcases either_alt hneq hqu (inc_symm hus) hqp hsp with hh|hh
  · exact h.left_ne i (realPt_inj.mp hh)
  · exact h.right_ne i (realPt_inj.mp (hh.trans (show q + (u+v-q) - u = v by abel)))

def select (L : Layout) (s : Fin 3 → Bool) (i : Fin 3) := if s i then L.alt i else L.q i

theorem select_mem (s) (i) : L.select s i ∈ choices L.q L.alt i := by
  unfold select; cases s i <;> simp [choices]

theorem corner_select (h : L.Proper) (s) (i) : corner L.peers L.centers s i = pt (L.select s i) := by
  unfold corner select; cases s i
  · rfl
  · exact h.reflect i

theorem well_chosen (h : L.Proper) (hC : L.Counted) : Good L.peers L.centers := by
  classical
  let C := choices L.q L.alt
  obtain ⟨h01,h02,h12,hu⟩ := hC
  have hdis (i j : Fin 3) (hneq : i ≠ j) : Disjoint (C i) (C j) := by
    fin_cases i <;> fin_cases j <;> first | exact (hneq rfl).elim | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm
  have hsel (s : Fin 3 → Bool) : Function.Injective (L.select s) := by
    intro i j hij; by_contra hne
    exact Finset.disjoint_left.mp (hdis i j hne) (select_mem s i) (hij ▸ select_mem s j)
  constructor
  · intro i
    apply mul_ne_zero (by norm_num)
    apply mul_ne_zero (sub_ne_zero.mpr (h.peers_ne i).symm)
    exact sub_ne_zero.mpr ((starRingEnd ℂ).injective.ne (h.peers_ne i).symm)
  · intro s i j he; simp only [corner_select h] at he
    exact hsel s he
  · intro s i j he; simp only [corner_select h] at he
    exact hsel s ((starRingEnd ℂ).injective he)
  · apply exclude_of_unique _ _ (pt L.p) _ h.miss
    intro s x hhit
    have hh (i) : GateCount.Hit C Rel i (pair x) := by
      refine ⟨L.select s i,select_mem s i,?_⟩
      have h' := hhit i
      rw [corner_select h] at h'
      exact (hit_iff ..).mp h'
    have hx := hu (pair x) (hh 0) (hh 1) (hh 2)
    cases x
    exact congrArg (fun t => Pt.mk t.1 t.2) hx

theorem guard (h : L.Proper) (hC : L.Counted) : fill L.peers (polys .den) ≠ 0 :=
  (well_chosen h hC).den_ne h.incidences

theorem read_site (h : L.Proper) (hC : L.Counted) :
    L.p = fill L.peers (polys .z) / fill L.peers (polys .den) ∧
    conj L.p = fill L.peers (polys .w) / fill L.peers (polys .den) :=
  (well_chosen h hC).decode h.incidences

/-- Seven counted gates with the geometrically correct parent-child link
give the fixed polynomial denominator on all 36 peer sites and decode both coords. -/
theorem two_layers {V : Slot → Layout} (h : L.Proper) (hC : L.Counted)
    (links : ∀ s, (V s).p = L.site s) (hv : ∀ s, (V s).Proper) (hc : ∀ s, (V s).Counted) :
    let Q s := (V s).peers
    let D := fillTwo Q (polysTwo .den)
    D ≠ 0 ∧ L.p = fillTwo Q (polysTwo .z) / D ∧ conj L.p = fillTwo Q (polysTwo .w) / D := by
  have H (s) : Incidences (V s).peers (V s).centers (child L.peers s) := by
    rw [← L.point_child, ← links]; exact (hv s).incidences
  have G s := well_chosen (hv s) (hc s)
  exact ⟨depthTwo_den_ne h.incidences H (well_chosen h hC) G,
    depthTwo_decode h.incidences H (well_chosen h hC) G⟩

end Layout

variable {I : Type*} (p : ℂ) (a b q s : I → ℂ)

/-- Guards needed on an individual proper row of the old star. -/
structure ProperAt (i : I) : Prop where
  peers_ne : a i ≠ b i
  left_ne : p ≠ a i
  right_ne : p ≠ b i
  nonDiam : q i ≠ s i
  refl : s i = a i+b i-q i
  left_hit : ‖a i-q i‖=1
  right_hit : ‖b i-q i‖=1
  owner_hit : ‖p-q i‖=1

def ids (v : I × I × I) : Fin 3 → I := ![v.1,v.2.1,v.2.2]

def selected (v : I × I × I) : Layout :=
  ⟨p,a ∘ ids v,b ∘ ids v,q ∘ ids v,s ∘ ids v⟩

variable {p a b q s}

/-- No additional filters on the finite set are needed: *every* actual counted
gate on proper rows can be used, even for antipodal first centers. -/
theorem selected_proper {T : Finset I} {v : I × I × I}
    (hp : ∀ i ∈ T, ProperAt p a b q s i)
    (hv : v ∈ GateCount.gates T (choices q s) Rel (realPt p)) :
    (selected p a b q s v).Proper ∧ (selected p a b q s v).Counted := by
  classical
  obtain ⟨mem',hg⟩ := mem_filter.mp hv
  obtain ⟨h0,hm⟩ := mem_product.mp mem'
  obtain ⟨h1,h2⟩ := mem_product.mp hm
  have hs (i) : ids v i ∈ T := by fin_cases i <;> first | exact h0 | exact h1 | exact h2
  have hi i := hp _ (hs i)
  exact ⟨⟨fun i => (hi i).peers_ne,fun i => (hi i).left_ne,fun i => (hi i).right_ne,
           fun i => (hi i).nonDiam,fun i => (hi i).refl,fun i => (hi i).left_hit,
           fun i => (hi i).right_hit,fun i => (hi i).owner_hit⟩,hg⟩

/-- Counting statement and denominator certification for one finite set of gates. -/
theorem many {T : Finset I} (hT : ∀ i ∈ T, ProperAt p a b q s i) (hqi : Set.InjOn q ↑T)
    {B : ℕ} (hB : ∀ x, x ≠ p → (T.filter fun i => ‖x-s i‖=1).card ≤ B) :
    ∃ G : Finset (I × I × I), T.card*(T.card-2*(1+B))*(T.card-(4*(1+B)+8*(2+2*B))) ≤ G.card ∧
      G ⊆ T ×ˢ (T ×ˢ T) ∧ ∀ v ∈ G, let L := selected p a b q s v
         L.Proper ∧ L.Counted ∧ fill L.peers (polys .den) ≠ 0 := by
  classical
  refine ⟨GateCount.gates T (choices q s) Rel (realPt p),real_gates T p q s hqi ?_ hB,
    filter_subset ..,?_⟩
  · intro i hi; rw [norm_sub_rev]; exact (hT i hi).owner_hit
  · intro v hv
    obtain ⟨hp,hc⟩ := selected_proper hT hv
    exact ⟨hp,hc, Layout.guard hp hc⟩

end
end Erdos104.CountedDecoder
